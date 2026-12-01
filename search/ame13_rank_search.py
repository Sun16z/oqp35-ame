#!/usr/bin/env python3
"""
AME(13, 26) Search: 6-Uniform 13-Qubit Mixed States of Rank R in {9..13}
========================================================================
Based on Pandya (arXiv:2611.17216v1, Nov 2026), Theorem II.6 & Section II.5:
finding a 6-uniform 13-qubit density matrix rho of rank R in {9, 10, 11, 12, 13}
(not necessarily a projector / equal-weight mixture) immediately yields an
explicit AME(13, 26) state via all-cut coupling with the extended-Cauchy
AME(14, 13) parent.

Representation:
  rho = V @ V^dagger,  V in C^{8192 x R},  ||V||_F^2 = 1.
  The 8192 x 8192 density matrix is NEVER materialized.
  6-uniformity <=> for every 6-qubit cut A (1716 cuts total), the 64 x (128*R)
  reshaping M_A satisfies M_A @ M_A^dagger = (1/64) * I_64.

Supported group-symmetric ansatzes (exact invariance under group G):
  - none  : unconstrained rank-R factor V (1716 cuts, 8192 * R complex params)
  - z13   : cyclic Z_13 shift eigenspace ansatz (132 cut orbits, ~630 * R params)
            For R = 13 with all 13 eigenspaces, this is equivalently the cyclic
            orbit mixture (1/13) sum_{t=0}^{12} S^t |psi><psi| (S^dag)^t.
  - d13   : dihedral D_13 = Z_13 x| Z_2 ansatz (76 cut orbits, paired (m, 13-m))
  - agl39 : affine Z_13 x| Z_3 ansatz (x -> 3x mod 13, 48 cut orbits; naturally
            supports R in {9, 10, 12, 13} via 3-cycles of eigenspaces)
  Optional --bitflip-parity {none,even,odd} further imposes X^{otimes 13} parity.

Supported solvers:
  - ap       : Alternating Polar Projections (Cimmino or Gauss-Seidel) in V-space
  - dr       : Douglas-Rachford reflected polar projections in V-space
  - lbfgs    : Exact analytical Wirtinger-gradient L-BFGS-B on reduced params
  - hybrid   : Fast AP warm-start followed by L-BFGS-B polish (recommended)

Usage examples:
  uv run python ame13_rank_search.py --rank 13 --ansatz z13 --solver hybrid --restarts 5
  uv run python ame13_rank_search.py --rank 13 --ansatz agl39 --solver hybrid --restarts 10
  uv run python ame13_rank_search.py --rank 9 --ansatz agl39 --solver lbfgs --max-iter 500
  uv run python ame13_rank_search.py --rank 12 --ansatz d13 --bitflip-parity even --solver hybrid
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize

N_QUBITS = 13
K_UNIFORM = 6
DIM = 1 << N_QUBITS          # 8192
DIM_A = 1 << K_UNIFORM       # 64
DIM_AC = 1 << (N_QUBITS - K_UNIFORM)  # 128
INV_DIM_A = 1.0 / DIM_A      # 1/64
SQRT_INV_DIM_A = 1.0 / math.sqrt(DIM_A)  # 1/8


# ---------------------------------------------------------------------------
# Pure combinatorics: 13-qubit permutations & 6-cut group orbits
# ---------------------------------------------------------------------------

def apply_qubit_perm_to_subset(subset: Tuple[int, ...], perm: Sequence[int]) -> Tuple[int, ...]:
    """Map a sorted subset of {0..12} under qubit permutation i -> perm[i]."""
    return tuple(sorted(perm[i] for i in subset))


def generate_group_perms(ansatz: str) -> List[Tuple[int, ...]]:
    """Return all qubit permutations in the symmetry group G <= AGL(1, 13)."""
    if ansatz == "none":
        return [tuple(range(N_QUBITS))]
    if ansatz == "z13":
        return [tuple((i + t) % N_QUBITS for i in range(N_QUBITS)) for t in range(N_QUBITS)]
    if ansatz == "d13":
        perms = []
        for mult in (1, N_QUBITS - 1):  # +1, -1 mod 13
            for t in range(N_QUBITS):
                perms.append(tuple((mult * i + t) % N_QUBITS for i in range(N_QUBITS)))
        return perms
    if ansatz == "agl39":
        perms = []
        for mult in (1, 3, 9):  # 3^3 = 27 == 1 mod 13
            for t in range(N_QUBITS):
                perms.append(tuple((mult * i + t) % N_QUBITS for i in range(N_QUBITS)))
        return perms
    raise ValueError(f"Unknown ansatz: {ansatz}")


def build_cut_orbits(ansatz: str) -> Tuple[List[Tuple[int, ...]], List[int]]:
    """
    Partition all C(13, 6) = 1716 6-qubit cuts into G-orbits.
    Returns (representatives, orbit_weights) where sum(orbit_weights) == 1716.
    """
    perms = generate_group_perms(ansatz)
    seen = set()
    reps: List[Tuple[int, ...]] = []
    weights: List[int] = []
    for cut in itertools.combinations(range(N_QUBITS), K_UNIFORM):
        if cut in seen:
            continue
        orbit = {apply_qubit_perm_to_subset(cut, p) for p in perms}
        seen.update(orbit)
        reps.append(min(orbit))
        weights.append(len(orbit))
    return reps, weights


def cyclic_shift_state_index(x: int, shift: int = 1) -> int:
    """Bit-rotation on 13-bit integer: bit i moves to bit (i + shift) mod 13."""
    s = shift % N_QUBITS
    if s == 0:
        return x
    return ((x << s) | (x >> (N_QUBITS - s))) & (DIM - 1)


def permute_state_index(x: int, perm: Sequence[int]) -> int:
    """Map computational basis index x under qubit permutation i -> perm[i]."""
    y = 0
    for i in range(N_QUBITS):
        if (x >> i) & 1:
            y |= 1 << perm[i]
    return y


def build_cut_perm_tables(cuts: Sequence[Tuple[int, ...]]) -> Tuple[np.ndarray, np.ndarray]:
    """
    For each cut A of size 6, build an int32 permutation perm[0..8191] such that
    V[perm].reshape(64, 128 * R) is the exact matrix M_A whose rows are indexed
    by the 6 bits in A and columns by (7 bits in A^c, branch r).
    Also returns inv_perm such that arr[inv_perm] restores the original basis order.
    """
    num_cuts = len(cuts)
    perms = np.empty((num_cuts, DIM), dtype=np.int32)
    inv_perms = np.empty((num_cuts, DIM), dtype=np.int32)
    xs = np.arange(DIM, dtype=np.int32)

    for c_idx, cut in enumerate(cuts):
        cut_set = set(cut)
        comp = [q for q in range(N_QUBITS) if q not in cut_set]
        a_bits = np.zeros(DIM, dtype=np.int32)
        for j, q in enumerate(cut):
            a_bits |= ((xs >> q) & 1) << j
        ac_bits = np.zeros(DIM, dtype=np.int32)
        for j, q in enumerate(comp):
            ac_bits |= ((xs >> q) & 1) << j
        # flat index in row-major (64, 128) layout: a_bits * 128 + ac_bits
        flat = (a_bits << (N_QUBITS - K_UNIFORM)) | ac_bits
        # inv_perm[x] = flat position of basis state x
        inv_perms[c_idx] = flat
        # perm[flat_pos] = x
        p = np.empty(DIM, dtype=np.int32)
        p[flat] = xs
        perms[c_idx] = p
    return perms, inv_perms


# ---------------------------------------------------------------------------
# Symmetry-reduced parameterization V = E(theta) and adjoint E^dagger(G)
# ---------------------------------------------------------------------------

def default_eigenspaces(ansatz: str, rank: int) -> List[int]:
    """Choose canonical Z_13 eigenspace indices m in {0..12} for a given ansatz and rank."""
    if ansatz == "z13":
        if rank == 13:
            return list(range(13))
        if rank % 2 == 1:
            half = (rank - 1) // 2
            return [0] + [m for k in range(1, half + 1) for m in (k, 13 - k)]
        half = rank // 2
        return [m for k in range(1, half + 1) for m in (k, 13 - k)]
    if ansatz == "d13":
        # Reflection pairs (m, 13-m); m=0 is self-paired.
        if rank % 2 == 1:
            half = (rank - 1) // 2
            return [0] + [m for k in range(1, half + 1) for m in (k, 13 - k)]
        half = rank // 2
        return [m for k in range(1, half + 1) for m in (k, 13 - k)]
    if ansatz == "agl39":
        # 3-cycles under multiplication by 3 mod 13:
        triples = [(1, 3, 9), (2, 6, 5), (4, 12, 10), (7, 8, 11)]
        if rank == 9:
            return [m for cyc in triples[:3] for m in cyc]
        if rank == 10:
            return [0] + [m for cyc in triples[:3] for m in cyc]
        if rank == 12:
            return [m for cyc in triples for m in cyc]
        if rank == 13:
            return [0] + [m for cyc in triples for m in cyc]
        raise ValueError(
            f"Ansatz 'agl39' requires rank in {{9, 10, 12, 13}} (got {rank}). "
            "Use --ansatz z13 or d13 for rank 11."
        )
    return list(range(rank))


class SymmetryParameterizer:
    """
    Orthonormal linear embedding E: C^{n_params} -> C^{8192 x R} (or R^{n_params} -> R^{8192 x R})
    such that for every parameter vector theta:
      1. V = E(theta) spans a G-invariant density matrix rho = V V^dagger.
      2. For all V, P_G(V) = E(E^dagger(V)) is the exact orthogonal projection
         onto the parameterized subspace (so ||E(theta)||_F == ||theta||_2).
    """

    def __init__(
        self,
        ansatz: str,
        rank: int,
        real_only: bool = False,
        bitflip_parity: str = "none",
        eigenspaces: Optional[List[int]] = None,
    ) -> None:
        self.ansatz = ansatz
        self.rank = rank
        self.real_only = real_only
        self.bitflip_parity = bitflip_parity
        self.eigenspaces = eigenspaces if eigenspaces is not None else default_eigenspaces(ansatz, rank)
        if len(self.eigenspaces) != rank and ansatz != "none":
            raise ValueError(f"Expected {rank} eigenspaces, got {len(self.eigenspaces)}")
        if real_only and ansatz in ("z13", "d13", "agl39"):
            raise ValueError(
                "Complex Z_13 eigenspaces use 13th roots of unity; omit --real for z13/d13/agl39, "
                "or use --ansatz none --real."
            )

        self._build_basis()

    def _build_z13_orbits(self) -> Tuple[List[int], List[List[int]]]:
        """Partition {0..8191} into Z_13 shift orbits."""
        seen = [False] * DIM
        fixed: List[int] = []
        free: List[List[int]] = []
        for x in range(DIM):
            if seen[x]:
                continue
            orb = []
            cur = x
            for _ in range(N_QUBITS):
                if not seen[cur]:
                    seen[cur] = True
                    orb.append(cur)
                cur = cyclic_shift_state_index(cur, 1)
            if len(orb) == 1:
                fixed.append(orb[0])
            else:
                free.append(orb)
        assert len(fixed) == 2 and len(free) == 630
        return fixed, free

    def _build_eigenspace_basis(self, m: int, fixed: List[int], free: List[List[int]]) -> np.ndarray:
        """
        Return orthonormal basis B_m of shape (8192, d_m) for the Z_13 eigenspace
        S |v> = omega^m |v> (with optional X^{otimes 13} parity).
        """
        omega = np.exp(2j * np.pi * m / N_QUBITS)
        phases = np.array([omega ** (-t) for t in range(N_QUBITS)], dtype=np.complex128) / math.sqrt(N_QUBITS)

        cols: List[np.ndarray] = []
        # Handle fixed points |0...0> and |1...1> (only live in m == 0)
        if m == 0:
            if self.bitflip_parity == "none":
                for idx in fixed:
                    v = np.zeros(DIM, dtype=np.complex128)
                    v[idx] = 1.0
                    cols.append(v)
            else:
                v = np.zeros(DIM, dtype=np.complex128)
                v[0] = 1.0 / math.sqrt(2.0)
                v[DIM - 1] = (1.0 if self.bitflip_parity == "even" else -1.0) / math.sqrt(2.0)
                cols.append(v)

        # Handle free orbits (630 orbits of size 13)
        if self.bitflip_parity == "none":
            for orb in free:
                v = np.zeros(DIM, dtype=np.complex128)
                v[orb] = phases
                cols.append(v)
        else:
            # Pair each free orbit with its bit-flipped partner (x ^ 8191)
            sign = 1.0 if self.bitflip_parity == "even" else -1.0
            rep_to_orb = {min(orb): orb for orb in free}
            used = set()
            for rep, orb in rep_to_orb.items():
                if rep in used:
                    continue
                flipped_orb = [x ^ (DIM - 1) for x in orb]
                frep = min(flipped_orb)
                used.add(rep)
                used.add(frep)
                v = np.zeros(DIM, dtype=np.complex128)
                v[orb] = phases / math.sqrt(2.0)
                v[flipped_orb] += (sign * phases) / math.sqrt(2.0)
                cols.append(v)

        return np.column_stack(cols)  # shape (8192, d_m)

    def _build_basis(self) -> None:
        """Precompute orthonormal basis blocks and group-tied column maps."""
        if self.ansatz == "none":
            self.mode = "none"
            self.n_complex_params = DIM * self.rank
            self.n_real_params = self.n_complex_params if self.real_only else 2 * self.n_complex_params
            return

        fixed, free = self._build_z13_orbits()
        self.basis_by_m: Dict[int, np.ndarray] = {}
        for m in set(self.eigenspaces):
            self.basis_by_m[m] = self._build_eigenspace_basis(m, fixed, free)

        if self.ansatz == "z13":
            # Each column a has independent coordinates in E_{m_a}
            self.mode = "z13"
            self.col_slices: List[Tuple[int, int, int]] = []
            offset = 0
            for m in self.eigenspaces:
                d_m = self.basis_by_m[m].shape[1]
                self.col_slices.append((m, offset, offset + d_m))
                offset += d_m
            self.n_complex_params = offset
            self.n_real_params = 2 * offset
            return

        if self.ansatz == "d13":
            # Reflection perm r(i) = (-i) mod 13 maps E_m -> E_{13-m}
            self.mode = "tied"
            r_perm = tuple((-i) % N_QUBITS for i in range(N_QUBITS))
            self.r_idx = np.array([permute_state_index(x, r_perm) for x in range(DIM)], dtype=np.int32)
            # Group columns into reflection orbits: {0} or {m, 13-m}
            self.tied_groups: List[Tuple[int, List[Tuple[int, np.ndarray]], int, int]] = []
            used_cols = set()
            offset = 0
            for c_idx, m in enumerate(self.eigenspaces):
                if c_idx in used_cols:
                    continue
                used_cols.add(c_idx)
                d_m = self.basis_by_m[m].shape[1]
                B_m = self.basis_by_m[m]
                if m == 0:
                    # Single self-paired column (keep full E_0 or reflection-even subspace)
                    # Symmetrize basis under r so rho is strictly D_13 invariant
                    B_sym = 0.5 * (B_m + B_m[self.r_idx])
                    # Orthonormalize via QR
                    Q, R_qr = np.linalg.qr(B_sym)
                    keep = np.abs(np.diag(R_qr)) > 1e-10
                    Q = Q[:, keep]
                    d_eff = Q.shape[1]
                    self.tied_groups.append((m, [(c_idx, Q)], offset, offset + d_eff))
                    offset += d_eff
                else:
                    partner_m = (N_QUBITS - m) % N_QUBITS
                    partner_col = None
                    for j, mj in enumerate(self.eigenspaces):
                        if j not in used_cols and mj == partner_m:
                            partner_col = j
                            break
                    if partner_col is None:
                        raise ValueError(f"d13 requires paired eigenspaces ({m}, {partner_m})")
                    used_cols.add(partner_col)
                    # Orthonormal embedding: (1/sqrt(2)) * [B_m, r(B_m)]
                    scale = 1.0 / math.sqrt(2.0)
                    B_partner = B_m[self.r_idx]
                    self.tied_groups.append(
                        (m, [(c_idx, scale * B_m), (partner_col, scale * B_partner)], offset, offset + d_m)
                    )
                    offset += d_m
            self.n_complex_params = offset
            self.n_real_params = 2 * offset
            return

        if self.ansatz == "agl39":
            # Multiplier 3 mod 13: tau(i) = (3*i) mod 13 maps E_m -> E_{3*m mod 13}
            self.mode = "tied"
            tau1 = tuple((3 * i) % N_QUBITS for i in range(N_QUBITS))
            tau2 = tuple((9 * i) % N_QUBITS for i in range(N_QUBITS))
            idx1 = np.array([permute_state_index(x, tau1) for x in range(DIM)], dtype=np.int32)
            idx2 = np.array([permute_state_index(x, tau2) for x in range(DIM)], dtype=np.int32)

            self.tied_groups = []
            used_cols = set()
            offset = 0
            for c_idx, m in enumerate(self.eigenspaces):
                if c_idx in used_cols:
                    continue
                used_cols.add(c_idx)
                B_m = self.basis_by_m[m]
                if m == 0:
                    # Project E_0 onto tau-invariant subspace
                    B_sym = (B_m + B_m[idx1] + B_m[idx2]) / 3.0
                    Q, R_qr = np.linalg.qr(B_sym)
                    keep = np.abs(np.diag(R_qr)) > 1e-10
                    Q = Q[:, keep]
                    d_eff = Q.shape[1]
                    self.tied_groups.append((m, [(c_idx, Q)], offset, offset + d_eff))
                    offset += d_eff
                else:
                    m1 = (3 * m) % N_QUBITS
                    m2 = (9 * m) % N_QUBITS
                    c1 = next((j for j, mj in enumerate(self.eigenspaces) if j not in used_cols and mj == m1), None)
                    c2 = next((j for j, mj in enumerate(self.eigenspaces) if j not in used_cols and mj == m2), None)
                    if c1 is None or c2 is None:
                        raise ValueError(f"agl39 requires 3-cycle ({m}, {m1}, {m2}) in eigenspaces")
                    used_cols.add(c1)
                    used_cols.add(c2)
                    scale = 1.0 / math.sqrt(3.0)
                    d_m = B_m.shape[1]
                    self.tied_groups.append(
                        (
                            m,
                            [
                                (c_idx, scale * B_m),
                                (c1, scale * B_m[idx1]),
                                (c2, scale * B_m[idx2]),
                            ],
                            offset,
                            offset + d_m,
                        )
                    )
                    offset += d_m
            self.n_complex_params = offset
            self.n_real_params = 2 * offset
            return

    def unpack_theta(self, theta_real: np.ndarray) -> np.ndarray:
        """Convert real optimization vector -> complex (or real) parameter vector."""
        if self.real_only:
            return theta_real
        n = self.n_complex_params
        return theta_real[:n] + 1j * theta_real[n:]

    def pack_theta(self, theta_c: np.ndarray) -> np.ndarray:
        if self.real_only:
            return theta_c.real
        return np.concatenate([theta_c.real, theta_c.imag])

    def embed(self, theta_real: np.ndarray) -> np.ndarray:
        """Map reduced parameters theta -> full factor matrix V of shape (8192, R)."""
        theta = self.unpack_theta(theta_real)
        if self.mode == "none":
            return theta.reshape(DIM, self.rank)
        V = np.zeros((DIM, self.rank), dtype=np.complex128)
        if self.mode == "z13":
            for col_idx, (m, s, e) in enumerate(self.col_slices):
                V[:, col_idx] = self.basis_by_m[m] @ theta[s:e]
            return V
        for _m, col_bases, s, e in self.tied_groups:
            t_seg = theta[s:e]
            for col_idx, B in col_bases:
                V[:, col_idx] = B @ t_seg
        return V

    def adjoint(self, G_V: np.ndarray) -> np.ndarray:
        """Adjoint E^dagger(G_V) mapping gradient wrt V -> gradient wrt theta_real."""
        if self.mode == "none":
            return self.pack_theta(G_V.reshape(-1))
        out = np.zeros(self.n_complex_params, dtype=np.complex128)
        if self.mode == "z13":
            for col_idx, (m, s, e) in enumerate(self.col_slices):
                out[s:e] = self.basis_by_m[m].conj().T @ G_V[:, col_idx]
            return self.pack_theta(out)
        for _m, col_bases, s, e in self.tied_groups:
            acc = np.zeros(e - s, dtype=np.complex128)
            for col_idx, B in col_bases:
                acc += B.conj().T @ G_V[:, col_idx]
            out[s:e] = acc
        return self.pack_theta(out)

    def project_V(self, V: np.ndarray) -> np.ndarray:
        """Exact orthogonal projection P_G(V) = E(E^dagger(V)) onto the symmetric subspace."""
        if self.mode == "none":
            return V.real if self.real_only else V
        return self.embed(self.adjoint(V))

    def random_theta(self, rng: np.random.Generator) -> np.ndarray:
        """Sample a unit-norm parameter vector (giving ||V||_F == 1)."""
        v = rng.standard_normal(self.n_real_params)
        return v / np.linalg.norm(v)


# ---------------------------------------------------------------------------
# Core numerical engine: loss, exact Wirtinger gradient, polar projections
# ---------------------------------------------------------------------------

def loss_and_grad_V(
    V: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
) -> Tuple[float, float, np.ndarray]:
    """
    Compute weighted mean squared Frobenius error across orbit cuts,
    max single-cut Frobenius error, and exact Wirtinger gradient dL/dV^*.
    """
    rank = V.shape[1]
    total_w = float(np.sum(weights))
    loss = 0.0
    max_err = 0.0
    grad_V = np.zeros_like(V)
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=V.dtype)

    for c_idx in range(len(weights)):
        w = float(weights[c_idx])
        M = V[perms[c_idx]].reshape(DIM_A, DIM_AC * rank)
        rho_A = M @ M.conj().T
        diff = rho_A - eye_scaled
        err_sq = float(np.real(np.vdot(diff, diff)))
        loss += w * err_sq
        err = math.sqrt(max(err_sq, 0.0))
        if err > max_err:
            max_err = err
        # Wirtinger gradient of ||M M^dag - I/64||_F^2 wrt M^* is 4 * (rho_A - I/64) @ M
        g_M = (4.0 * (w / total_w)) * (diff @ M)
        grad_V += g_M.reshape(DIM, rank)[inv_perms[c_idx]]

    return loss / total_w, max_err, grad_V


def polar_project_cut(M: np.ndarray, eps: float = 1e-12) -> np.ndarray:
    """
    Exact Frobenius-nearest projection of M in C^{64 x 128R} onto
    {X : X X^dagger = (1/64) I_64} via Hermitian eigendecomposition of 64x64 M M^dagger.
    """
    rho_A = M @ M.conj().T
    evals, evecs = np.linalg.eigh(rho_A)
    inv_sqrt = SQRT_INV_DIM_A / np.sqrt(np.maximum(evals, eps))
    # (rho_A)^{-1/2} M = evecs @ diag(inv_sqrt) @ evecs^dag @ M
    return (evecs * inv_sqrt[None, :]) @ (evecs.conj().T @ M)


def alternating_projection_step(
    V: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
    mode: str = "cimmino",
    relax: float = 1.0,
) -> np.ndarray:
    """
    One step of polar projection onto the 6-uniformity cut constraints.
      - cimmino: weighted average of polar projections across all orbit cuts
      - sequential: Gauss-Seidel sweep over orbit cuts
    """
    rank = V.shape[1]
    if mode == "cimmino":
        total_w = float(np.sum(weights))
        acc = np.zeros_like(V)
        for c_idx in range(len(weights)):
            M = V[perms[c_idx]].reshape(DIM_A, DIM_AC * rank)
            P_M = polar_project_cut(M)
            acc += (float(weights[c_idx]) / total_w) * P_M.reshape(DIM, rank)[inv_perms[c_idx]]
        return (1.0 - relax) * V + relax * acc

    if mode == "sequential":
        cur = V.copy()
        for c_idx in range(len(weights)):
            M = cur[perms[c_idx]].reshape(DIM_A, DIM_AC * rank)
            P_M = polar_project_cut(M)
            M_new = (1.0 - relax) * M + relax * P_M
            cur = M_new.reshape(DIM, rank)[inv_perms[c_idx]]
        return cur

    raise ValueError(f"Unknown AP mode: {mode}")


def full_1716_audit(V: np.ndarray) -> Dict[str, object]:
    """
    Independent audit across ALL C(13, 6) = 1716 cuts (no symmetry assumption),
    plus Gram-matrix spectrum and effective rank of rho = V V^dagger.
    """
    all_cuts = list(itertools.combinations(range(N_QUBITS), K_UNIFORM))
    perms, _ = build_cut_perm_tables(all_cuts)
    rank = V.shape[1]
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=V.dtype)

    max_frob = 0.0
    max_entry = 0.0
    mean_sq = 0.0
    for c_idx in range(len(all_cuts)):
        M = V[perms[c_idx]].reshape(DIM_A, DIM_AC * rank)
        diff = (M @ M.conj().T) - eye_scaled
        sq = float(np.real(np.vdot(diff, diff)))
        mean_sq += sq
        frob = math.sqrt(max(sq, 0.0))
        if frob > max_frob:
            max_frob = frob
        entry = float(np.max(np.abs(diff)))
        if entry > max_entry:
            max_entry = entry

    gram = V.conj().T @ V
    evals = np.sort(np.maximum(np.linalg.eigvalsh(gram), 0.0))[::-1]
    eff_rank = int(np.sum(evals > 1e-10))
    return {
        "trace": float(np.real(np.trace(gram))),
        "mean_sq_frob_1716": mean_sq / len(all_cuts),
        "max_frob_1716": max_frob,
        "max_entry_1716": max_entry,
        "effective_rank": eff_rank,
        "spectrum": [float(x) for x in evals],
    }


# ---------------------------------------------------------------------------
# Search runner
# ---------------------------------------------------------------------------

@dataclass
class RunResult:
    restart_id: int
    mean_sq_err: float
    max_cut_err: float
    elapsed_sec: float
    V: np.ndarray
    theta: np.ndarray


def run_single_restart(
    restart_id: int,
    param: SymmetryParameterizer,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
    solver: str,
    ap_iters: int,
    ap_mode: str,
    lbfgs_iters: int,
    maxcor: int,
    tol: float,
    log_every: int,
    seed: int,
    verbose: bool = True,
) -> RunResult:
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()
    theta = param.random_theta(rng)
    V = param.embed(theta)

    # Phase 1: Alternating Polar Projections or Douglas-Rachford
    if solver in ("ap", "dr", "hybrid"):
        iters = ap_iters if solver != "hybrid" else max(1, ap_iters)
        for it in range(1, iters + 1):
            if solver == "dr":
                P1 = alternating_projection_step(V, perms, inv_perms, weights, mode=ap_mode, relax=1.0)
                R1 = 2.0 * P1 - V
                P2 = param.project_V(R1)
                V = V + (P2 - P1)
            else:
                V_proj = alternating_projection_step(V, perms, inv_perms, weights, mode=ap_mode, relax=1.0)
                V = param.project_V(V_proj)
            norm = float(np.linalg.norm(V))
            if norm > 0:
                V /= norm
            if verbose and (it == 1 or it % max(1, iters // 5) == 0 or it == iters):
                loss, max_err, _ = loss_and_grad_V(V, perms, inv_perms, weights)
                print(
                    f"  [restart {restart_id} | {solver.upper()} {it:4d}/{iters}] "
                    f"mean_sq={loss:.3e}  max_cut_frob={max_err:.3e}  t={time.perf_counter()-t0:.1f}s",
                    flush=True,
                )
        theta = param.adjoint(V)
        theta /= np.linalg.norm(theta)

    # Phase 2: Analytical-gradient L-BFGS-B polish
    if solver in ("lbfgs", "hybrid"):
        eval_count = [0]
        last_state = {"loss": 0.0, "max_err": 1.0, "theta": theta.copy()}

        class EarlyStopConverged(Exception):
            pass

        def fun_and_grad(th: np.ndarray) -> Tuple[float, np.ndarray]:
            eval_count[0] += 1
            V_cur = param.embed(th)
            loss, max_err, g_V = loss_and_grad_V(V_cur, perms, inv_perms, weights)
            last_state["loss"] = loss
            last_state["max_err"] = max_err
            last_state["theta"] = th.copy()
            if verbose and log_every > 0 and (eval_count[0] == 1 or eval_count[0] % log_every == 0):
                print(
                    f"  [restart {restart_id} | L-BFGS-B ev {eval_count[0]:4d}] "
                    f"mean_sq={loss:.3e}  max_cut_frob={max_err:.3e}  t={time.perf_counter()-t0:.1f}s",
                    flush=True,
                )
            if max_err <= tol:
                raise EarlyStopConverged()
            g_th = param.adjoint(g_V)
            return loss, g_th

        nit = 0
        try:
            res = minimize(
                fun_and_grad,
                theta,
                method="L-BFGS-B",
                jac=True,
                options={"maxiter": lbfgs_iters, "maxcor": maxcor, "ftol": 1e-18, "gtol": 1e-12},
            )
            theta = res.x
            nit = res.nit
        except EarlyStopConverged:
            theta = last_state["theta"]
            nit = eval_count[0]
            if verbose:
                print(f"  [restart {restart_id} | EARLY STOP] reached max_cut_frob <= {tol:.1e}!", flush=True)

        V = param.embed(theta)
        V /= np.linalg.norm(V)
        theta = param.adjoint(V)
        if verbose:
            loss, max_err, _ = loss_and_grad_V(V, perms, inv_perms, weights)
            print(
                f"  [restart {restart_id} | L-BFGS-B ({nit} it, {eval_count[0]} ev)] "
                f"mean_sq={loss:.3e}  max_cut_frob={max_err:.3e}  t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )

    loss, max_err, _ = loss_and_grad_V(V, perms, inv_perms, weights)
    return RunResult(
        restart_id=restart_id,
        mean_sq_err=loss,
        max_cut_err=max_err,
        elapsed_sec=time.perf_counter() - t0,
        V=V,
        theta=theta,
    )


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Search for 6-uniform 13-qubit mixed states of rank R in {9..13} for AME(13, 26)."
    )
    p.add_argument("--rank", type=int, default=13, help="Target mixed-state rank R (e.g., 9..13, or 16 for calibration)")
    p.add_argument(
        "--ansatz",
        type=str,
        default="agl39",
        choices=["none", "z13", "d13", "agl39"],
        help="Symmetry ansatz (agl39=48 cuts, d13=76 cuts, z13=132 cuts, none=1716 cuts)",
    )
    p.add_argument(
        "--bitflip-parity",
        type=str,
        default="none",
        choices=["none", "even", "odd"],
        help="Optional X^{otimes 13} parity restriction (halves parameter dimension)",
    )
    p.add_argument("--real", action="store_true", help="Restrict to real amplitudes (only with --ansatz none)")
    p.add_argument(
        "--eigenspaces",
        type=str,
        default="",
        help="Comma-separated Z_13 eigenspace indices (0..12) of length R (overrides default)",
    )
    p.add_argument(
        "--solver",
        type=str,
        default="hybrid",
        choices=["ap", "dr", "lbfgs", "hybrid"],
        help="Optimization solver",
    )
    p.add_argument("--ap-mode", type=str, default="cimmino", choices=["cimmino", "sequential"])
    p.add_argument("--ap-iters", type=int, default=25, help="Number of AP/DR iterations")
    p.add_argument("--lbfgs-iters", type=int, default=250, help="Max L-BFGS-B iterations")
    p.add_argument("--maxcor", type=int, default=50, help="L-BFGS-B memory pairs (maxcor)")
    p.add_argument("--tol", type=float, default=1e-11, help="Early-stop target on max_cut_frob")
    p.add_argument("--log-every", type=int, default=50, help="Print L-BFGS-B progress every N evals (0=off)")
    p.add_argument("--restarts", type=int, default=3, help="Number of random restarts")
    p.add_argument("--seed", type=int, default=20261201, help="Base RNG seed")
    p.add_argument("--out-dir", type=str, default="checkpoints", help="Directory to save best candidate .npz + .json")
    p.add_argument("--skip-full-audit", action="store_true", help="Skip full 1716-cut verification at end")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    eigs = [int(x) for x in args.eigenspaces.split(",") if x.strip()] if args.eigenspaces else None

    print(
        f"=== AME(13, 26) Search: N=13, k=6, R={args.rank}, ansatz={args.ansatz}, "
        f"bitflip={args.bitflip_parity}, solver={args.solver} ==="
    )
    t_setup = time.perf_counter()
    cuts, weights_list = build_cut_orbits(args.ansatz)
    weights = np.array(weights_list, dtype=np.float64)
    perms, inv_perms = build_cut_perm_tables(cuts)
    param = SymmetryParameterizer(
        ansatz=args.ansatz,
        rank=args.rank,
        real_only=args.real,
        bitflip_parity=args.bitflip_parity,
        eigenspaces=eigs,
    )
    print(
        f"Setup done in {time.perf_counter()-t_setup:.2f}s | "
        f"cut orbits={len(cuts)} (covering {int(weights.sum())}/1716 cuts) | "
        f"real params={param.n_real_params} | eigenspaces={param.eigenspaces}"
    )

    best: Optional[RunResult] = None
    for r_id in range(args.restarts):
        res = run_single_restart(
            restart_id=r_id,
            param=param,
            perms=perms,
            inv_perms=inv_perms,
            weights=weights,
            solver=args.solver,
            ap_iters=args.ap_iters,
            ap_mode=args.ap_mode,
            lbfgs_iters=args.lbfgs_iters,
            maxcor=args.maxcor,
            tol=args.tol,
            log_every=args.log_every,
            seed=args.seed + 1009 * r_id,
        )
        if best is None or res.mean_sq_err < best.mean_sq_err:
            best = res
        if res.max_cut_err <= args.tol:
            break

    assert best is not None
    print(
        f"\nBest restart #{best.restart_id}: mean_sq_err={best.mean_sq_err:.6e}, "
        f"max_cut_frob={best.max_cut_err:.6e} (elapsed {best.elapsed_sec:.1f}s)"
    )

    audit: Dict[str, object] = {}
    if not args.skip_full_audit:
        t_aud = time.perf_counter()
        audit = full_1716_audit(best.V)
        print(
            f"Full 1716-cut audit ({time.perf_counter()-t_aud:.2f}s): "
            f"max_frob={audit['max_frob_1716']:.6e}, max_entry={audit['max_entry_1716']:.6e}, "
            f"eff_rank={audit['effective_rank']}, trace={audit['trace']:.8f}"
        )
        print(f"Spectrum (top to bottom): {[round(x, 6) for x in audit['spectrum']]}")

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = f"ame13_R{args.rank}_{args.ansatz}_{args.bitflip_parity}_{args.solver}"
    np.savez_compressed(out_dir / f"{stem}.npz", V=best.V, theta=best.theta)
    meta = {
        "rank": args.rank,
        "ansatz": args.ansatz,
        "bitflip_parity": args.bitflip_parity,
        "eigenspaces": param.eigenspaces,
        "solver": args.solver,
        "n_real_params": param.n_real_params,
        "n_cut_orbits": len(cuts),
        "best_restart": best.restart_id,
        "mean_sq_err": best.mean_sq_err,
        "max_cut_err": best.max_cut_err,
        "audit_1716": audit,
    }
    (out_dir / f"{stem}.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    print(f"Saved candidate to {out_dir / (stem + '.npz')} and {out_dir / (stem + '.json')}")


if __name__ == "__main__":
    main()
