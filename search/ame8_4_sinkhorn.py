#!/usr/bin/env python3
"""
AME(8, 4) Search: U(256) 4-Unitary Sinkhorn + Spherical L-BFGS-B with Symmetry & Block-Sparse Ansatzes
======================================================================================================
Target: FormalConjectures OpenQuantumProblem35.ame_8_4_open (ExistsAME 8 4).

A pure state |psi> in (C^4)^{otimes 8} (dimension 4^8 = 65536 = 256 x 256) is AME(8, 4)
iff for all 35 balanced bipartitions {A, A^c} (|A| = 4), the 256 x 256 reshaping U_A
of T = 16 * |psi> satisfies U_A @ U_A^dagger = I_256.

Supported ansatzes:
  - none    : full 65536-dim complex/real space (35 cuts)
  - z8      : cyclic Z_8 permutation symmetry across the 8 ququarts (reduces 35 cuts -> 6 orbits)
  - d8      : dihedral D_8 permutation symmetry across the 8 ququarts (reduces 35 cuts -> 5 orbits)
  - block16 : 16x16 block-sparse unitary structure in U(256), with --block-k nonzero 16x16 blocks
              per block-row (e.g., k=1 => 4096 entries, k=4 => 16384 entries; 35 cuts)
Optional --local-z4:
  Further restricts to states invariant under global Z_4 shift |x> -> |x + (1,1,1,1,1,1,1,1) mod 4>
  (4x fewer parameters; compatible with z8, d8, and none).

Usage:
  .venv_agent/bin/python ame8_4_sinkhorn.py --ansatz z8 --local-z4 --restarts 4 --sinkhorn-iters 40 --lbfgs-iters 500
  .venv_agent/bin/python ame8_4_sinkhorn.py --ansatz block16 --block-k 4 --restarts 4 --sinkhorn-iters 40 --lbfgs-iters 400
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

N = 8
D = 4
K = 4
DIM = D ** N          # 65536
DIM_A = D ** K        # 256
DIM_AC = D ** (N - K) # 256


# ---------------------------------------------------------------------------
# Cut orbits under Z_8 / D_8 (treating {A, A^c} as unordered bipartitions)
# ---------------------------------------------------------------------------

def canonical_bipartition(subset: Sequence[int]) -> Tuple[int, ...]:
    """Canonical representative of unordered bipartition {A, A^c}: the half containing 0."""
    s = tuple(sorted(subset))
    if 0 in s:
        return s
    s_set = set(s)
    return tuple(q for q in range(N) if q not in s_set)


def generate_group_perms(ansatz: str) -> List[Tuple[int, ...]]:
    if ansatz in ("none", "block16"):
        return [tuple(range(N))]
    if ansatz == "z8":
        return [tuple((i + t) % N for i in range(N)) for t in range(N)]
    if ansatz == "d8":
        perms = []
        for mult in (1, N - 1):
            for t in range(N):
                perms.append(tuple((mult * i + t) % N for i in range(N)))
        return perms
    raise ValueError(f"Unknown ansatz: {ansatz}")


def build_cut_orbits(ansatz: str) -> Tuple[List[Tuple[int, ...]], np.ndarray]:
    """Partition the 35 balanced 4-ququart bipartitions into G-orbits."""
    all_cuts = [(0,) + rest for rest in itertools.combinations(range(1, N), K - 1)]
    assert len(all_cuts) == 35
    perms = generate_group_perms(ansatz)
    seen = set()
    reps: List[Tuple[int, ...]] = []
    weights: List[int] = []
    for cut in all_cuts:
        if cut in seen:
            continue
        orbit = {canonical_bipartition([p[q] for q in cut]) for p in perms}
        seen.update(orbit)
        reps.append(min(orbit))
        weights.append(len(orbit))
    assert sum(weights) == 35
    return reps, np.array(weights, dtype=np.float64)


def build_cut_perm_tables(cuts: Sequence[Tuple[int, ...]]) -> Tuple[np.ndarray, np.ndarray]:
    num_cuts = len(cuts)
    perms = np.empty((num_cuts, DIM), dtype=np.int32)
    inv_perms = np.empty((num_cuts, DIM), dtype=np.int32)
    xs = np.arange(DIM, dtype=np.int32)

    for c_idx, cut in enumerate(cuts):
        cut_set = set(cut)
        comp = [q for q in range(N) if q not in cut_set]
        a_val = np.zeros(DIM, dtype=np.int32)
        for q in cut:
            a_val = (a_val << 2) | ((xs >> (2 * (N - 1 - q))) & 3)
        ac_val = np.zeros(DIM, dtype=np.int32)
        for q in comp:
            ac_val = (ac_val << 2) | ((xs >> (2 * (N - 1 - q))) & 3)
        flat = (a_val << 8) | ac_val
        inv_perms[c_idx] = flat
        p = np.empty(DIM, dtype=np.int32)
        p[flat] = xs
        perms[c_idx] = p

    return perms, inv_perms


# ---------------------------------------------------------------------------
# Orthonormal subspace parameterizer for Z_8, D_8, local-Z_4, and 16x16 blocks
# ---------------------------------------------------------------------------

def permute_ququart_index(x: int, perm: Sequence[int]) -> int:
    """Apply ququart permutation q -> perm[q] to 16-bit integer x (8 base-4 digits)."""
    y = 0
    for q in range(N):
        digit = (x >> (2 * (N - 1 - q))) & 3
        y |= digit << (2 * (N - 1 - perm[q]))
    return y


def local_z4_shift_index(x: int, delta: int) -> int:
    """Add `delta` mod 4 to every ququart digit of x."""
    y = 0
    for q in range(N):
        shift = 2 * (N - 1 - q)
        d = (((x >> shift) & 3) + delta) & 3
        y |= d << shift
    return y


class Ame8Parameterizer:
    """
    Orthonormal linear embedding E: R^{n_real} -> C^{65536} (or R^{65536})
    such that ||E(theta)||_2 == ||theta||_2 and P(T) = E(E^dagger(T)) is the exact
    orthogonal projection onto the ansatz subspace.
    """

    def __init__(
        self,
        ansatz: str,
        real_only: bool = False,
        local_z4: bool = False,
        block_k: int = 4,
        seed: int = 20261201,
    ) -> None:
        self.ansatz = ansatz
        self.real_only = real_only
        self.local_z4 = local_z4
        self.block_k = block_k

        if ansatz == "none" and not local_z4:
            self.mode = "full"
            self.n_complex = DIM
            self.n_real = DIM if real_only else 2 * DIM
            return

        if ansatz == "block16":
            self.mode = "mask"
            rng = np.random.default_rng(seed)
            # Build 16x16 block mask with exactly block_k nonzero 16x16 blocks per row/col
            # using a k-regular circulant + random permutation of block rows/cols.
            block_mask = np.zeros((16, 16), dtype=np.bool_)
            for r in range(16):
                for offset in range(block_k):
                    block_mask[r, (r + offset) % 16] = True
            rp = rng.permutation(16)
            cp = rng.permutation(16)
            block_mask = block_mask[rp][:, cp]
            full_mask = np.kron(block_mask, np.ones((16, 16), dtype=np.bool_)).reshape(DIM)
            self.active_idx = np.nonzero(full_mask)[0].astype(np.int32)
            self.n_complex = int(self.active_idx.size)
            self.n_real = self.n_complex if real_only else 2 * self.n_complex
            return

        # Orbit-averaging mode for z8, d8, and/or local_z4
        self.mode = "orbits"
        perms = generate_group_perms(ansatz)
        deltas = [0, 1, 2, 3] if local_z4 else [0]

        # Precompute orbit partition of {0..65535}
        orbit_id = np.full(DIM, -1, dtype=np.int32)
        orbit_sizes: List[int] = []
        oid = 0
        for x in range(DIM):
            if orbit_id[x] != -1:
                continue
            orb = set()
            for p in perms:
                xp = permute_ququart_index(x, p)
                for dl in deltas:
                    orb.add(local_z4_shift_index(xp, dl))
            for y in orb:
                orbit_id[y] = oid
            orbit_sizes.append(len(orb))
            oid += 1

        self.orbit_id = orbit_id
        self.num_orbits = oid
        self.inv_sqrt_sizes = 1.0 / np.sqrt(np.array(orbit_sizes, dtype=np.float64))
        self.n_complex = oid
        self.n_real = oid if real_only else 2 * oid

    def unpack_theta(self, x: np.ndarray) -> np.ndarray:
        if self.real_only:
            return x
        n = self.n_complex
        return x[:n] + 1j * x[n:]

    def pack_theta(self, z: np.ndarray) -> np.ndarray:
        if self.real_only:
            return z.real
        return np.concatenate([z.real, z.imag])

    def embed(self, x: np.ndarray) -> np.ndarray:
        z = self.unpack_theta(x)
        if self.mode == "full":
            return z
        if self.mode == "mask":
            T = np.zeros(DIM, dtype=np.float64 if self.real_only else np.complex128)
            T[self.active_idx] = z
            return T
        # Orbits mode: T[y] = z[orbit_id[y]] / sqrt(|orbit|)
        return (z * self.inv_sqrt_sizes)[self.orbit_id]

    def adjoint(self, g_T: np.ndarray) -> np.ndarray:
        if self.mode == "full":
            return self.pack_theta(g_T)
        if self.mode == "mask":
            return self.pack_theta(g_T[self.active_idx])
        # Sum g_T over each orbit and scale by 1/sqrt(|orbit|)
        if self.real_only:
            acc = np.bincount(self.orbit_id, weights=g_T.real, minlength=self.num_orbits)
            return acc * self.inv_sqrt_sizes
        acc_re = np.bincount(self.orbit_id, weights=g_T.real, minlength=self.num_orbits)
        acc_im = np.bincount(self.orbit_id, weights=g_T.imag, minlength=self.num_orbits)
        return np.concatenate([acc_re * self.inv_sqrt_sizes, acc_im * self.inv_sqrt_sizes])

    def project_T(self, T: np.ndarray) -> np.ndarray:
        if self.mode == "full":
            return T.real if self.real_only else T
        return self.embed(self.adjoint(T))

    def random_theta(self, rng: np.random.Generator) -> np.ndarray:
        v = rng.standard_normal(self.n_real)
        return 16.0 * (v / np.linalg.norm(v))


# ---------------------------------------------------------------------------
# Polar projection (Sinkhorn) & exact Wirtinger gradient across cut orbits
# ---------------------------------------------------------------------------

def polar_unitary(U: np.ndarray) -> np.ndarray:
    P, _s, Qh = np.linalg.svd(U, full_matrices=False)
    return P @ Qh


def sinkhorn_sweep_orbits(
    T: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
    param: Ame8Parameterizer,
    relax: float = 1.0,
) -> np.ndarray:
    """Weighted Cimmino polar projection over cut orbits, followed by subspace projection."""
    total_w = float(np.sum(weights))
    acc = np.zeros_like(T)
    for c_idx in range(len(weights)):
        U = T[perms[c_idx]].reshape(DIM_A, DIM_A)
        U_pol = polar_unitary(U)
        acc += (float(weights[c_idx]) / total_w) * U_pol.reshape(DIM)[inv_perms[c_idx]]
    out = (1.0 - relax) * T + relax * acc
    out = param.project_T(out)
    nrm = float(np.linalg.norm(out))
    if nrm > 0:
        out *= 16.0 / nrm
    return out


def loss_and_grad_orbits(
    T: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
) -> Tuple[float, float, np.ndarray]:
    num_cuts = len(weights)
    total_w = float(np.sum(weights))
    eye = np.eye(DIM_A, dtype=T.dtype)

    U = T[perms].reshape(num_cuts, DIM_A, DIM_A)
    gram = np.matmul(U, np.swapaxes(U.conj(), 1, 2))
    diff = gram - eye[None, :, :]
    err_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2))) / DIM_A
    loss = float(np.sum(weights * err_sq) / total_w)
    max_err = math.sqrt(max(float(np.max(err_sq)), 0.0))

    scale = (4.0 / (total_w * DIM_A)) * weights[:, None, None]
    g_U = scale * np.matmul(diff, U)
    g_flat = g_U.reshape(num_cuts, DIM)
    grad_T = np.zeros_like(T)
    for c_idx in range(num_cuts):
        grad_T += g_flat[c_idx][inv_perms[c_idx]]

    return loss, max_err, grad_T


def full_35_audit(T: np.ndarray) -> Dict[str, float]:
    """Independent audit over ALL 35 balanced bipartitions (no symmetry assumption)."""
    all_cuts = [(0,) + rest for rest in itertools.combinations(range(1, N), K - 1)]
    perms, _ = build_cut_perm_tables(all_cuts)
    eye = np.eye(DIM_A, dtype=T.dtype)
    U = T[perms].reshape(35, DIM_A, DIM_A)
    diff = np.matmul(U, np.swapaxes(U.conj(), 1, 2)) - eye[None, :, :]
    raw_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2)))
    return {
        "norm_T": float(np.linalg.norm(T)),
        "nnz_1e8": int(np.sum(np.abs(T) > 1e-8)),
        "mean_sq_35": float(np.mean(raw_sq) / DIM_A),
        "max_frob_35": math.sqrt(max(float(np.max(raw_sq) / DIM_A), 0.0)),
        "max_entry_35": float(np.max(np.abs(diff))),
    }


@dataclass
class RunRes:
    restart_id: int
    mean_sq: float
    max_frob: float
    elapsed_sec: float
    T: np.ndarray


def run_restart(
    restart_id: int,
    param: Ame8Parameterizer,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    weights: np.ndarray,
    sinkhorn_iters: int,
    lbfgs_iters: int,
    maxcor: int,
    tol: float,
    seed: int,
) -> RunRes:
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()
    theta = param.random_theta(rng)
    T = param.embed(theta)

    if sinkhorn_iters > 0:
        for it in range(1, sinkhorn_iters + 1):
            T = sinkhorn_sweep_orbits(T, perms, inv_perms, weights, param, relax=1.0)
            if it == 1 or it % max(1, sinkhorn_iters // 4) == 0 or it == sinkhorn_iters:
                loss, m_err, _ = loss_and_grad_orbits(T, perms, inv_perms, weights)
                print(
                    f"  [restart {restart_id} | SINKHORN {it:3d}/{sinkhorn_iters}] "
                    f"mean_sq={loss:.4e}  max_frob={m_err:.4e}  t={time.perf_counter()-t0:.1f}s",
                    flush=True,
                )
        theta = param.adjoint(T)
        theta *= 16.0 / np.linalg.norm(theta)

    if lbfgs_iters > 0:
        ev = [0]
        best_T = [T.copy()]
        best_err = [1e9]

        class EarlyStop(Exception):
            pass

        def fun_grad_spherical(x: np.ndarray) -> Tuple[float, np.ndarray]:
            ev[0] += 1
            norm_x = float(np.linalg.norm(x))
            x_hat = x / norm_x
            T_cur = param.embed(16.0 * x_hat)
            loss, m_err, g_T = loss_and_grad_orbits(T_cur, perms, inv_perms, weights)
            g_raw = param.adjoint(g_T)
            proj = float(np.dot(g_raw, x_hat))
            g_x = (16.0 / norm_x) * (g_raw - proj * x_hat)

            if m_err < best_err[0]:
                best_err[0] = m_err
                best_T[0] = T_cur.copy()
            if ev[0] == 1 or ev[0] % 100 == 0:
                print(
                    f"  [restart {restart_id} | L-BFGS-B ev {ev[0]:4d}] "
                    f"mean_sq={loss:.4e}  max_frob={m_err:.4e}  t={time.perf_counter()-t0:.1f}s",
                    flush=True,
                )
            if m_err <= tol:
                raise EarlyStop()
            return loss, g_x

        try:
            res = minimize(
                fun_grad_spherical,
                theta,
                method="L-BFGS-B",
                jac=True,
                options={"maxiter": lbfgs_iters, "maxcor": maxcor, "ftol": 1e-18, "gtol": 1e-12},
            )
            T = param.embed(16.0 * (res.x / np.linalg.norm(res.x)))
        except EarlyStop:
            T = best_T[0]
            print(f"  [restart {restart_id} | EARLY STOP] reached max_frob <= {tol:.1e}!", flush=True)

    loss, m_err, _ = loss_and_grad_orbits(T, perms, inv_perms, weights)
    elapsed = time.perf_counter() - t0
    print(
        f"  [restart {restart_id} DONE] mean_sq={loss:.4e}  max_frob={m_err:.4e} (t={elapsed:.1f}s)",
        flush=True,
    )
    return RunRes(restart_id, loss, m_err, elapsed, T)


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="AME(8, 4) U(256) symmetry & 16x16 block-sparse search.")
    p.add_argument("--ansatz", type=str, default="z8", choices=["none", "z8", "d8", "block16"])
    p.add_argument("--local-z4", action="store_true", help="Impose global Z_4 shift symmetry (4x reduction)")
    p.add_argument("--block-k", type=int, default=4, help="Nonzero 16x16 blocks per row for --ansatz block16")
    p.add_argument("--real", action="store_true", help="Restrict to real O(256)")
    p.add_argument("--sinkhorn-iters", type=int, default=40)
    p.add_argument("--lbfgs-iters", type=int, default=500)
    p.add_argument("--maxcor", type=int, default=50)
    p.add_argument("--restarts", type=int, default=3)
    p.add_argument("--tol", type=float, default=1e-11)
    p.add_argument("--seed", type=int, default=20261201)
    p.add_argument("--out-dir", type=str, default="checkpoints_ame8_4")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.perf_counter()
    cuts, weights = build_cut_orbits(args.ansatz)
    perms, inv_perms = build_cut_perm_tables(cuts)
    param = Ame8Parameterizer(
        ansatz=args.ansatz,
        real_only=args.real,
        local_z4=args.local_z4,
        block_k=args.block_k,
        seed=args.seed,
    )
    print(
        f"=== AME(8, 4) Search: ansatz={args.ansatz}, local_z4={args.local_z4}, "
        f"block_k={args.block_k}, real={args.real} ===\n"
        f"Setup in {time.perf_counter()-t0:.2f}s | cut_orbits={len(cuts)} (weights={weights.astype(int).tolist()}) | "
        f"real_params={param.n_real}",
        flush=True,
    )

    best: Optional[RunRes] = None
    for r_id in range(args.restarts):
        res = run_restart(
            restart_id=r_id,
            param=param,
            perms=perms,
            inv_perms=inv_perms,
            weights=weights,
            sinkhorn_iters=args.sinkhorn_iters,
            lbfgs_iters=args.lbfgs_iters,
            maxcor=args.maxcor,
            tol=args.tol,
            seed=args.seed + 1009 * r_id,
        )
        if best is None or res.mean_sq < best.mean_sq:
            best = res
        if res.max_frob <= args.tol:
            break

    assert best is not None
    aud = full_35_audit(best.T)
    print(
        f"\nFull 35-cut audit (best restart #{best.restart_id}): "
        f"mean_sq_35={aud['mean_sq_35']:.6e}, max_frob_35={aud['max_frob_35']:.6e}, "
        f"max_entry_35={aud['max_entry_35']:.6e}, nnz={aud['nnz_1e8']}/65536",
        flush=True,
    )
    tag = f"{args.ansatz}_z4{int(args.local_z4)}_k{args.block_k}"
    np.savez_compressed(out_dir / f"ame8_4_{tag}.npz", T=best.T)
    (out_dir / f"ame8_4_{tag}.json").write_text(
        json.dumps({"args": vars(args), "audit_35": aud}, indent=2),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
