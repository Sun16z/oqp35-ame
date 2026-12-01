#!/usr/bin/env python3
"""
Warm-Started Non-CWS Rank Compression: R=16 -> R=15 -> R=13 for AME(13, 26)
===========================================================================
Starts from the exact d(G)=5 13-qubit graph state and exact R=16 linear CWS
6-uniform mixed state discovered by cws13_milp.py:
  - adj_rows = [378, 2441, 4744, 1191, 3169, 3609, 657, 1358, 5763, 6500, 4536, 4658, 3844]
  - basis    = [4419, 3788, 7644, 180]

Experiments executed:
  0. Exact 1716-cut verification of V_16 (sanity check: max_frob_1716 ~ 1e-15).
  1. Strategy A (Ky Fan Spectral-Tail Homotopy):
       Start from V_16 + tiny complex non-CWS perturbation.
       Minimize L_6unif(V) + mu * sum_{j=1}^{16-R} lambda_j(V^dag V)
       with increasing mu schedule, then truncate to top-R singular vectors
       and polish with exact-gradient L-BFGS-B in full C^{8192 x R}.
  2. Strategy B (Subspace Isometry Projection + Non-CWS Perturbation):
       Form V_0 = normalize(V_16 @ Q_{16 x R} + eps * Z) for Haar isometry Q,
       then polish with exact-gradient L-BFGS-B in full C^{8192 x R}.
  Tests both R=15 (nearest non-stabilizer rank below 16) and R=13 (AME(13, 26) target).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize

N = 13
K = 6
DIM = 1 << N          # 8192
DIM_A = 1 << K        # 64
DIM_AC = 1 << (N - K) # 128
INV_DIM_A = 1.0 / DIM_A

# Exact d(G)=5 graph & R=16 linear CWS basis from cws13_milp.py
D5_ADJ_ROWS = [378, 2441, 4744, 1191, 3169, 3609, 657, 1358, 5763, 6500, 4536, 4658, 3844]
R16_BASIS = [4419, 3788, 7644, 180]


def span_codewords(basis: Sequence[int]) -> List[int]:
    out = [0]
    for b in basis:
        out = out + [x ^ b for x in out]
    return sorted(set(out))


def build_exact_v16(adj_rows: Sequence[int] = D5_ADJ_ROWS, basis: Sequence[int] = R16_BASIS) -> np.ndarray:
    """
    Construct the exact 8192 x 16 factor V_16 for rho_16 = (1/16) sum_{c in C_16} Z^c |G><G| Z^c.
    """
    xs = np.arange(DIM, dtype=np.uint16)
    # Graph phase: sum_{i < j} Gamma_{ij} x_i x_j mod 2
    phase_parity = np.zeros(DIM, dtype=np.uint16)
    for i in range(N):
        xi = (xs >> i) & 1
        upper_mask = adj_rows[i] >> (i + 1)
        for j in range(i + 1, N):
            if (upper_mask >> (j - i - 1)) & 1:
                xj = (xs >> j) & 1
                phase_parity ^= (xi & xj)
    g_state = np.where(phase_parity == 0, 1.0, -1.0).astype(np.complex128) / math.sqrt(DIM)

    cws = span_codewords(basis)
    assert len(cws) == 16
    V = np.empty((DIM, 16), dtype=np.complex128)
    scale = 1.0 / math.sqrt(16.0)
    for col, c in enumerate(cws):
        inter = xs & np.uint16(c)
        p = inter ^ (inter >> 8)
        p ^= p >> 4
        p ^= p >> 2
        p ^= p >> 1
        z_signs = np.where((p & 1) == 0, 1.0, -1.0)
        V[:, col] = scale * z_signs * g_state
    return V


def build_all_1716_perms() -> Tuple[np.ndarray, np.ndarray]:
    cuts = list(itertools.combinations(range(N), K))
    num_cuts = len(cuts)
    perms = np.empty((num_cuts, DIM), dtype=np.int32)
    inv_perms = np.empty((num_cuts, DIM), dtype=np.int32)
    xs = np.arange(DIM, dtype=np.int32)
    for c_idx, cut in enumerate(cuts):
        cut_set = set(cut)
        comp = [q for q in range(N) if q not in cut_set]
        a_bits = np.zeros(DIM, dtype=np.int32)
        for j, q in enumerate(cut):
            a_bits |= ((xs >> q) & 1) << j
        ac_bits = np.zeros(DIM, dtype=np.int32)
        for j, q in enumerate(comp):
            ac_bits |= ((xs >> q) & 1) << j
        flat = (a_bits << (N - K)) | ac_bits
        inv_perms[c_idx] = flat
        p = np.empty(DIM, dtype=np.int32)
        p[flat] = xs
        perms[c_idx] = p
    return perms, inv_perms


def loss_and_grad_1716(
    V: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    batch_size: int = 44,
) -> Tuple[float, float, np.ndarray]:
    """
    Batched computation of mean_sq Frobenius error across all 1716 cuts,
    max single-cut Frobenius error, and exact Wirtinger gradient 4*(rho_A - I/64) M.
    """
    num_cuts = perms.shape[0]
    rank = V.shape[1]
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=np.complex128)
    loss_sum = 0.0
    max_err = 0.0
    grad_V = np.zeros_like(V)
    inv_num = 1.0 / num_cuts

    for b0 in range(0, num_cuts, batch_size):
        b1 = min(num_cuts, b0 + batch_size)
        B = b1 - b0
        # M shape: (B, 64, 128*rank)
        M = V[perms[b0:b1]].reshape(B, DIM_A, DIM_AC * rank)
        rho_A = np.matmul(M, np.swapaxes(M.conj(), 1, 2))  # (B, 64, 64)
        diff = rho_A - eye_scaled[None, :, :]
        err_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2)))  # (B,)
        loss_sum += float(np.sum(err_sq))
        b_max = math.sqrt(max(float(np.max(err_sq)), 0.0))
        if b_max > max_err:
            max_err = b_max
        g_M = (4.0 * inv_num) * np.matmul(diff, M)  # (B, 64, 128*rank)
        g_flat = g_M.reshape(B, DIM, rank)
        for k in range(B):
            grad_V += g_flat[k][inv_perms[b0 + k]]

    return loss_sum * inv_num, max_err, grad_V


def audit_V(V: np.ndarray, perms: np.ndarray) -> Dict[str, object]:
    rank = V.shape[1]
    eye_scaled = INV_DIM_A * np.eye(DIM_A, dtype=np.complex128)
    max_frob = 0.0
    max_entry = 0.0
    mean_sq = 0.0
    batch_size = 44
    for b0 in range(0, perms.shape[0], batch_size):
        b1 = min(perms.shape[0], b0 + batch_size)
        B = b1 - b0
        M = V[perms[b0:b1]].reshape(B, DIM_A, DIM_AC * rank)
        diff = np.matmul(M, np.swapaxes(M.conj(), 1, 2)) - eye_scaled[None, :, :]
        err_sq = np.real(np.sum(diff.conj() * diff, axis=(1, 2)))
        mean_sq += float(np.sum(err_sq))
        max_frob = max(max_frob, math.sqrt(max(float(np.max(err_sq)), 0.0)))
        max_entry = max(max_entry, float(np.max(np.abs(diff))))
    gram = V.conj().T @ V
    evals = np.sort(np.maximum(np.linalg.eigvalsh(gram), 0.0))[::-1]
    return {
        "rank_cols": rank,
        "eff_rank_1e8": int(np.sum(evals > 1e-8)),
        "trace": float(np.real(np.trace(gram))),
        "mean_sq_1716": mean_sq / perms.shape[0],
        "max_frob_1716": max_frob,
        "max_entry_1716": max_entry,
        "spectrum": [round(float(x), 6) for x in evals],
    }


def pack(V: np.ndarray) -> np.ndarray:
    return np.concatenate([V.real.ravel(), V.imag.ravel()])


def unpack(x: np.ndarray, rank: int) -> np.ndarray:
    n = DIM * rank
    return (x[:n] + 1j * x[n:]).reshape(DIM, rank)


def polish_lbfgs(
    V_init: np.ndarray,
    perms: np.ndarray,
    inv_perms: np.ndarray,
    maxiter: int = 120,
    maxcor: int = 30,
    tol: float = 1e-10,
    log_every: int = 20,
    tail_drop: int = 0,
    mu_tail: float = 0.0,
    label: str = "L-BFGS-B",
) -> Tuple[np.ndarray, float, float]:
    """
    Exact-gradient L-BFGS-B on V in C^{8192 x R}.
    If tail_drop > 0 and mu_tail > 0, adds Ky Fan penalty:
      mu_tail * sum_{j=1}^{tail_drop} lambda_j(V^dag V)
    whose exact Wirtinger gradient wrt V^* (and matching real/imag grad) is 2 * mu_tail * V @ P_tail.
    """
    rank = V_init.shape[1]
    t0 = time.perf_counter()
    ev = [0]
    best_state = {"V": V_init.copy(), "loss": 1e9, "max_err": 1e9}

    class EarlyStop(Exception):
        pass

    def fun_and_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        ev[0] += 1
        V = unpack(x, rank)
        loss_u, max_err, g_V = loss_and_grad_1716(V, perms, inv_perms)
        total_loss = loss_u

        if tail_drop > 0 and mu_tail > 0.0:
            gram = V.conj().T @ V
            evals, evecs = np.linalg.eigh(gram)  # ascending
            tail_sum = float(np.sum(np.maximum(evals[:tail_drop], 0.0)))
            total_loss += mu_tail * tail_sum
            U_tail = evecs[:, :tail_drop]
            # d/dt sum_{j<=m} lam_j((V+tH)^dag (V+tH)) = 2 Re <V U_tail U_tail^dag, H>
            g_V = g_V + (2.0 * mu_tail) * (V @ (U_tail @ U_tail.conj().T))

        if loss_u < best_state["loss"]:
            best_state["V"] = V.copy()
            best_state["loss"] = loss_u
            best_state["max_err"] = max_err

        if log_every > 0 and (ev[0] == 1 or ev[0] % log_every == 0):
            tail_str = ""
            if tail_drop > 0 and mu_tail > 0.0:
                gram = V.conj().T @ V
                evals = np.linalg.eigvalsh(gram)
                tail_str = f"  tail_sum={float(np.sum(evals[:tail_drop])):.3e}"
            print(
                f"  [{label} ev {ev[0]:4d}] unif_sq={loss_u:.3e}  max_frob={max_err:.3e}"
                f"{tail_str}  t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )

        if tail_drop == 0 and max_err <= tol:
            raise EarlyStop()
        return total_loss, pack(g_V)

    try:
        res = minimize(
            fun_and_grad,
            pack(V_init),
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": maxiter, "maxcor": maxcor, "ftol": 1e-18, "gtol": 1e-12},
        )
        V_out = unpack(res.x, rank)
    except EarlyStop:
        V_out = best_state["V"]
        print(f"  [{label}] EARLY STOP: max_frob <= {tol:.1e}!", flush=True)

    V_out = V_out / np.linalg.norm(V_out)
    loss_u, max_err, _ = loss_and_grad_1716(V_out, perms, inv_perms)
    print(
        f"  [{label} DONE ({ev[0]} ev)] unif_sq={loss_u:.3e}  max_frob={max_err:.3e}  "
        f"t={time.perf_counter()-t0:.1f}s",
        flush=True,
    )
    return V_out, loss_u, max_err


def truncate_to_rank(V: np.ndarray, target_rank: int) -> np.ndarray:
    """Project V onto its top `target_rank` right singular vectors and renormalize."""
    gram = V.conj().T @ V
    evals, evecs = np.linalg.eigh(gram)
    top_vecs = evecs[:, -target_rank:]
    V_trunc = V @ top_vecs
    return V_trunc / np.linalg.norm(V_trunc)


def random_haar_isometry(m: int, r: int, rng: np.random.Generator) -> np.ndarray:
    Z = rng.standard_normal((m, r)) + 1j * rng.standard_normal((m, r))
    Q, _ = np.linalg.qr(Z)
    return Q[:, :r]


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Warm-started R=16 -> R=15 / R=13 non-CWS compression search.")
    p.add_argument("--target-rank", type=int, default=13, choices=[9, 10, 11, 12, 13, 14, 15])
    p.add_argument("--homotopy-iters", type=int, default=40, help="L-BFGS-B iters per mu stage in Strategy A")
    p.add_argument("--polish-iters", type=int, default=100, help="Final L-BFGS-B polish iters")
    p.add_argument("--eps", type=float, default=1e-2, help="Complex non-CWS perturbation amplitude")
    p.add_argument("--seed", type=int, default=20261201)
    p.add_argument("--out-dir", type=str, default="checkpoints_compress")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    rng = np.random.default_rng(args.seed)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    print("=== Step 0: Building Exact d=5 Graph State & R=16 Stabilizer Seed ===")
    t0 = time.perf_counter()
    V16 = build_exact_v16()
    perms, inv_perms = build_all_1716_perms()
    aud16 = audit_V(V16, perms)
    print(
        f"Seed V_16 1716-cut audit ({time.perf_counter()-t0:.2f}s): "
        f"max_frob={aud16['max_frob_1716']:.3e}, max_entry={aud16['max_entry_1716']:.3e}, "
        f"eff_rank={aud16['eff_rank_1e8']}, trace={aud16['trace']:.8f}",
        flush=True,
    )
    assert aud16["max_frob_1716"] < 1e-13, f"Seed V_16 failed audit: {aud16}"

    R = args.target_rank
    tail_drop = 16 - R

    # ------------------------------------------------------------------
    # Strategy A: Ky Fan spectral-tail homotopy 16 -> R + truncate + polish
    # ------------------------------------------------------------------
    print(f"\n=== Strategy A: Ky Fan Homotopy (16 -> {R}, drop={tail_drop}, eps={args.eps}) ===", flush=True)
    Z16 = rng.standard_normal(V16.shape) + 1j * rng.standard_normal(V16.shape)
    Z16 /= np.linalg.norm(Z16)
    V_hom = V16 + args.eps * Z16
    V_hom /= np.linalg.norm(V_hom)

    for mu in (1e-4, 5e-4, 2e-3, 1e-2):
        V_hom, _, _ = polish_lbfgs(
            V_hom,
            perms,
            inv_perms,
            maxiter=args.homotopy_iters,
            maxcor=25,
            log_every=20,
            tail_drop=tail_drop,
            mu_tail=mu,
            label=f"Hom-mu={mu:.0e}",
        )
    gram_hom = V_hom.conj().T @ V_hom
    evals_hom = np.sort(np.maximum(np.linalg.eigvalsh(gram_hom), 0.0))[::-1]
    print(f"  Post-homotopy spectrum (16 -> {R}): {[round(float(x), 5) for x in evals_hom]}", flush=True)

    V_A = truncate_to_rank(V_hom, R)
    V_A, loss_A, max_A = polish_lbfgs(
        V_A,
        perms,
        inv_perms,
        maxiter=args.polish_iters,
        maxcor=30,
        log_every=20,
        label=f"StratA-Polish-R{R}",
    )
    aud_A = audit_V(V_A, perms)
    print(f"Strategy A (R={R}) final audit: {aud_A}", flush=True)

    # ------------------------------------------------------------------
    # Strategy B: Haar Isometry Subspace Projection V_16 @ Q_{16 x R} + polish
    # ------------------------------------------------------------------
    print(f"\n=== Strategy B: Isometry Subspace Warm-Start (V_16 @ Q_{{16x{R}}} + eps={args.eps}) ===", flush=True)
    Q = random_haar_isometry(16, R, rng)
    V_B0 = V16 @ Q
    V_B0 /= np.linalg.norm(V_B0)
    Z_B = rng.standard_normal(V_B0.shape) + 1j * rng.standard_normal(V_B0.shape)
    Z_B /= np.linalg.norm(Z_B)
    V_B0 = V_B0 + args.eps * Z_B
    V_B0 /= np.linalg.norm(V_B0)

    V_B, loss_B, max_B = polish_lbfgs(
        V_B0,
        perms,
        inv_perms,
        maxiter=args.polish_iters,
        maxcor=30,
        log_every=20,
        label=f"StratB-Polish-R{R}",
    )
    aud_B = audit_V(V_B, perms)
    print(f"Strategy B (R={R}) final audit: {aud_B}", flush=True)

    best_V, best_aud, best_tag = (V_A, aud_A, "StratA") if loss_A <= loss_B else (V_B, aud_B, "StratB")
    stem = f"ame13_compress_R{R}_{best_tag}"
    np.savez_compressed(out_dir / f"{stem}.npz", V=best_V)
    (out_dir / f"{stem}.json").write_text(
        json.dumps({"target_rank": R, "best_strategy": best_tag, "audit_A": aud_A, "audit_B": aud_B}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved best R={R} candidate ({best_tag}, max_frob={best_aud['max_frob_1716']:.3e}) to {out_dir / (stem + '.npz')}")


if __name__ == "__main__":
    main()
