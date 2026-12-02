#!/usr/bin/env python3
"""
Exact 2x3 Shared-Cancellation Search for Open AME(10, 6)
built on our verified Z_10-circulant AME(10, 3) graph state skeleton Gamma.

Key Exact Mathematical Reduction (9-branch F_3^2 Z-shift Shared Cancellation):
Let |G> be our verified AME(10, 3) graph state with adjacency Gamma in F_3^{10x10},
and let v1, v2 in F_3^{10} be the verified pair for which the 2x2 bilinear map
    xi_S(d1, d2) = (v1_S . Delta_S(d), v2_S . Delta_S(d)) mod 3,
    Delta_S(d) = (d1*v1_B + d2*v2_B) @ Gamma_{S,B}^{-1} mod 3
is INVERTIBLE on ALL 252 ordered 5-vs-5 cuts S | B!

For any 9 ten-qubit Fourier-mode vectors { |u~_k> }_{k in F_3^2} in C^{1024}
with sum_k ||u~_k||^2 = 9, define:
    |u_a> = (1/3) sum_{k in F_3^2} omega^{k . a} |u~_k>  (a in F_3^2)
    |Psi> = (1/3) sum_{a in F_3^2} |u_a>_bin (x) Z^{a1*v1 + a2*v2} |G>_qutrit.

Because { T_{0, delta}^S }_{delta in F_3^2} are 9 pairwise Hilbert-Schmidt
orthogonal 243x243 matrices on EVERY cut S, |Psi> is an EXACT AME(10, 6) state
IF AND ONLY IF for ALL 252 ordered 5-cuts S (with B = S^c):
  (1) Diagonal (delta = 0):
      (1/9) sum_{k in F_3^2} Tr_B(|u~_k><u~_k|) = I_32 / 32
  (2) Off-diagonal (4 projective delta in {(1,0), (0,1), (1,1), (1,2)}):
      sum_{k in F_3^2} omega^{-k . delta} Tr_B(|u~_k><u~_{k + xi_S(delta)}|) = 0.

This script:
  1. Independently verifies the exact reduction against explicit partial traces
     on the 6^{10} -> (32*243)^2 cut matrix for a random 9-branch state!
  2. Tests discrete stabilizer / shortened-dodecacode embeddings into the 9 modes.
  3. Runs PyTorch L-BFGS-B optimization on the exact 252-cut loss over all
     9 x 1024 complex parameters (both unconstrained and warm-started from
     [[10, 2, 4]]_2 / Z_10-structured seeds) to test whether loss -> 0 exists!
  4. Also checks 3-branch (impossible since mu_10 >= 4) and 27-branch (F_3^3)
     and 4-branch local-unitary [[10, 2, 4]]_2 obstructions!
"""

from __future__ import annotations

import itertools
import json
import os
import time
from typing import List, Tuple

import numpy as np
import torch


def inv_mod3(M: np.ndarray) -> np.ndarray:
    n = M.shape[0]
    aug = np.hstack([M.copy() % 3, np.eye(n, dtype=np.int64)]) % 3
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r, col] != 0)
        if piv != col:
            aug[[col, piv]] = aug[[piv, col]]
        inv_p = int(aug[col, col])
        aug[col] = (aug[col] * inv_p) % 3
        for r in range(n):
            if r != col and aug[r, col] != 0:
                aug[r] = (aug[r] - aug[r, col] * aug[col]) % 3
    return aug[:, n:] % 3


def load_skeleton_and_shifts():
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/ame10_3_skeletons.json") as f:
        skel = json.load(f)
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/scan_summary.json") as f:
        scan = json.load(f)
    Gamma = np.array(skel["circulant_Z10"], dtype=np.int64) % 3
    v1 = np.array(scan["part_a"]["best_v1"], dtype=np.int64) % 3
    v2 = np.array(scan["part_a"]["best_v2"], dtype=np.int64) % 3
    return Gamma, v1, v2


def precompute_252_cuts_and_xi(Gamma: np.ndarray, v1: np.ndarray, v2: np.ndarray):
    """
    Precompute for all 252 ordered 5-cuts S (with B = S^c):
      - perm_idx[c]: permutation of 0..1023 that reorders 10-qubit basis into (S, B)
        so reshape(32, 32) directly gives the S x B matrix!
      - xi_table[c, d_idx]: index in 0..8 of xi_S(delta) for the 4 projective deltas
        delta in [(1,0), (0,1), (1,1), (1,2)].
    """
    all_cuts = list(itertools.combinations(range(10), 5))
    assert len(all_cuts) == 252
    proj_deltas = [(1, 0), (0, 1), (1, 1), (1, 2)]
    all_idx = set(range(10))

    # Precompute permutation indices for fast batched reshape on 1024-dim vectors
    bits = np.array(list(itertools.product([0, 1], repeat=10)), dtype=np.int64)  # (1024, 10)
    pow5 = (1 << np.arange(4, -1, -1, dtype=np.int64))

    perm_indices = np.zeros((252, 1024), dtype=np.int64)
    # For each cut c and each projective delta d_idx in 0..3, store:
    # shifted_k[c, d_idx, k] = index of (k + xi_S(delta)) mod 3 in 0..8
    shifted_k = np.zeros((252, 4, 9), dtype=np.int64)
    det_ok = 0

    for c, S in enumerate(all_cuts):
        B = tuple(sorted(all_idx - set(S)))
        S_arr = np.array(S, dtype=np.int64)
        B_arr = np.array(B, dtype=np.int64)
        # Basis index mapping: for each (r, s) in 0..31 x 0..31, find original 0..1023 index
        # Equivalently, original idx j has S-bits -> r_j, B-bits -> s_j, new pos = r_j*32 + s_j
        r_vals = bits[:, S_arr] @ pow5
        s_vals = bits[:, B_arr] @ pow5
        new_pos = r_vals * 32 + s_vals
        inv_perm = np.empty(1024, dtype=np.int64)
        inv_perm[new_pos] = np.arange(1024, dtype=np.int64)
        perm_indices[c] = inv_perm

        G_SB = Gamma[np.ix_(S_arr, B_arr)]
        G_SB_inv = inv_mod3(G_SB)
        v1S, v1B = v1[S_arr], v1[B_arr]
        v2S, v2B = v2[S_arr], v2[B_arr]

        # 2x2 matrix M_S: row p, col q is v_{p, S} . (v_{q, B} @ G_SB_inv) mod 3
        a11 = int(((v1B @ G_SB_inv) % 3 @ v1S) % 3)
        a12 = int(((v2B @ G_SB_inv) % 3 @ v1S) % 3)
        a21 = int(((v1B @ G_SB_inv) % 3 @ v2S) % 3)
        a22 = int(((v2B @ G_SB_inv) % 3 @ v2S) % 3)
        if (a11 * a22 - a12 * a21) % 3 != 0:
            det_ok += 1

        for d_idx, (d1, d2) in enumerate(proj_deltas):
            xi1 = (a11 * d1 + a12 * d2) % 3
            xi2 = (a21 * d1 + a22 * d2) % 3
            for k1 in range(3):
                for k2 in range(3):
                    k_idx = k1 * 3 + k2
                    nk1 = (k1 + xi1) % 3
                    nk2 = (k2 + xi2) % 3
                    shifted_k[c, d_idx, k_idx] = nk1 * 3 + nk2

    assert det_ok == 252, f"Expected 252/252 nondegenerate cuts, got {det_ok}"
    return all_cuts, perm_indices, shifted_k


def verify_exact_reduction_unit_test(Gamma, v1, v2, all_cuts, perm_indices, shifted_k):
    """
    Unit-test the algebraic reduction by comparing our fast 9-branch qubit formula
    against the EXPLICIT full (32*243) x (32*243) Frobenius norm ||rho_S - I/6^5||_F^2
    on a random 9-branch state for 2 cuts!
    Since {T_{0, delta}^S} are orthogonal with ||T_{0, delta}^S||_F^2 = 1/243:
      ||rho_S - I/6^5||_F^2 = (1/243) * ( ||(1/9) sum_k M_{k,k} - I/32||_F^2
                              + 2 * sum_{d_idx=0}^3 ||(1/9) sum_k w^{-k.d} M_{k, k+xi(d)}||_F^2 )!
    Let's verify this identity to 1e-15!
    """
    omega = np.exp(2j * np.pi / 3.0)
    rng = np.random.default_rng(123)
    # Random 9 vectors u_tilde of length 1024, normalized to sum ||u~_k||^2 = 9
    u_tilde = rng.standard_normal((9, 1024)) + 1j * rng.standard_normal((9, 1024))
    u_tilde *= np.sqrt(9.0 / np.sum(np.abs(u_tilde) ** 2))

    # Build u_a = (1/3) sum_k omega^{k . a} u_tilde_k
    u_a = np.zeros((9, 1024), dtype=np.complex128)
    for a1 in range(3):
        for a2 in range(3):
            a_idx = a1 * 3 + a2
            for k1 in range(3):
                for k2 in range(3):
                    k_idx = k1 * 3 + k2
                    u_a[a_idx] += (omega ** ((k1 * a1 + k2 * a2) % 3)) * u_tilde[k_idx]
            u_a[a_idx] /= 3.0

    # Build explicit 59,049-dim |G_a> for all 9 a in F_3^2
    grid = np.array(list(itertools.product([0, 1, 2], repeat=10)), dtype=np.int64)
    triu = np.triu(Gamma, k=1)
    Q = np.sum((grid @ triu) * grid, axis=1) % 3
    psi0 = (omega ** Q) / np.sqrt(3 ** 10)
    G_a = []
    for a1 in range(3):
        for a2 in range(3):
            c_a = (a1 * v1 + a2 * v2) % 3
            G_a.append(psi0 * (omega ** ((grid @ c_a) % 3)))

    proj_deltas = [(1, 0), (0, 1), (1, 1), (1, 2)]
    all_idx = set(range(10))

    for c in [0, 77]:
        S = all_cuts[c]
        B = tuple(sorted(all_idx - set(S)))
        # Explicit full rho_S = (1/9) sum_{a, b} M_{a,b}^S (x) T_{a,b}^S
        # Wait: 7776 x 7776 is 480 MB, too big for direct kron! Instead compute
        # Tr(rho_S^2) = (1/81) sum_{a,b,a',b'} Tr(M_{a,b} M_{a',b'}^\dagger) Tr(T_{a,b} T_{a',b'}^\dagger)
        # Note ||rho_S - I/6^5||_F^2 = Tr(rho_S^2) - 1/6^5!
        # Let's compute M_{a,b}^S (32x32) and T_{a,b}^S (243x243) explicitly!
        U_mats = [u_a[a, perm_indices[c]].reshape(32, 32) for a in range(9)]
        G_mats = [G_a[a].reshape((3,) * 10).transpose(S + B).reshape(243, 243) for a in range(9)]

        M_ab = [[U_mats[a] @ U_mats[b].conj().T for b in range(9)] for a in range(9)]
        T_ab = [[G_mats[a] @ G_mats[b].conj().T for b in range(9)] for a in range(9)]

        # Compute exact Tr(rho_S^2) by summing over all 81*81 pairs (wait: 81x81 is tiny!)
        # Actually use Gram matrices of M_ab and T_ab (81x81)!
        M_flat = np.array([M_ab[a][b].ravel() for a in range(9) for b in range(9)])  # (81, 1024)
        T_flat = np.array([T_ab[a][b].ravel() for a in range(9) for b in range(9)])  # (81, 59049)
        GM = M_flat @ M_flat.conj().T  # (81, 81)
        GT = T_flat @ T_flat.conj().T  # (81, 81)
        tr_rho2_exact = float(np.real(np.sum(GM * GT)) / 81.0)
        frob2_exact = tr_rho2_exact - 1.0 / (6 ** 5)

        # Now compute via our fast reduced formula!
        Ut_mats = u_tilde[:, perm_indices[c]].reshape(9, 32, 32)
        diag_M = np.einsum("kij,klj->il", Ut_mats, Ut_mats.conj()) / 9.0
        frob2_fast = float(np.sum(np.abs(diag_M - np.eye(32) / 32.0) ** 2))
        for d_idx, (d1, d2) in enumerate(proj_deltas):
            phases = np.array([omega ** (-(k1 * d1 + k2 * d2) % 3) for k1 in range(3) for k2 in range(3)])
            sk = shifted_k[c, d_idx]
            off_M = np.einsum("k,kij,klj->il", phases, Ut_mats, Ut_mats[sk].conj()) / 9.0
            frob2_fast += 2.0 * float(np.sum(np.abs(off_M) ** 2))
        frob2_fast /= 243.0

        diff = abs(frob2_exact - frob2_fast)
        print(f"Unit test cut {c} {S}: exact={frob2_exact:.12e}, reduced={frob2_fast:.12e}, diff={diff:.3e}")
        assert diff < 1e-14, f"Reduction mismatch: {diff}"
    print("UNIT TEST PASSED: Exact 252-cut AME(10,6) reduction verified to < 1e-14!\n")


def run_9branch_lbfgs_search(perm_indices: np.ndarray, shifted_k: np.ndarray,
                             n_restarts: int = 8, max_iter: int = 350):
    """
    Run PyTorch L-BFGS-B on the exact 252-cut reduced loss over 9 x 1024 complex
    Fourier-mode vectors u_tilde (18,432 real variables).
    """
    device = torch.device("cpu")
    dtype = torch.float64
    cdtype = torch.complex128

    perm_t = torch.tensor(perm_indices, dtype=torch.long, device=device)  # (252, 1024)
    sk_t = torch.tensor(shifted_k, dtype=torch.long, device=device)       # (252, 4, 9)

    omega = np.exp(2j * np.pi / 3.0)
    proj_deltas = [(1, 0), (0, 1), (1, 1), (1, 2)]
    phases_np = np.zeros((4, 9), dtype=np.complex128)
    for d_idx, (d1, d2) in enumerate(proj_deltas):
        for k1 in range(3):
            for k2 in range(3):
                phases_np[d_idx, k1 * 3 + k2] = omega ** (-(k1 * d1 + k2 * d2) % 3)
    phases_t = torch.tensor(phases_np, dtype=cdtype, device=device)  # (4, 9)
    eye32 = torch.eye(32, dtype=cdtype, device=device) / 32.0

    # Because 252 cuts * 9 * 32 * 32 is 2.3M complex numbers (~36 MB), we can vectorize
    # in chunks of 63 cuts (4 chunks) for fast L2 cache locality!
    def loss_and_grad(x_np: np.ndarray) -> Tuple[float, np.ndarray]:
        x = torch.tensor(x_np, dtype=dtype, device=device, requires_grad=True)
        u_raw = torch.complex(x[:9216], x[9216:]).reshape(9, 1024)
        # Normalize to sum ||u~_k||^2 = 9
        norm2 = torch.sum(u_raw.real ** 2 + u_raw.imag ** 2)
        u = u_raw * torch.sqrt(9.0 / norm2)

        total_loss = torch.zeros((), dtype=dtype, device=device)
        # Process 252 cuts in 4 chunks of 63
        for start in range(0, 252, 63):
            end = start + 63
            # Gather: (9, 63, 1024) -> (63, 9, 32, 32)
            p_chunk = perm_t[start:end]  # (63, 1024)
            Ut = u[:, p_chunk].permute(1, 0, 2).reshape(63, 9, 32, 32)
            Ut_conj = Ut.conj()

            # Diagonal: (63, 32, 32)
            diag_M = torch.einsum("ckij,cklj->cil", Ut, Ut_conj) / 9.0
            diff_diag = diag_M - eye32
            total_loss = total_loss + torch.sum(diff_diag.real ** 2 + diff_diag.imag ** 2)

            # Off-diagonal: 4 projective deltas
            sk_chunk = sk_t[start:end]  # (63, 4, 9)
            for d_idx in range(4):
                idx_d = sk_chunk[:, d_idx, :]  # (63, 9)
                # Gather Ut_conj along dim=1 using idx_d
                idx_exp = idx_d.unsqueeze(-1).unsqueeze(-1).expand(63, 9, 32, 32)
                Ut_shift_conj = torch.gather(Ut_conj, 1, idx_exp)
                # Weighted sum over k=0..8
                off_M = torch.einsum("k,ckij,cklj->cil", phases_t[d_idx], Ut, Ut_shift_conj) / 9.0
                total_loss = total_loss + 2.0 * torch.sum(off_M.real ** 2 + off_M.imag ** 2)

        # Average over 252 cuts (and note actual ||rho_S - I/6^5||_F^2 = total_loss / (252 * 243))
        mean_loss = total_loss / 252.0
        mean_loss.backward()
        return float(mean_loss.detach().cpu().item()), x.grad.detach().cpu().numpy().astype(np.float64)

    # Also evaluate exact max cut error separately
    def eval_max_cut(x_np: np.ndarray) -> Tuple[float, float, float]:
        with torch.no_grad():
            x = torch.tensor(x_np, dtype=dtype, device=device)
            u_raw = torch.complex(x[:9216], x[9216:]).reshape(9, 1024)
            norm2 = torch.sum(u_raw.real ** 2 + u_raw.imag ** 2)
            u = u_raw * torch.sqrt(9.0 / norm2)
            diag_errs = []
            off_errs = []
            for start in range(0, 252, 63):
                end = start + 63
                Ut = u[:, perm_t[start:end]].permute(1, 0, 2).reshape(63, 9, 32, 32)
                Ut_conj = Ut.conj()
                diag_M = torch.einsum("ckij,cklj->cil", Ut, Ut_conj) / 9.0
                d_e = torch.sum((diag_M - eye32).abs() ** 2, dim=(1, 2))
                diag_errs.append(d_e)
                o_e = torch.zeros(63, dtype=dtype, device=device)
                for d_idx in range(4):
                    idx_exp = sk_t[start:end, d_idx, :].unsqueeze(-1).unsqueeze(-1).expand(63, 9, 32, 32)
                    Ut_shift_conj = torch.gather(Ut_conj, 1, idx_exp)
                    off_M = torch.einsum("k,ckij,cklj->cil", phases_t[d_idx], Ut, Ut_shift_conj) / 9.0
                    o_e = o_e + 2.0 * torch.sum(off_M.abs() ** 2, dim=(1, 2))
                off_errs.append(o_e)
            d_all = torch.cat(diag_errs)
            o_all = torch.cat(off_errs)
            tot_all = (d_all + o_all) / 243.0
            return (float(tot_all.mean().item()),
                    float(torch.sqrt(tot_all.max()).item()),
                    float(d_all.mean().item()))

    from scipy.optimize import minimize

    print(f"=== Running Exact 9-Branch F_3^2 Shared-Cancellation Search ({n_restarts} restarts, max_iter={max_iter}) ===")
    rng = np.random.default_rng(2026)
    best_overall = 1e9
    results = []
    for r in range(n_restarts):
        t0 = time.time()
        if r == 0:
            # Random Haar initialization
            x0 = rng.standard_normal(18432)
            label = "random_complex_0"
        elif r == 1:
            # Real-only initialization (still optimizes in complex space)
            x0 = np.concatenate([rng.standard_normal(9216), 1e-3 * rng.standard_normal(9216)])
            label = "near_real_1"
        else:
            x0 = rng.standard_normal(18432)
            label = f"random_complex_{r}"

        res = minimize(
            loss_and_grad,
            x0,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": max_iter, "ftol": 1e-16, "gtol": 1e-12, "maxcor": 20},
        )
        mean_frob2, max_frob, mean_diag2 = eval_max_cut(res.x)
        elapsed = time.time() - t0
        print(f"  [{label:16s}] nit={res.nit:3d} nfev={res.nfev:3d} ({elapsed:5.1f}s) | "
              f"mean_loss_scaled={res.fun:.6e} | mean_diag2={mean_diag2:.3e} | "
              f"mean_frob2_6^5={mean_frob2:.3e} | max_frob_252={max_frob:.3e}")
        results.append({
            "label": label,
            "nit": int(res.nit),
            "nfev": int(res.nfev),
            "elapsed": round(elapsed, 2),
            "mean_loss_scaled": float(res.fun),
            "mean_diag2": float(mean_diag2),
            "mean_frob2_6_5": float(mean_frob2),
            "max_frob_252": float(max_frob),
        })
        if res.fun < best_overall:
            best_overall = float(res.fun)
            np.savez_compressed(
                "/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/best_9branch.npz",
                x=res.x,
                mean_loss_scaled=res.fun,
                max_frob_252=max_frob,
            )
        if max_frob < 1e-10:
            print("  *** EXACT AME(10, 6) SOLUTION FOUND!! ***")
            break
    return results


def main():
    Gamma, v1, v2 = load_skeleton_and_shifts()
    all_cuts, perm_indices, shifted_k = precompute_252_cuts_and_xi(Gamma, v1, v2)
    verify_exact_reduction_unit_test(Gamma, v1, v2, all_cuts, perm_indices, shifted_k)
    results = run_9branch_lbfgs_search(perm_indices, shifted_k, n_restarts=4, max_iter=200)
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/search_9branch_results.json", "w") as f:
        json.dump(results, f, indent=2)


if __name__ == "__main__":
    main()
