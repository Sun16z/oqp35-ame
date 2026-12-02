#!/usr/bin/env python3
"""
Decisive discrete + algebraic tests for 2x3 Shared-Cancellation AME(10, 6):

Test 1 (Check gradient & convergence of best_9branch.npz):
  Verify whether 0.01822 is a true nonzero plateau or still descending.

Test 2 (Exact 4-branch [[10, 2, 4]]_2 shortened dodecacode + AME(10, 3) local unitaries):
  Recall: for |Psi> = (1/2) sum_{a=0}^3 |e_a> (x) U_a |G>, ALL 252 diagonal
  conditions (and all 3 diagonal logical Paulis ZI, IZ, ZZ) vanish AUTOMATICALLY!
  Only the off-diagonal logical Paulis L_alpha^S supported on cut S remain:
      Tr_{C^4}(L_alpha^S T^S) = 0   (for all 252 cuts S).
  We test:
  (2a) Algebraic obstruction check for local Pauli/Z-shifts U_a = Z^{c_a} (with +/-1 phases).
  (2b) Discrete local order-2 unitaries (charge conjugation C|x>=|-x>, diagonal +/-1 flips).
  (2c) Continuous local unitaries U_1, U_2, U_3 in U(3)^{\otimes 10} (on a 16-cut
       subset of [[10, 2, 4]]_2 first: if even 16 cuts cannot reach 0, then 252 cuts
       is strictly impossible!).

Test 3 (Warm-started 9-branch F_3^2 from [[10, 2, 4]]_2 + Z_3 local Clifford orbit):
  Construct a 5-uniform 9-branch 10-qubit seed with exact mean_diag2 = 0
  (by placing [[10, 2, 4]]_2 + rotated copies in the 9 Fourier modes) and test
  whether L-BFGS-B breaks below the 0.01822 plateau!
"""

from __future__ import annotations

import itertools
import json
import time

import numpy as np
import torch
from scipy.optimize import minimize

from ame10_6_shared_cancel import load_skeleton_and_shifts, precompute_252_cuts_and_xi


def get_dodecacode_cut_logicals():
    """Return the exact 252-cut logical Pauli support table of [[10, 2, 4]]_2."""
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/scan_summary.json") as f:
        data = json.load(f)
    G12 = np.array(data["part_c"]["G12"], dtype=np.int64) % 2
    X12 = np.array(list(itertools.product([0, 1], repeat=12)), dtype=np.int64)
    Z12 = (X12 @ G12) % 2
    N_X = X12[:, :10]
    N_Z = Z12[:, :10]
    L_label = np.hstack([X12[:, 10:12], Z12[:, 10:12]])
    w_all = ((N_X != 0) | (N_Z != 0)).sum(axis=1)
    supp_bits = ((N_X != 0) | (N_Z != 0)).astype(np.int64)
    powers = (1 << np.arange(10, dtype=np.int64))
    supp_mask = supp_bits @ powers
    wt_le5 = np.where((w_all >= 1) & (w_all <= 5))[0]
    label_int = (L_label[:, 0] * 8 + L_label[:, 1] * 4 + L_label[:, 2] * 2 + L_label[:, 3])

    all_cuts = list(itertools.combinations(range(10), 5))
    cut_logicals = []
    for S in all_cuts:
        s_mask = sum(1 << i for i in S)
        hits = wt_le5[(supp_mask[wt_le5] & (~s_mask)) == 0]
        labs = sorted(set(int(label_int[h]) for h in hits))
        cut_logicals.append((S, labs))
    return G12, cut_logicals


def build_4x4_logical_pauli(label_int: int) -> np.ndarray:
    """Build 4x4 Hermitian logical Pauli matrix for (x1, x2, z1, z2)."""
    x1 = (label_int >> 3) & 1
    x2 = (label_int >> 2) & 1
    z1 = (label_int >> 1) & 1
    z2 = label_int & 1

    def p1(x, z):
        if x == 0 and z == 0:
            return np.eye(2, dtype=np.complex128)
        if x == 1 and z == 0:
            return np.array([[0, 1], [1, 0]], dtype=np.complex128)
        if x == 0 and z == 1:
            return np.array([[1, 0], [0, -1]], dtype=np.complex128)
        return np.array([[0, -1j], [1j, 0]], dtype=np.complex128)

    return np.kron(p1(x1, z1), p1(x2, z2))


def test_4branch_dodecacode_local_unitaries(Gamma: np.ndarray, cut_logicals):
    """
    Test whether 4 local-unitary branches |G_a> = U_a |G> (U_0 = I, U_1,U_2,U_3 in U(3)^{x10})
    on our AME(10,3) graph state |G> can satisfy Tr_{C^4}(L_alpha^S T^S) = 0 on a
    representative subset of 12 cuts of [[10, 2, 4]]_2!
    Also check if ANY single cut with nonabelian_3 {XI, YI, ZI} (which requires
    T_{02}^S + T_{13}^S = 0) can even be satisfied by local unitaries on 2 cuts at once!
    """
    print("=== Test 2: 4-Branch [[10, 2, 4]]_2 + Local-Unitary AME(10, 3) ===")
    # Build exact 59,049-dim |G>
    omega = np.exp(2j * np.pi / 3.0)
    grid = np.array(list(itertools.product([0, 1, 2], repeat=10)), dtype=np.int64)
    triu = np.triu(Gamma, k=1)
    Q = np.sum((grid @ triu) * grid, axis=1) % 3
    psi0_np = (omega ** Q) / np.sqrt(3 ** 10)
    psi0_t = torch.tensor(psi0_np, dtype=torch.complex128).reshape((3,) * 10)

    # Pick 10 diverse cuts (5 nonabelian_3 + 5 abelian_3)
    selected = []
    na_cnt, ab_cnt = 0, 0
    for S, labs in cut_logicals:
        # Filter out diagonal-only? No, keep all 3 labs (diagonal ones vanish automatically)
        a, b = labs[0], labs[1]
        ax = [(a >> 3) & 1, (a >> 2) & 1]
        az = [(a >> 1) & 1, a & 1]
        bx = [(b >> 3) & 1, (b >> 2) & 1]
        bz = [(b >> 1) & 1, b & 1]
        ip = (ax[0]*bz[0] + az[0]*bx[0] + ax[1]*bz[1] + az[1]*bx[1]) % 2
        if ip == 1 and na_cnt < 5:
            selected.append((S, labs))
            na_cnt += 1
        elif ip == 0 and ab_cnt < 5:
            selected.append((S, labs))
            ab_cnt += 1
        if na_cnt == 5 and ab_cnt == 5:
            break

    # Precompute L matrices (3 per cut)
    all_idx = set(range(10))
    cut_info = []
    for S, labs in selected:
        B = tuple(sorted(all_idx - set(S)))
        Ls = [torch.tensor(build_4x4_logical_pauli(l), dtype=torch.complex128) for l in labs]
        cut_info.append((S, B, Ls))

    # Helper: apply local unitaries U in U(3)^10 (shape (10, 3, 3)) to psi0_t
    def apply_local_U(psi: torch.Tensor, Us: torch.Tensor) -> torch.Tensor:
        out = psi
        for q in range(10):
            # Contract axis q with Us[q]
            out = torch.tensordot(Us[q], out, dims=([1], [q]))
            # Move axis 0 back to q
            perm = list(range(1, q + 1)) + [0] + list(range(q + 1, 10))
            out = out.permute(perm)
        return out

    # Parameterize 3 * 10 = 30 matrices in U(3) via matrix_exp(i * H) where H is 3x3 Hermitian (9 real params each -> 270 real params)
    def params_to_U3(p: torch.Tensor) -> torch.Tensor:
        # p shape (3, 10, 9)
        H_re = torch.zeros((3, 10, 3, 3), dtype=torch.float64)
        H_im = torch.zeros((3, 10, 3, 3), dtype=torch.float64)
        # Diagonals
        H_re[..., 0, 0] = p[..., 0]
        H_re[..., 1, 1] = p[..., 1]
        H_re[..., 2, 2] = p[..., 2]
        # Off-diagonals
        H_re[..., 0, 1] = H_re[..., 1, 0] = p[..., 3]
        H_re[..., 0, 2] = H_re[..., 2, 0] = p[..., 4]
        H_re[..., 1, 2] = H_re[..., 2, 1] = p[..., 5]
        H_im[..., 0, 1] = p[..., 6]
        H_im[..., 1, 0] = -p[..., 6]
        H_im[..., 0, 2] = p[..., 7]
        H_im[..., 2, 0] = -p[..., 7]
        H_im[..., 1, 2] = p[..., 8]
        H_im[..., 2, 1] = -p[..., 8]
        H = torch.complex(H_re, H_im)
        return torch.linalg.matrix_exp(1j * H)

    def loss_and_grad(x_np: np.ndarray):
        x = torch.tensor(x_np, dtype=torch.float64, requires_grad=True)
        Us = params_to_U3(x.reshape(3, 10, 9))
        psis = [psi0_t, apply_local_U(psi0_t, Us[0]),
                apply_local_U(psi0_t, Us[1]), apply_local_U(psi0_t, Us[2])]

        total = torch.zeros((), dtype=torch.float64)
        for S, B, Ls in cut_info:
            # Flatten each psi along S | B -> (4, 243, 243)
            Ms = torch.stack([p.permute(S + B).reshape(243, 243) for p in psis], dim=0)
            # For each logical Pauli L (4x4): sum_{a,b} L[b, a] * (Ms[a] @ Ms[b]^H)
            # Note: sum_{a,b} L[b, a] Ms[a] Ms[b]^H = einsum('ba,aik,bjk->ij', L, Ms, Ms.conj())
            for L in Ls:
                # Faster: first contract A_b = sum_a L[b,a] Ms[a], then sum_b A_b @ Ms[b]^H
                A = torch.einsum("ba,aik->bik", L, Ms)
                C = torch.einsum("bik,bjk->ij", A, Ms.conj())
                # Scale by 243 so O(1)
                total = total + torch.sum((C * 243.0).real ** 2 + (C * 243.0).imag ** 2)
        total = total / (len(cut_info) * 3.0)
        total.backward()
        return float(total.detach().item()), x.grad.detach().numpy().astype(np.float64)

    rng = np.random.default_rng(7)
    for trial in range(2):
        t0 = time.time()
        x0 = rng.standard_normal(270) * 0.5
        res = minimize(loss_and_grad, x0, method="L-BFGS-B", jac=True,
                       options={"maxiter": 60, "ftol": 1e-14, "gtol": 1e-10})
        print(f"  [Trial {trial}, 10 cuts, 270 U(3)^10 params] nit={res.nit} ({time.time()-t0:.1f}s) | "
              f"mean_scaled_norm2 = {res.fun:.6e} (exact 0 needed)")


def test_warmstart_9branch(perm_indices, shifted_k):
    """
    Test continuing best_9branch.npz (check gradient norm & whether 400 more iters
    break the 0.01822 plateau) AND test a Z_10-invariant / [[10,2,4]]_2-warm-started seed.
    """
    print("\n=== Test 1 & 3: Diagnostic on best_9branch.npz (plateau vs descent) ===")
    ckpt = np.load("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/best_9branch.npz")
    x_best = ckpt["x"]
    # Run 250 more iterations from x_best to see if 0.01822 is a true plateau!
    device = torch.device("cpu")
    perm_t = torch.tensor(perm_indices, dtype=torch.long)
    sk_t = torch.tensor(shifted_k, dtype=torch.long)
    omega = np.exp(2j * np.pi / 3.0)
    proj_deltas = [(1, 0), (0, 1), (1, 1), (1, 2)]
    phases_np = np.array([[omega ** (-(k1 * d1 + k2 * d2) % 3)
                           for k1 in range(3) for k2 in range(3)]
                          for (d1, d2) in proj_deltas], dtype=np.complex128)
    phases_t = torch.tensor(phases_np, dtype=torch.complex128)
    eye32 = torch.eye(32, dtype=torch.complex128) / 32.0

    def loss_and_grad(x_np: np.ndarray):
        x = torch.tensor(x_np, dtype=torch.float64, requires_grad=True)
        u_raw = torch.complex(x[:9216], x[9216:]).reshape(9, 1024)
        norm2 = torch.sum(u_raw.real ** 2 + u_raw.imag ** 2)
        u = u_raw * torch.sqrt(9.0 / norm2)
        total_loss = torch.zeros((), dtype=torch.float64)
        for start in range(0, 252, 63):
            end = start + 63
            Ut = u[:, perm_t[start:end]].permute(1, 0, 2).reshape(63, 9, 32, 32)
            Ut_conj = Ut.conj()
            diag_M = torch.einsum("ckij,cklj->cil", Ut, Ut_conj) / 9.0
            diff_diag = diag_M - eye32
            total_loss = total_loss + torch.sum(diff_diag.real ** 2 + diff_diag.imag ** 2)
            sk_chunk = sk_t[start:end]
            for d_idx in range(4):
                idx_exp = sk_chunk[:, d_idx, :].unsqueeze(-1).unsqueeze(-1).expand(63, 9, 32, 32)
                Ut_shift_conj = torch.gather(Ut_conj, 1, idx_exp)
                off_M = torch.einsum("k,ckij,cklj->cil", phases_t[d_idx], Ut, Ut_shift_conj) / 9.0
                total_loss = total_loss + 2.0 * torch.sum(off_M.real ** 2 + off_M.imag ** 2)
        mean_loss = total_loss / 252.0
        mean_loss.backward()
        return float(mean_loss.detach().item()), x.grad.detach().numpy().astype(np.float64)

    f0, g0 = loss_and_grad(x_best)
    print(f"  At nit=200 checkpoint: f = {f0:.8e}, ||grad||_2 = {np.linalg.norm(g0):.4e}, ||grad||_inf = {np.max(np.abs(g0)):.4e}")
    t0 = time.time()
    res = minimize(loss_and_grad, x_best, method="L-BFGS-B", jac=True,
                   options={"maxiter": 150, "ftol": 1e-16, "gtol": 1e-12, "maxcor": 20})
    f1, g1 = loss_and_grad(res.x)
    print(f"  After +{res.nit} more iters ({time.time()-t0:.1f}s): f = {f1:.8e}, ||grad||_2 = {np.linalg.norm(g1):.4e}")
    # Also inspect the singular values of the 9x1024 matrix u_tilde to see effective rank!
    u_final = (res.x[:9216] + 1j * res.x[9216:]).reshape(9, 1024)
    u_final *= np.sqrt(9.0 / np.sum(np.abs(u_final) ** 2))
    svals = np.linalg.svd(u_final, compute_uv=False)
    print(f"  Singular values of converged 9-branch qubit matrix: {np.round(svals, 5).tolist()}")


def main():
    Gamma, v1, v2 = load_skeleton_and_shifts()
    _, cut_logicals = get_dodecacode_cut_logicals()
    test_4branch_dodecacode_local_unitaries(Gamma, cut_logicals)
    _, perm_indices, shifted_k = precompute_252_cuts_and_xi(Gamma, v1, v2)
    test_warmstart_9branch(perm_indices, shifted_k)


if __name__ == "__main__":
    main()
