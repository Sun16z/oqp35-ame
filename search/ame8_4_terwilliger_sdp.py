#!/usr/bin/env python3
"""
Route 1: Nonbinary d=4 (q=16) Terwilliger SPO SDP Test for Open AME(8, 4)
=========================================================================
Uses the 2-qubit Hermitian Pauli basis E_1^{(4)} = {I, X, Y, Z}^{otimes 2}
on each ququart C^4 = C^2 x C^2, so every E in E_n^{(4)} is Hermitian involutory
(E^dagger = E, E^2 = I) and Gamma_{E,F}(rho) = Re(Tr(E rho) Tr(F rho) Tr(EF rho)) >= 0
for ANY n-ququart state rho.

Symmetrizing over Aut_0(16, n) yields a PSD element of the 16-ary Terwilliger
algebra A_{16, n}, block-diagonalized by Gijswijt-Schrijver-Tanaka (2006)
alpha_gst(i, j, t, p, a, k, n, q=16).

Important exactness note:
  Unlike q=4 (qubits) where all distinct non-I Paulis anti-commute, for q=16
  distinct non-I operators can either commute (6/14) or anti-commute (8/14), so
  Aut_0(16, n) does NOT preserve anti-commutation parity. Therefore we do NOT
  impose x_{i,j}^{t,p} = 0 for odd (t-p); we ONLY impose 100% rigorous Aut_0(16, n)
  invariants:
    - Exact self-dual weight enumerator a_i = b_i (uniquely determined for AME(8,4)!)
    - k-uniformity zeroes: x_{i,j}^{t,p} = 0 if i, j, or i+j-t-p in {1..k}
    - Exact S_3 triple symmetry: x_{i,j}^{t,p} = x_{j,i}^{t,p} = x_{i, w}^{i-p, i-t}
      (Wait: does S_3 hold for anti-commuting pairs? If E,F anti-commute, Gamma_{E,F}=0
       AND EF = i G is anti-Hermitian, so (E, G) ALSO anti-commutes and Gamma_{E,G}=0!
       Thus Gamma_{E,F} = Gamma_{E,G} = Gamma_{F,G} holds for ALL pairs, commuting or not!)
    - Exact pure-state row-sum equalities: sum_{j,t,p} gamma_{i,j}^{t,p} x_{i,j}^{t,p} = 4^n a_i
    - Terwilliger PSD blocks B_{a,k}(x) >= 0 for all 0 <= a <= k <= (n+a)//2.
"""

from __future__ import annotations

import itertools
import math
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

from terwilliger_verify import alpha_gst, comb


def krawtchouk_q(n: int, j: int, i: int, q: int) -> int:
    s = 0
    for r in range(j + 1):
        if r <= i and j - r <= n - i:
            s += ((-1) ** r) * ((q - 1) ** (j - r)) * math.comb(i, r) * math.comb(n - i, j - r)
    return s


def gamma_count_q(n: int, i: int, j: int, t: int, p: int, q: int) -> int:
    if not (0 <= p <= t <= min(i, j) and i + j <= t + n):
        return 0
    return (
        comb(n, i)
        * ((q - 1) ** i)
        * comb(i, t)
        * comb(t, p)
        * ((q - 2) ** (t - p))
        * comb(n - i, j - t)
        * ((q - 1) ** (j - t))
    )


def canonical_orbit(i: int, j: int, t: int, p: int) -> Tuple[int, int, int, int]:
    w = i + j - t - p
    return min(
        (i, j, t, p),
        (j, i, t, p),
        (i, w, i - p, i - t),
        (w, i, i - p, i - t),
        (j, w, j - p, j - t),
        (w, j, j - p, j - t),
    )


def verify_q16_blocks():
    """Verify alpha_gst(..., q=16) against exact 16x16 (n=1) and 256x256 (n=2) matrices."""
    for n in [1, 2]:
        q = 16
        rng = np.random.default_rng(100 + n)
        words = list(itertools.product(range(q), repeat=n))
        dim = len(words)
        x = {}
        for i in range(n + 1):
            for j in range(i, n + 1):
                for t in range(0, min(i, j) + 1):
                    if i + j > t + n:
                        continue
                    for p in range(0, t + 1):
                        v = float(rng.normal())
                        x[(i, j, t, p)] = v
                        x[(j, i, t, p)] = v
        G = np.zeros((dim, dim), dtype=np.float64)
        for r, w1 in enumerate(words):
            i = sum(1 for c in w1 if c != 0)
            for c_idx, w2 in enumerate(words):
                j = sum(1 for c in w2 if c != 0)
                t = sum(1 for a1, b1 in zip(w1, w2) if a1 != 0 and b1 != 0)
                p = sum(1 for a1, b1 in zip(w1, w2) if a1 != 0 and a1 == b1)
                G[r, c_idx] = x[(i, j, t, p)]
        e_full = np.linalg.eigvalsh(G)
        u_full = []
        for ev in e_full:
            if not u_full or abs(ev - u_full[-1]) > 1e-7:
                u_full.append(ev)
        e_blk = []
        for a in range(n + 1):
            for k in range(a, (n + a) // 2 + 1):
                lo, hi = k, n + a - k
                sz = hi - lo + 1
                B = np.zeros((sz, sz), dtype=np.float64)
                for ri, i in enumerate(range(lo, hi + 1)):
                    for cj, j in enumerate(range(lo, hi + 1)):
                        s = 0.0
                        for t in range(0, min(i, j) + 1):
                            if i + j > t + n:
                                continue
                            for p in range(0, t + 1):
                                s += alpha_gst(i, j, t, p, a, k, n, q=q) * x[(i, j, t, p)]
                        B[ri, cj] = s
                e_blk.extend(np.linalg.eigvalsh(B).tolist())
        e_blk.sort()
        u_blk = []
        for ev in e_blk:
            if not u_blk or abs(ev - u_blk[-1]) > 1e-7:
                u_blk.append(ev)
        diff = max(abs(a - b) for a, b in zip(u_full, u_blk)) if len(u_full) == len(u_blk) else float("inf")
        print(f"[Verify q=16, n={n}, dim={dim}] uniq_full={len(u_full)}, uniq_blk={len(u_blk)}, max_diff={diff:.3e}")
        assert len(u_full) == len(u_blk) and diff < 1e-11


def solve_ame_selfdual_terwilliger(n: int, d: int, max_iters: int = 80, tol: float = 1e-6):
    """
    Test feasibility of pure AME(n, d) (k = n // 2) in the q = d^2 Terwilliger algebra A_{q, n}.
    Note: Does NOT drop odd (t-p) for d > 2 (only drops for d == 2 where anti-commutation is exact).
    """
    t0 = time.time()
    q = d * d
    k_unif = n // 2

    # First check exact self-dual weight enumerator via MacWilliams a_j = b_j
    # For pure AME(n, d): a_0 = 1, a_1..a_k = 0, b_j = (1/d^n) sum_i K_j(i; q) a_i = a_j
    n_a = n - k_unif
    M_mw = np.zeros((n + 1, n_a), dtype=np.float64)
    rhs_mw = np.zeros(n + 1, dtype=np.float64)
    for j in range(n + 1):
        for idx_i, i in enumerate(range(k_unif + 1, n + 1)):
            M_mw[j, idx_i] = krawtchouk_q(n, j, i, q) / float(d ** n) - (1.0 if i == j else 0.0)
        rhs_mw[j] = (1.0 if j == 0 else 0.0) - krawtchouk_q(n, j, 0, q) / float(d ** n)
    a_tail, residuals, rank_mw, _ = np.linalg.lstsq(M_mw, rhs_mw, rcond=None)
    a_vec = np.zeros(n + 1, dtype=np.float64)
    a_vec[0] = 1.0
    a_vec[k_unif + 1 :] = a_tail
    mw_err = float(np.max(np.abs(M_mw @ a_tail - rhs_mw)))
    # Also check Rains shadow S_j = (1/d^n) sum_i (-1)^i K_j(i; q) a_i (for d=4, Wait: Rains shadow for d-dim is
    # S_j = (1/d^n) sum_i K_j(i; q) (-1)^? Actually for even d=4, the 2-qubit shadow is standard!)
    print(f"\n=== AME({n}, {d}) [q={q}, k={k_unif}] Self-Dual Enumerator ===")
    print(f"  MW rank={rank_mw}/{n_a}, residual={mw_err:.2e}, a_i = {[round(v, 3) for v in a_vec]}")
    if np.any(a_vec < -1e-7):
        print("  -> ALREADY RULED OUT BY NEGATIVE WEIGHT ENUMERATOR!")
        return False, 0.0, 0

    # Build Terwilliger variables
    orbit_to_idx: Dict[Tuple[int, int, int, int], int] = {}
    tuple_to_idx: Dict[Tuple[int, int, int, int], int] = {}
    free_orbits: List[Tuple[int, int, int, int]] = []

    for i in range(n + 1):
        if 1 <= i <= k_unif:
            continue
        for j in range(n + 1):
            if 1 <= j <= k_unif:
                continue
            for t in range(0, min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(0, t + 1):
                    if d == 2 and (t - p) % 2 == 1:
                        continue
                    w = i + j - t - p
                    if 1 <= w <= k_unif:
                        continue
                    if i == 0 and j == 0:
                        tuple_to_idx[(0, 0, 0, 0)] = -1
                        continue
                    rep = canonical_orbit(i, j, t, p)
                    if rep not in orbit_to_idx:
                        orbit_to_idx[rep] = len(free_orbits)
                        free_orbits.append(rep)
                    tuple_to_idx[(i, j, t, p)] = orbit_to_idx[rep]

    n_vars = len(free_orbits)
    diag_var = {i: tuple_to_idx[(i, 0, 0, 0)] for i in range(k_unif + 1, n + 1)}
    diag_set = set(diag_var.values())
    bounds = [(0.0, 1.0) if v in diag_set else (-1.0, 1.0) for v in range(n_vars)]

    # Exact linear equalities:
    # 1) MacWilliams self-duality: b_j = a_j (for even n=8, k=4 this pins a_5..a_8 uniquely!)
    A_eq_list, b_eq_list = [], []
    for j in range(n + 1):
        row = np.zeros(n_vars, dtype=np.float64)
        for i in range(k_unif + 1, n + 1):
            c_ij = krawtchouk_q(n, j, i, q) / float(d ** n) - (1.0 if i == j else 0.0)
            row[diag_var[i]] = c_ij * comb(n, i) * ((q - 1) ** i)
        rhs = (1.0 if j == 0 else 0.0) - krawtchouk_q(n, j, 0, q) / float(d ** n)
        nm = max(1.0, float(np.max(np.abs(row))))
        if np.any(np.abs(row) > 1e-15):
            A_eq_list.append(row / nm)
            b_eq_list.append(rhs / nm)

    # 2) Pure state row-sum equalities: sum_{j,t,p} gamma_{i,j}^{t,p} x_{i,j}^{t,p} = d^n * a_i
    for i in range(n + 1):
        if 1 <= i <= k_unif:
            continue
        row = np.zeros(n_vars, dtype=np.float64)
        c_i = 0.0
        for j in range(n + 1):
            if 1 <= j <= k_unif:
                continue
            for t in range(0, min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(0, t + 1):
                    if (i, j, t, p) not in tuple_to_idx:
                        continue
                    g = float(gamma_count_q(n, i, j, t, p, q))
                    idx = tuple_to_idx[(i, j, t, p)]
                    if idx == -1:
                        c_i += g
                    else:
                        row[idx] += g
        rhs = -c_i
        if i == 0:
            rhs += float(d ** n)
        else:
            row[diag_var[i]] -= float(d ** n) * comb(n, i) * ((q - 1) ** i)
        nm = max(1.0, float(np.max(np.abs(row))))
        A_eq_list.append(row / nm)
        b_eq_list.append(rhs / nm)

    # Build Terwilliger blocks
    blocks = []
    for a in range(n + 1):
        for k_blk in range(a, (n + a) // 2 + 1):
            lo, hi = k_blk, n + a - k_blk
            active = [i for i in range(lo, hi + 1) if not (1 <= i <= k_unif)]
            sz = len(active)
            if sz == 0:
                continue
            C0 = np.zeros((sz, sz), dtype=np.float64)
            Cv_map: Dict[int, np.ndarray] = {}
            for ri, i in enumerate(active):
                for cj, j in enumerate(active):
                    for t in range(0, min(i, j) + 1):
                        if i + j > t + n:
                            continue
                        for p in range(0, t + 1):
                            if (i, j, t, p) not in tuple_to_idx:
                                continue
                            coeff = alpha_gst(i, j, t, p, a, k_blk, n, q=q)
                            if abs(coeff) < 1e-15:
                                continue
                            idx = tuple_to_idx[(i, j, t, p)]
                            if idx == -1:
                                C0[ri, cj] += coeff
                            else:
                                if idx not in Cv_map:
                                    Cv_map[idx] = np.zeros((sz, sz), dtype=np.float64)
                                Cv_map[idx][ri, cj] += coeff
            if not Cv_map and np.all(np.abs(C0) < 1e-15):
                continue
            v_idx = np.array(sorted(Cv_map.keys()), dtype=np.int64)
            C_stack = np.array([Cv_map[v] for v in v_idx], dtype=np.float64)
            blocks.append(((a, k_blk), sz, C0, v_idx, C_stack))

    A_ub_list, b_ub_list = [], []
    for (_, sz, C0, v_idx, C_stack) in blocks:
        for r in range(sz):
            row = np.zeros(n_vars, dtype=np.float64)
            row[v_idx] = -C_stack[:, r, r]
            if np.any(np.abs(row) > 1e-14):
                nm = max(1.0, float(np.max(np.abs(row))))
                A_ub_list.append(row / nm)
                b_ub_list.append(float(C0[r, r]) / nm)

    A_eq = np.array(A_eq_list, dtype=np.float64)
    b_eq = np.array(b_eq_list, dtype=np.float64)
    zero = np.zeros(n_vars, dtype=np.float64)
    print(f"  SDP size: vars={n_vars}, eqs={len(A_eq)}, blocks={len(blocks)}, max_block={max(b[1] for b in blocks)}x{max(b[1] for b in blocks)}")

    worst_eig = -1e9
    for it in range(max_iters):
        res = linprog(zero, A_ub=np.array(A_ub_list), b_ub=np.array(b_ub_list), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            print(f"  >>> INFEASIBLE at iter {it} ({time.time()-t0:.2f}s)! ({res.message})")
            return False, worst_eig, it
        x = res.x
        worst_eig = 0.0
        nc = 0
        for (_, sz, C0, v_idx, C_stack) in blocks:
            B = C0 + np.tensordot(x[v_idx], C_stack, axes=(0, 0))
            B = 0.5 * (B + B.T)
            ev, vc = np.linalg.eigh(B)
            for idx_e in range(sz):
                if ev[idx_e] < worst_eig:
                    worst_eig = float(ev[idx_e])
                if ev[idx_e] < -tol:
                    v = vc[:, idx_e]
                    coeffs = np.einsum("i,kij,j->k", v, C_stack, v)
                    rhs = float(v @ C0 @ v)
                    row = np.zeros(n_vars, dtype=np.float64)
                    row[v_idx] = -coeffs
                    nm = max(1.0, float(np.max(np.abs(row))))
                    A_ub_list.append(row / nm)
                    b_ub_list.append(rhs / nm)
                    nc += 1
        if it in (0, 2, 5, 10, 20, 40) or nc == 0:
            print(f"  [iter {it:2d}] min_eig = {worst_eig:+.3e}, cuts = {nc}, rows = {len(A_ub_list)} ({time.time()-t0:.2f}s)")
        if nc == 0:
            print(f"  >>> FEASIBLE at iter {it} (min_eig={worst_eig:+.2e}, {time.time()-t0:.2f}s)")
            return True, worst_eig, it
    return True, worst_eig, max_iters


if __name__ == "__main__":
    verify_q16_blocks()
    # Calibration: AME(4, 2) [does NOT exist], AME(4, 4) [EXISTS], AME(6, 4) [EXISTS]
    solve_ame_selfdual_terwilliger(4, 2, max_iters=40)
    solve_ame_selfdual_terwilliger(4, 4, max_iters=40)
    # MAIN TARGET: OPEN AME(8, 4)!!
    solve_ame_selfdual_terwilliger(8, 4, max_iters=80)
