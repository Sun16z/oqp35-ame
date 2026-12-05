#!/usr/bin/env python3
"""
Route 2: Rains 3-Copy (S_3^N) Polynomial-Invariant & Shadow LP for mu_N (N=5, 7, 9, 11, 13)
===========================================================================================
Implements Rains' (1997/2000, arXiv:quant-ph/9704042) degree-3 (3-copy) unitary
invariant LP over S_3^N, symmetrized by S_N (qubit permutations) and global S_3 x Z_2,
combining:
  - Exact 2-copy Shor-Laflamme + Rains shadow LP (a_j >= 0, b_j >= 0, S_j >= 0)
  - Exact dimension-2 Cayley-Hamilton syzygy (P_anti = 0 on EVERY qubit!)
  - Exact 3-copy Schur-Weyl + Rains spin-flip shadow positivity ({Q_SYM, Q_MIX, R_SYM, R_MIX})
  - Exact hybrid 2-copy PSD x 3-copy Schur-Weyl PSD ({P_P23, P_M23, Q_SYM, Q_MIX})
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

PHI1_MAT = np.array(
    [
        [1, 0, 0, 0, 0, 0],
        [1, -1, 0, 0, 0, 0],
        [1, 0, -1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 1, -1, 0],
        [0, 0, 0, 1, 0, -1],
    ],
    dtype=np.float64,
)

Q_SYM = np.array([1, 1, 1, 1, 1, 1], dtype=np.float64) / 6.0
Q_MIX = np.array([2, 0, 0, 0, -1, -1], dtype=np.float64) / 3.0
P_P12 = np.array([1, 1, 0, 0, 0, 0], dtype=np.float64) / 2.0
P_M12 = np.array([1, -1, 0, 0, 0, 0], dtype=np.float64) / 2.0
R_SYM = Q_SYM @ PHI1_MAT
R_MIX = Q_MIX @ PHI1_MAT
P_ANTI = np.array([1, -1, -1, -1, 1, 1], dtype=np.float64) / 6.0


def verify_identities_on_random_states():
    rng = np.random.default_rng(2026)
    perms = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
    P_1q = []
    for p in perms:
        M = np.zeros((8, 8), dtype=np.float64)
        for idx in range(8):
            b = [(idx >> 2) & 1, (idx >> 1) & 1, idx & 1]
            nb = [b[p[0]], b[p[1]], b[p[2]]]
            M[(nb[0] << 2) | (nb[1] << 1) | nb[2], idx] = 1.0
        P_1q.append(M)
    assert np.max(np.abs(sum(c * M for c, M in zip(P_ANTI, P_1q)))) < 1e-15

    ops = [Q_SYM, Q_MIX, R_SYM, R_MIX, P_P12, P_M12]
    for _ in range(15):
        r = int(rng.integers(1, 5))
        A = rng.normal(size=(4, r)) + 1j * rng.normal(size=(4, r))
        rho = A @ A.conj().T
        rho /= np.trace(rho)
        rho3 = np.kron(np.kron(rho, rho), rho).reshape((2,) * 12)
        rho3_q = rho3.transpose(0, 2, 4, 1, 3, 5, 6, 8, 10, 7, 9, 11).reshape(64, 64)
        T_mat = np.array([[np.trace(np.kron(P_1q[a], P_1q[b]) @ rho3_q).real for b in range(6)] for a in range(6)])
        assert np.max(np.abs(P_ANTI @ T_mat)) < 1e-13
        for o1 in ops:
            for o2 in ops:
                assert float(o1 @ T_mat @ o2) >= -1e-12
    print("[Verify] S_3^N Cayley-Hamilton syzygy & all local PSD operators PASSED (<1e-12)!")


def canonical_count(c: Tuple[int, int, int, int, int, int]) -> Tuple[int, int, int, int, int, int]:
    ce, c12, c13, c23, c123, c132 = c
    t_sorted = tuple(sorted((c12, c13, c23)))
    cyc_sorted = tuple(sorted((c123, c132)))
    return (ce, t_sorted[0], t_sorted[1], t_sorted[2], cyc_sorted[0], cyc_sorted[1])


def solve_rains_3copy_lp(n: int, k_unif: int, verbose: bool = True):
    t0 = time.time()
    canon_list: List[Tuple[int, int, int, int, int, int]] = []
    canon_to_idx: Dict[Tuple[int, int, int, int, int, int], int] = {}
    for ce in range(n + 1):
        rem1 = n - ce
        for c12 in range(rem1 + 1):
            for c13 in range(c12, rem1 - c12 + 1):
                for c23 in range(c13, rem1 - c12 - c13 + 1):
                    rem2 = rem1 - c12 - c13 - c23
                    for c123 in range(rem2 // 2 + 1):
                        c132 = rem2 - c123
                        tup = (ce, c12, c13, c23, c123, c132)
                        canon_to_idx[tup] = len(canon_list)
                        canon_list.append(tup)
    n_vars = len(canon_list)

    bounds = []
    fixed_count = 0
    for ce, c12, c13, c23, c123, c132 in canon_list:
        if n - ce <= k_unif:
            val = (0.5 ** (c12 + c13 + c23)) * (0.25 ** (c123 + c132))
            bounds.append((val, val))
            fixed_count += 1
        else:
            bounds.append((-1.0, 1.0))

    # 1. Exact Cayley-Hamilton syzygy equalities (dim 2 < 3)
    A_eq_rows, b_eq_rows = [], []
    seen_syz = set()
    for ce in range(n):
        rem1 = (n - 1) - ce
        for c12 in range(rem1 + 1):
            for c13 in range(c12, rem1 - c12 + 1):
                for c23 in range(c13, rem1 - c12 - c13 + 1):
                    rem2 = rem1 - c12 - c13 - c23
                    for c123 in range(rem2 // 2 + 1):
                        c132 = rem2 - c123
                        base = [ce, c12, c13, c23, c123, c132]
                        row = np.zeros(n_vars, dtype=np.float64)
                        for a, coeff in enumerate(P_ANTI):
                            base[a] += 1
                            idx = canon_to_idx[canonical_count(tuple(base))]
                            base[a] -= 1
                            row[idx] += coeff
                        if np.max(np.abs(row)) > 1e-12:
                            key = tuple(np.round(row, 8))
                            if key not in seen_syz:
                                seen_syz.add(key)
                                A_eq_rows.append(row)
                                b_eq_rows.append(0.0)

    # Build 4-group collapsed basis [ce, c23, u=c12+c13, w=c123+c132]
    t4_list, t4_to_idx = [], {}
    for ce in range(n + 1):
        for c23 in range(n - ce + 1):
            for u in range(n - ce - c23 + 1):
                w = n - ce - c23 - u
                t4_to_idx[(ce, c23, u, w)] = len(t4_list)
                t4_list.append((ce, c23, u, w))
    n_t4 = len(t4_list)
    M_4toC = np.zeros((n_t4, n_vars), dtype=np.float64)
    for r4, (ce, c23, u, w) in enumerate(t4_list):
        for c12 in range(u + 1):
            c13 = u - c12
            cu = math.comb(u, c12)
            for c123 in range(w + 1):
                c132 = w - c123
                cw = math.comb(w, c123)
                idx = canon_to_idx[canonical_count((ce, c12, c13, c23, c123, c132))]
                M_4toC[r4, idx] += cu * cw

    ops_4 = [
        np.array([1.0, 1.0, 1.0, 1.0]) / 6.0,       # 0: Q_SYM
        np.array([2.0, 0.0, 0.0, -1.0]) / 3.0,      # 1: Q_MIX
        np.array([3.0, 3.0, -1.0, -1.0]) / 6.0,     # 2: R_SYM
        np.array([2.0, -2.0, 0.0, 1.0]) / 3.0,      # 3: R_MIX
        np.array([1.0, 1.0, 0.0, 0.0]) / 2.0,       # 4: P_P23
        np.array([1.0, -1.0, 0.0, 0.0]) / 2.0,      # 5: P_M23 (Rains 2-copy shadow S_j >= 0)
        np.array([-1.0, 2.0, 0.0, 0.0]),            # 6: W_P23 = 2(23) - e (Pauli weight-1 -> a_j >= 0)
        np.array([1.0, 0.0, 0.0, 0.0]),             # 7: W_E   = e         (Pauli weight-0 -> a_j >= 0)
        np.array([0.0, 1.0, 0.0, 0.0]),             # 8: (23)              (dual b_j >= 0)
        np.array([2.0, -1.0, 0.0, 0.0]),            # 9: 2e - (23)         (dual b_j >= 0)
    ]

    def conv_poly(p1: Dict[Tuple[int, int, int, int], float], v: np.ndarray) -> Dict[Tuple[int, int, int, int], float]:
        out: Dict[Tuple[int, int, int, int], float] = {}
        for (a, b, c, d), val in p1.items():
            if v[0] != 0.0:
                k = (a + 1, b, c, d); out[k] = out.get(k, 0.0) + val * v[0]
            if v[1] != 0.0:
                k = (a, b + 1, c, d); out[k] = out.get(k, 0.0) + val * v[1]
            if v[2] != 0.0:
                k = (a, b, c + 1, d); out[k] = out.get(k, 0.0) + val * v[2]
            if v[3] != 0.0:
                k = (a, b, c, d + 1); out[k] = out.get(k, 0.0) + val * v[3]
        return out

    A_ub_rows, b_ub_rows = [], []

    def add_family(op_indices: List[int]):
        r = len(op_indices)
        def rec(op_pos: int, rem: int, cur_poly: Dict[Tuple[int, int, int, int], float]):
            if op_pos == r - 1:
                p = cur_poly
                for _ in range(rem):
                    p = conv_poly(p, ops_4[op_indices[op_pos]])
                vec4 = np.zeros(n_t4, dtype=np.float64)
                for k4, val in p.items():
                    vec4[t4_to_idx[k4]] = val
                row = -(vec4 @ M_4toC)
                nm = float(np.max(np.abs(row)))
                if nm > 1e-13:
                    A_ub_rows.append(row / nm)
                    b_ub_rows.append(0.0)
                return
            p = cur_poly
            for m in range(rem + 1):
                rec(op_pos + 1, rem - m, p)
                if m < rem:
                    p = conv_poly(p, ops_4[op_indices[op_pos]])
        rec(0, n, {(0, 0, 0, 0): 1.0})

    # Exact 2-copy Shor-Laflamme + Rains shadow LP:
    add_family([6, 7])          # a_j >= 0
    add_family([4, 5])          # S_j >= 0 (wait: S_j uses 2e - 2(23) and 2(23) -> let's also add exact S_j!)
    add_family([8, 9])          # b_j >= 0
    # Wait: check exact Rains 2-copy shadow S_j in terms of e and (23):
    # S_j = (1/2^n) sum_i (-1)^i K_j(i) a_i!
    # On 1 qubit: a_0 = e, a_1 = 2(23) - e.
    # S_0 = (a_0 - a_1)/2 = (e - (2(23) - e))/2 = e - (23) = 2 * P_M23!
    # S_1 = (3 a_0 + a_1)/2 = (3e + 2(23) - e)/2 = e + (23) = 2 * P_P23!
    # YES!! Family [4, 5] IS LITERALLY EXACT S_j >= 0!!
    # Now add 3-copy Schur-Weyl + Rains 1-copy spin-flip:
    add_family([0, 1, 2, 3])
    # And hybrid 2-copy PSD + 3-copy Schur-Weyl PSD:
    add_family([4, 5, 0, 1])

    A_eq = np.array(A_eq_rows, dtype=np.float64)
    b_eq = np.array(b_eq_rows, dtype=np.float64)
    A_ub = np.array(A_ub_rows, dtype=np.float64)
    b_ub = np.array(b_ub_rows, dtype=np.float64)

    idx_b0 = canon_to_idx[canonical_count((0, n, 0, 0, 0, 0))]
    idx_t3 = canon_to_idx[canonical_count((0, 0, 0, 0, n, 0))]

    # Solve 1: Maximize b0 = Tr(rho^2)
    c_b0 = np.zeros(n_vars, dtype=np.float64); c_b0[idx_b0] = -1.0
    res_b0 = linprog(c_b0, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res_b0.success, f"LP b0 failed: {res_b0.message}"
    b0_max = -float(res_b0.fun)
    r_from_b0 = 1.0 / b0_max

    # Solve 2: Maximize t3 = Tr(rho^3)
    c_t3 = np.zeros(n_vars, dtype=np.float64); c_t3[idx_t3] = -1.0
    res_t3 = linprog(c_t3, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res_t3.success, f"LP t3 failed: {res_t3.message}"
    t3_max = -float(res_t3.fun)
    r_from_t3 = 1.0 / math.sqrt(t3_max) if t3_max > 0 else float("inf")

    if verbose:
        print(
            f"[Rains 3-copy S_3 LP | N={n:2d}, k={k_unif}] vars={n_vars} (fixed={fixed_count}), "
            f"eqs={len(A_eq)}, ineqs={len(A_ub)} ({time.time()-t0:.2f}s)\n"
            f"  max Tr(rho^2) = {b0_max:.8f} => R >= {r_from_b0:.6f} (ceil {math.ceil(r_from_b0 - 1e-7)})\n"
            f"  max Tr(rho^3) = {t3_max:.8f} => R >= {r_from_t3:.6f} (ceil {math.ceil(r_from_t3 - 1e-7)})"
        )
    return b0_max, t3_max


if __name__ == "__main__":
    verify_identities_on_random_states()
    for n, k in [(5, 2), (7, 3), (9, 4), (11, 5), (13, 6)]:
        solve_rains_3copy_lp(n, k)
