#!/usr/bin/env python3
"""
Quaternary Terwilliger-Algebra / SPO SDP Lower Bounds on mu_N (N = 7, 9, 11, 13, 15, 17)
=========================================================================================
Computes the exact symmetry-reduced State Polynomial Optimization (SPO) SDP bound
(Munne-Nemec-Huber arXiv:2408.10323v2 / Gijswijt-Schrijver-Tanaka 2006) for ANY
k-uniform N-qubit mixed state rho (arbitrary spectrum, rank <= R):

  Maximize  b_0 = (1/2^N) * sum_{i=0}^N a_i
  s.t.      x_{0,0}^{0,0} = 1
            x_{i,0}^{0,0} = x_{0,i}^{0,0} = x_{i,i}^{i,i} >= 0,  a_i = C(N,i) 3^i x_{i,0}^{0,0}
            x_{i,j}^{t,p} = 0   if (t - p) odd  OR  any of {i, j, i+j-t-p} in {1..k}
            S_3 triple symmetry: x_{i,j}^{t,p} = x_{j,i}^{t,p} = x_{i, i+j-t-p}^{i-p, i-t}
            b_j >= 0, s_j >= 0  (Shor-Laflamme + Rains shadow inequalities)
            B_{a,k}(x) >= 0     for all Terwilliger blocks 0 <= a <= k <= (N+a)//2

Solved via exact Kelley / analytic-center-free cutting-plane SDP using SciPy HiGHS!
Every cut v^T B_{a,k}(x) v >= 0 is a valid dual rank-1 PSD witness, so every converged
solution directly yields an exact lower bound mu_N >= ceil(1 / b_0*).
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

from terwilliger_verify import alpha_gst, comb


def krawtchouk(n: int, j: int, i: int) -> int:
    s = 0
    for r in range(j + 1):
        if r <= i and j - r <= n - i:
            s += ((-1) ** r) * (3 ** (j - r)) * math.comb(i, r) * math.comb(n - i, j - r)
    return s


def canonical_orbit(i: int, j: int, t: int, p: int) -> Tuple[int, int, int, int]:
    """
    Return the canonical S_3-orbit representative of a commuting triple (E, F, EF)
    with type (i, j, t, p), where t - p is even.
    The 6 permutations of (E, F, G=EF) yield:
      (E, F): (i, j, t, p)
      (F, E): (j, i, t, p)
      (E, G): (i, w, i-p, i-t)   where w = i + j - t - p
      (G, E): (w, i, i-p, i-t)
      (F, G): (j, w, j-p, j-t)
      (G, F): (w, j, j-p, j-t)
    """
    w = i + j - t - p
    cands = [
        (i, j, t, p),
        (j, i, t, p),
        (i, w, i - p, i - t),
        (w, i, i - p, i - t),
        (j, w, j - p, j - t),
        (w, j, j - p, j - t),
    ]
    return min(cands)


def build_terwilliger_sdp_data(n: int, k_unif: int, use_shadow: bool = True, use_s3: bool = True):
    """
    Construct the variable mapping, linear constraints, and Terwilliger block tensors
    for N=n, k=k_unif.
    """
    # Step 1: Collect all nonzero (i, j, t, p) and map to orbit variable indices
    orbit_to_idx: Dict[Tuple[int, int, int, int], int] = {}
    tuple_to_idx: Dict[Tuple[int, int, int, int], int] = {}

    # Index 0 is ALWAYS fixed to x_{0,0}^{0,0} = 1 (handled as constant term, not free var)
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
                    if (t - p) % 2 == 1:
                        continue  # anti-commuting -> 0
                    w = i + j - t - p
                    if 1 <= w <= k_unif:
                        continue  # k-uniformity on EF -> 0
                    if i == 0 and j == 0:
                        tuple_to_idx[(0, 0, 0, 0)] = -1  # constant 1.0
                        continue
                    rep = canonical_orbit(i, j, t, p) if use_s3 else (min(i, j), max(i, j), t, p)
                    # Note: (i, 0, 0, 0), (0, i, 0, 0), (i, i, i, i) are automatically in the SAME S_3 orbit!
                    if not use_s3 and ((i == 0 and j > 0) or (j == 0 and i > 0) or (i == j and t == i and p == i)):
                        wt = max(i, j)
                        rep = (0, wt, 0, 0)
                    if rep not in orbit_to_idx:
                        orbit_to_idx[rep] = len(free_orbits)
                        free_orbits.append(rep)
                    tuple_to_idx[(i, j, t, p)] = orbit_to_idx[rep]

    n_vars = len(free_orbits)

    # Identify the diagonal / weight-enumerator variable index for each i in {k+1..n}
    diag_var: Dict[int, int] = {}
    for i in range(k_unif + 1, n + 1):
        diag_var[i] = tuple_to_idx[(i, 0, 0, 0)]

    # Objective: maximize b_0 = (1/2^n) * (1 + sum_{i=k+1}^n C(n,i) 3^i x_i)
    # In linprog (minimization): minimize c^T x
    c_obj = np.zeros(n_vars, dtype=np.float64)
    for i in range(k_unif + 1, n + 1):
        c_obj[diag_var[i]] = -comb(n, i) * (3 ** i) / float(1 << n)

    # Variable bounds: diag vars >= 0 (and <= 1 since |Tr(E rho)|^2 <= 1),
    # off-diagonal vars in [-1, 1] (since |Tr(E rho) Tr(F rho) Tr(EF rho)| <= 1!)
    bounds = []
    diag_set = set(diag_var.values())
    for v_idx in range(n_vars):
        if v_idx in diag_set:
            bounds.append((0.0, 1.0))
        else:
            bounds.append((-1.0, 1.0))

    # Linear inequalities: b_j >= 0 (and optionally s_j >= 0)
    A_ub = []
    b_ub = []
    for j in range(n + 1):
        row = np.zeros(n_vars, dtype=np.float64)
        for i in range(k_unif + 1, n + 1):
            row[diag_var[i]] = -krawtchouk(n, j, i) * comb(n, i) * (3 ** i)
        A_ub.append(row)
        b_ub.append(float(krawtchouk(n, j, 0)))

    if use_shadow:
        for j in range(n + 1):
            row = np.zeros(n_vars, dtype=np.float64)
            for i in range(k_unif + 1, n + 1):
                row[diag_var[i]] = -((-1) ** i) * krawtchouk(n, j, i) * comb(n, i) * (3 ** i)
            A_ub.append(row)
            b_ub.append(float(krawtchouk(n, j, 0)))

    # Build Terwilliger block coefficient arrays!
    # Each block (a, k) has active indices active_i = [i for i in range(k, n+a-k+1) if not (1 <= i <= k_unif)]
    # B_{a,k}(x) = C_0 + sum_{v} x_v * C_v  (stored as dense (sz, sz) const + list of (v, mat) or (n_vars, sz, sz))
    blocks = []
    for a in range(n + 1):
        for k_blk in range(a, (n + a) // 2 + 1):
            lo, hi = k_blk, n + a - k_blk
            active = [i for i in range(lo, hi + 1) if not (1 <= i <= k_unif)]
            sz = len(active)
            if sz == 0:
                continue
            C0 = np.zeros((sz, sz), dtype=np.float64)
            # Sparse map var_idx -> (sz, sz) matrix
            Cv_map: Dict[int, np.ndarray] = {}
            for ri, i in enumerate(active):
                for cj, j in enumerate(active):
                    for t in range(0, min(i, j) + 1):
                        if i + j > t + n:
                            continue
                        for p in range(0, t + 1):
                            if (i, j, t, p) not in tuple_to_idx:
                                continue
                            coeff = alpha_gst(i, j, t, p, a, k_blk, n, q=4)
                            if abs(coeff) < 1e-15:
                                continue
                            v_idx = tuple_to_idx[(i, j, t, p)]
                            if v_idx == -1:
                                C0[ri, cj] += coeff
                            else:
                                if v_idx not in Cv_map:
                                    Cv_map[v_idx] = np.zeros((sz, sz), dtype=np.float64)
                                Cv_map[v_idx][ri, cj] += coeff
            if not Cv_map and np.all(np.abs(C0) < 1e-15):
                continue
            # Pack into compact arrays for fast evaluation and cut generation
            v_indices = np.array(sorted(Cv_map.keys()), dtype=np.int64)
            C_stack = np.array([Cv_map[v] for v in v_indices], dtype=np.float64)  # (n_local, sz, sz)
            blocks.append(((a, k_blk), sz, C0, v_indices, C_stack))

    return n_vars, c_obj, bounds, A_ub, b_ub, blocks, diag_var


def solve_terwilliger_sdp(
    n: int,
    k_unif: int,
    use_shadow: bool = True,
    max_iters: int = 80,
    tol: float = 1e-6,
    verbose: bool = True,
):
    t0 = time.time()
    n_vars, c_obj, bounds, A_ub_list, b_ub_list, blocks, diag_var = build_terwilliger_sdp_data(
        n, k_unif, use_shadow=use_shadow, use_s3=True
    )
    max_sz = max(b[1] for b in blocks)
    if verbose:
        print(
            f"\n=== Terwilliger SPO SDP: N={n}, k={k_unif} (shadow={use_shadow}) | "
            f"vars={n_vars}, blocks={len(blocks)}, max_block={max_sz}x{max_sz} (prep {time.time()-t0:.2f}s) ==="
        )

    # First check 1-copy LP baseline (iteration 0)
    # Add initial diagonal positivity cuts B[r, r] >= 0 for all blocks (cheap, accelerates convergence!)
    for (_, sz, C0, v_indices, C_stack) in blocks:
        for r in range(sz):
            row = np.zeros(n_vars, dtype=np.float64)
            row[v_indices] = -C_stack[:, r, r]
            if np.any(np.abs(row) > 1e-14):
                A_ub_list.append(row)
                b_ub_list.append(float(C0[r, r]))

    # Solve with Kelley cutting planes!
    b0_lp_base = None
    best_b0 = None
    min_eig_final = -1e9
    for it in range(max_iters):
        A_ub = np.array(A_ub_list, dtype=np.float64)
        b_ub = np.array(b_ub_list, dtype=np.float64)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            print(f"  [iter {it:2d}] LP INFEASIBLE or FAILED: {res.message}")
            return None
        x = res.x
        b0 = (1.0 / (1 << n)) - float(np.dot(c_obj, x))
        if b0_lp_base is None:
            b0_lp_base = b0
        best_b0 = b0

        # Evaluate all blocks and add cuts for ALL negative eigenvalues
        worst_eig = 0.0
        n_cuts_added = 0
        for ((a, k_blk), sz, C0, v_indices, C_stack) in blocks:
            B = C0 + np.tensordot(x[v_indices], C_stack, axes=(0, 0))
            B = 0.5 * (B + B.T)
            evals, evecs = np.linalg.eigh(B)
            for idx_e in range(sz):
                ev = float(evals[idx_e])
                if ev < worst_eig:
                    worst_eig = ev
                if ev < -tol:
                    v = evecs[:, idx_e]
                    # Cut: v^T (C0 + sum x_v C_v) v >= 0  <=>  -sum x_v (v^T C_v v) <= v^T C0 v
                    # Compute v^T C_stack v efficiently: einsum('i,kij,j->k', v, C_stack, v)
                    coeffs = np.einsum("i,kij,j->k", v, C_stack, v)
                    rhs = float(v @ C0 @ v)
                    row = np.zeros(n_vars, dtype=np.float64)
                    row[v_indices] = -coeffs
                    A_ub_list.append(row)
                    b_ub_list.append(rhs)
                    n_cuts_added += 1

        min_eig_final = worst_eig
        if verbose and (it in (0, 1, 2, 5, 10, 20, 40, 60) or n_cuts_added == 0 or it == max_iters - 1):
            print(
                f"  [iter {it:2d}] b0 = {b0:.10f} (R >= {1.0/b0:.6f}), "
                f"min_eig = {worst_eig:.3e}, cuts_added = {n_cuts_added}, total_rows = {len(A_ub_list)} ({time.time()-t0:.2f}s)"
            )
        if n_cuts_added == 0:
            break

    print(
        f"  >>> RESULT N={n}, k={k_unif} (shadow={use_shadow}): "
        f"b0* = {best_b0:.10f}, R* = {1.0/best_b0:.6f} => mu_{n} >= {math.ceil(1.0/best_b0 - 1e-7)} "
        f"(min_eig={min_eig_final:.2e}, {time.time()-t0:.2f}s)"
    )
    return best_b0, 1.0 / best_b0


if __name__ == "__main__":
    # Calibration 1: N=7, k=3 WITHOUT shadow (Munne-Nemec-Huber showed Terwilliger alone rules out R=1!)
    solve_terwilliger_sdp(7, 3, use_shadow=False, max_iters=60)
    # Calibration 2: N=7, k=3 WITH shadow
    solve_terwilliger_sdp(7, 3, use_shadow=True, max_iters=60)
    # Calibration 3: N=9, k=4 WITH shadow
    solve_terwilliger_sdp(9, 4, use_shadow=True, max_iters=60)
    # TARGET 1: N=13, k=6 WITH shadow! (1-copy LP gives R* = 8.8000 -> mu_13 >= 9)
    solve_terwilliger_sdp(13, 6, use_shadow=True, max_iters=80)
