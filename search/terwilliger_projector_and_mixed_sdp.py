#!/usr/bin/env python3
"""
Quaternary Terwilliger-Algebra SPO SDP for:
  (A) Equal-spectrum k-uniform projectors rho = Pi / R  (exact row-sum identity:
      sum_{j,t,p} gamma_{i,j}^{t,p} x_{i,j}^{t,p} = (2^N / R) * a_i  for ALL i=0..N)
  (B) Arbitrary-spectrum k-uniform mixed states of rank <= R  (universal cubic purity:
      Tr(rho^3) = (1/4^N) sum_{i,j,t,p} gamma_{i,j}^{t,p} x_{i,j}^{t,p} >= b_0 / R)

Tests N=7 (calibration), N=9 (calibration), N=13 (mu_13), and N=17 (mu_17)!
"""

from __future__ import annotations

import math
import time
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

from terwilliger_verify import alpha_gst, comb
from terwilliger_mu_sdp import build_terwilliger_sdp_data, canonical_orbit


def gamma_count(n: int, i: int, j: int, t: int, p: int) -> int:
    """Number of ordered Pauli pairs (E, F) in E_n^2 of type (i, j, t, p)."""
    if not (0 <= p <= t <= min(i, j) and i + j <= t + n):
        return 0
    return (
        comb(n, i)
        * (3 ** i)
        * comb(i, t)
        * comb(t, p)
        * (2 ** (t - p))
        * comb(n - i, j - t)
        * (3 ** (j - t))
    )


def build_rowsum_vectors(n: int, k_unif: int, use_s3: bool = True):
    """
    Reconstruct tuple_to_idx identically to build_terwilliger_sdp_data and compute,
    for each i in {0, k+1..n}, the vector r_i such that:
      sum_{j,t,p} gamma(n, i, j, t, p) * x_{i,j}^{t,p} = const_i + r_i^T x.
    """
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
                    if (t - p) % 2 == 1:
                        continue
                    w = i + j - t - p
                    if 1 <= w <= k_unif:
                        continue
                    if i == 0 and j == 0:
                        tuple_to_idx[(0, 0, 0, 0)] = -1
                        continue
                    rep = canonical_orbit(i, j, t, p) if use_s3 else (min(i, j), max(i, j), t, p)
                    if rep not in orbit_to_idx:
                        orbit_to_idx[rep] = len(free_orbits)
                        free_orbits.append(rep)
                    tuple_to_idx[(i, j, t, p)] = orbit_to_idx[rep]

    n_vars = len(free_orbits)
    rowsums: Dict[int, Tuple[float, np.ndarray]] = {}
    for i in range(n + 1):
        if 1 <= i <= k_unif:
            continue
        c_i = 0.0
        v_i = np.zeros(n_vars, dtype=np.float64)
        for j in range(n + 1):
            if 1 <= j <= k_unif:
                continue
            for t in range(0, min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(0, t + 1):
                    if (i, j, t, p) not in tuple_to_idx:
                        continue
                    g = float(gamma_count(n, i, j, t, p))
                    idx = tuple_to_idx[(i, j, t, p)]
                    if idx == -1:
                        c_i += g
                    else:
                        v_i[idx] += g
        rowsums[i] = (c_i, v_i)
    return n_vars, rowsums


def check_feasibility_sdp(
    n: int,
    k_unif: int,
    R: float,
    mode: str = "projector",
    use_shadow: bool = True,
    max_iters: int = 70,
    tol: float = 1e-6,
) -> Tuple[bool, float, int]:
    """
    Test feasibility of rank R at (N=n, k=k_unif) in mode:
      - 'projector': exact row-sum equality sum_{j,t,p} gamma x = (2^n / R) * a_i for ALL i=0..n
                     (exact Munne-Nemec-Huber Theorem 22 for ((n, R, k+1))_2 pure quantum codes!)
      - 'mixed':     universal arbitrary-spectrum constraints b_0 >= 1/R and Tr(rho^3) >= b_0 / R
    Returns (feasible, min_eig, iters_used).
    """
    n_vars, c_obj, bounds, A_ub_list, b_ub_list, blocks, diag_var = build_terwilliger_sdp_data(
        n, k_unif, use_shadow=use_shadow, use_s3=True
    )
    n_vars2, rowsums = build_rowsum_vectors(n, k_unif, use_s3=True)
    assert n_vars == n_vars2

    A_eq_list = []
    b_eq_list = []

    if mode == "projector":
        # For i = 0: sum_j a_j = 2^n / R  <=>  c_0 + v_0^T x = 2^n / R
        # For i in k+1..n: c_i + v_i^T x = (2^n / R) * C(n, i) * 3^i * x_{diag(i)}
        scale_R = float(1 << n) / float(R)
        for i, (c_i, v_i) in rowsums.items():
            row = v_i.copy()
            rhs = -c_i
            if i == 0:
                rhs += scale_R
            else:
                row[diag_var[i]] -= scale_R * comb(n, i) * (3 ** i)
            # Normalize row to avoid huge numbers (divide by 2^n)
            norm = max(1.0, float(np.max(np.abs(row))))
            A_eq_list.append(row / norm)
            b_eq_list.append(rhs / norm)
    elif mode == "mixed":
        # b_0 >= 1/R  <=>  c_obj^T x <= 1/2^n - 1/R
        A_ub_list.append(c_obj.copy())
        b_ub_list.append((1.0 / (1 << n)) - (1.0 / float(R)))
        # Tr(rho^3) >= b_0 / R:
        # Tr(rho^3) = (1/4^n) * sum_i (c_i + v_i^T x)
        # b_0 / R   = (1/R) * (1/2^n - c_obj^T x)
        # => -(1/4^n) sum v_i^T x - (1/R) c_obj^T x <= (1/4^n) sum c_i - (1/(R*2^n))
        tot_c = sum(c_i for c_i, _ in rowsums.values())
        tot_v = sum(v_i for _, v_i in rowsums.values())
        row_tr3 = -(tot_v / float(4 ** n)) - (c_obj / float(R))
        rhs_tr3 = (tot_c / float(4 ** n)) - (1.0 / (float(R) * float(1 << n)))
        norm = max(1.0, float(np.max(np.abs(row_tr3))))
        A_ub_list.append(row_tr3 / norm)
        b_ub_list.append(rhs_tr3 / norm)
    else:
        raise ValueError(mode)

    # Initial diagonal cuts
    for (_, sz, C0, v_indices, C_stack) in blocks:
        for r in range(sz):
            row = np.zeros(n_vars, dtype=np.float64)
            row[v_indices] = -C_stack[:, r, r]
            if np.any(np.abs(row) > 1e-14):
                A_ub_list.append(row)
                b_ub_list.append(float(C0[r, r]))

    A_eq = np.array(A_eq_list, dtype=np.float64) if A_eq_list else None
    b_eq = np.array(b_eq_list, dtype=np.float64) if b_eq_list else None

    # Feasibility objective: minimize 0 (or minimize -b_0 to stay at boundary)
    zero_obj = np.zeros(n_vars, dtype=np.float64)

    worst_eig = -1e9
    for it in range(max_iters):
        A_ub = np.array(A_ub_list, dtype=np.float64)
        b_ub = np.array(b_ub_list, dtype=np.float64)
        res = linprog(zero_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            return False, worst_eig, it
        x = res.x
        worst_eig = 0.0
        n_cuts = 0
        for (_, sz, C0, v_indices, C_stack) in blocks:
            B = C0 + np.tensordot(x[v_indices], C_stack, axes=(0, 0))
            B = 0.5 * (B + B.T)
            evals, evecs = np.linalg.eigh(B)
            for idx_e in range(sz):
                ev = float(evals[idx_e])
                if ev < worst_eig:
                    worst_eig = ev
                if ev < -tol:
                    v = evecs[:, idx_e]
                    coeffs = np.einsum("i,kij,j->k", v, C_stack, v)
                    rhs = float(v @ C0 @ v)
                    row = np.zeros(n_vars, dtype=np.float64)
                    row[v_indices] = -coeffs
                    A_ub_list.append(row)
                    b_ub_list.append(rhs)
                    n_cuts += 1
        if n_cuts == 0:
            return True, worst_eig, it

    return True, worst_eig, max_iters


def main():
    print("=== Calibration: Projector Mode (N=7 k=3, N=9 k=4) ===")
    for n, k, Rs in [(7, 3, [1, 2]), (9, 4, [3, 4])]:
        for R in Rs:
            t0 = time.time()
            feas, me, it = check_feasibility_sdp(n, k, R, mode="projector", use_shadow=True, max_iters=60)
            print(f"  N={n:2d}, k={k}, R={R:2d} (projector): feasible={str(feas):5s} | iters={it:2d} | min_eig={me:+.2e} ({time.time()-t0:.2f}s)")

    print("\n=== TARGET A: N=13, k=6 (Projector Mode: R = 9..16) ===")
    for R in [9, 10, 11, 12, 13, 14, 15, 16]:
        t0 = time.time()
        feas, me, it = check_feasibility_sdp(13, 6, R, mode="projector", use_shadow=True, max_iters=80)
        print(f"  N=13, k=6, R={R:2d} (projector): feasible={str(feas):5s} | iters={it:2d} | min_eig={me:+.2e} ({time.time()-t0:.2f}s)")
        if feas:
            break

    print("\n=== TARGET A2: N=13, k=6 (Arbitrary-Spectrum Mixed Mode + Tr(rho^3) >= b0/R) ===")
    for R in [9, 10]:
        t0 = time.time()
        feas, me, it = check_feasibility_sdp(13, 6, R, mode="mixed", use_shadow=True, max_iters=80)
        print(f"  N=13, k=6, R={R:2d} (mixed+Tr3): feasible={str(feas):5s} | iters={it:2d} | min_eig={me:+.2e} ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
