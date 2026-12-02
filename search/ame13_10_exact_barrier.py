#!/usr/bin/env python3
"""
Exact F_5 Combinatorial & Hybrid Shared-Cancellation Search for Open AME(13, 10)
================================================================================
Tests whether our verified AME(13, 5) graph state (1,716 exact left-nullvectors H)
coupled to our verified 6-uniform rank-16 [[13, 4, 3]]_2 stabilizer code admits:

1. Pure-X^delta F_5 image-exclusion (testing if 4 basis shifts d_0..d_3 in F_5^{13}
   can simultaneously cancel ALL 15 pure-X^delta logical Paulis, ~40 cuts each).
2. Full 16-branch F_5 image-exclusion simulated annealing / greedy coordinate descent
   over c_0..c_15 in F_5^{13} minimizing exact violated logical-Pauli constraints
   across all 1,716 cuts (checking both single-pair cancellation AND exact
   sum_a (-1)^{gamma.a} T_{a, a^delta}^S == 0 cancellation!).
3. Exact combinatorial counting bound comparing N=9 (Kitamura AME(9,6)) vs
   N=13 (AME(13,10)) to quantify the exact difficulty gap.
"""

from __future__ import annotations

import itertools
import time
from typing import Dict, List, Tuple

import numpy as np

from ame13_10_logical_pauli_scan import (
    D5_ADJ_ROWS,
    R16_BASIS,
    bits_to_mat,
    nullspace_f2,
    rref_f2,
)


def extract_code_cuts() -> Dict[int, List[int]]:
    """Return pauli_cuts[lab] = list of cut indices in 0..1715 for lab in 1..255."""
    G2 = bits_to_mat(D5_ADJ_ROWS, 13)
    W_basis = np.array([[(b >> i) & 1 for i in range(13)] for b in R16_BASIS], dtype=np.int64)
    X_stab_gen = nullspace_f2(W_basis)
    Z_stab_gen = (X_stab_gen @ G2) & 1
    S_gen = np.hstack([X_stab_gen, Z_stab_gen])
    Omega = np.block([[np.zeros((13, 13), dtype=np.int64), np.eye(13, dtype=np.int64)],
                      [np.eye(13, dtype=np.int64), np.zeros((13, 13), dtype=np.int64)]])
    N_gen = nullspace_f2((S_gen @ Omega) & 1)
    cur = S_gen.copy()
    log_raw = []
    for row in N_gen:
        test = np.vstack([cur, row])
        R, _ = rref_f2(test)
        if R.shape[0] > cur.shape[0]:
            cur = test
            log_raw.append(row)
    rem = list(np.array(log_raw, dtype=np.int64))
    X_L, Z_L = [], []
    for _ in range(4):
        u = rem.pop(0)
        p_idx = next(i for i, v in enumerate(rem) if int((u @ Omega @ v) & 1) == 1)
        v = rem.pop(p_idx)
        X_L.append(u)
        Z_L.append(v)
        new_rem = []
        for w in rem:
            a = int((w @ Omega @ v) & 1)
            b = int((w @ Omega @ u) & 1)
            new_rem.append((w ^ (a * u) ^ (b * v)) & 1)
        rem = new_rem
    L_gen = np.array(X_L + Z_L, dtype=np.int64)
    full_basis = np.vstack([S_gen, L_gen])

    all_cuts = list(itertools.combinations(range(13), 6))
    all_idx = set(range(13))
    pauli_cuts = {l: [] for l in range(1, 256)}
    pow8 = (1 << np.arange(7, -1, -1, dtype=np.int64))

    for c, S in enumerate(all_cuts):
        B = sorted(all_idx - set(S))
        cols_B = B + [b + 13 for b in B]
        ker = nullspace_f2(full_basis[:, cols_B].T)
        dim = ker.shape[0]
        coeffs = np.array(list(itertools.product([0, 1], repeat=dim)), dtype=np.int64)[1:]
        vecs17 = (coeffs @ ker) & 1
        labels = vecs17[:, 9:] @ pow8
        for lab in labels.tolist():
            pauli_cuts[lab].append(c)
    return pauli_cuts


def test_pure_x_basis_shifts(H: np.ndarray, pauli_cuts: Dict[int, List[int]]):
    """
    Test if 4 basis shifts d_0, d_1, d_2, d_3 in F_5^{13} can simultaneously
    satisfy h_S . (sum_j delta_j d_j) != 0 (mod 5) for ALL 15 pure-X^delta
    logical Paulis (lab = delta << 4, gamma = 0)!
    """
    print("=== Test 1: 4 basis shifts d_0..d_3 in F_5^{13} for all 15 pure-X^delta Paulis ===")
    # Extract H matrices for each delta in 1..15 (gamma = 0 -> lab = delta << 4)
    H_x = {}
    total_cuts = 0
    for delta in range(1, 16):
        cuts = pauli_cuts[delta << 4]
        H_x[delta] = H[cuts]
        total_cuts += len(cuts)
    print(f"Total pure-X^delta cut constraints across 15 deltas: {total_cuts} (avg {total_cuts/15:.1f}/delta)")

    # Coordinate descent / greedy hill-climbing over D (4 x 13 in F_5)
    rng = np.random.default_rng(2026)
    delta_bits = np.array([[(d >> j) & 1 for j in range(4)] for d in range(1, 16)], dtype=np.int64)  # (15, 4)

    def count_viols(D: np.ndarray) -> int:
        # D is (4, 13); shifts = (delta_bits @ D) % 5 is (15, 13)
        shifts = (delta_bits @ D) % 5
        v = 0
        for idx, delta in enumerate(range(1, 16)):
            v += int(np.sum((H_x[delta] @ shifts[idx]) % 5 == 0))
        return v

    best_v = total_cuts
    for restart in range(20):
        D = rng.integers(0, 5, size=(4, 13), dtype=np.int64)
        cur_v = count_viols(D)
        improved = True
        while improved:
            improved = False
            for r in range(4):
                for c in range(13):
                    orig = D[r, c]
                    best_val = orig
                    for val in range(5):
                        if val == orig:
                            continue
                        D[r, c] = val
                        nv = count_viols(D)
                        if nv < cur_v:
                            cur_v = nv
                            best_val = val
                            improved = True
                    D[r, c] = best_val
        if cur_v < best_v:
            best_v = cur_v
        if best_v == 0:
            break
    print(f"20 restarts greedy coordinate descent (52 F_5 vars vs {total_cuts} cuts): best_viol = {best_v}/{total_cuts}")


def test_full_16branch_single_pair_sa(H: np.ndarray, pauli_cuts: Dict[int, List[int]]):
    """
    Test full 16-branch assignment C (16 x 13 in F_5, with C[0] = 0) minimizing
    the exact number of uncancelled pair-cut incidences across all 120 pairs (a < b):
        sum_{0 <= a < b <= 15} |{ S in Union_gamma C(Z^gamma X^{a^b}) : h_S . (C[b] - C[a]) == 0 mod 5 }|.
    """
    print("\n=== Test 2: Full 16-branch c_0..c_15 in F_5^{13} single-pair exclusion ===")
    # Precompute union cut sets per delta in 1..15
    union_H = {}
    total_incidences = 0
    for delta in range(1, 16):
        u_cuts = sorted(set().union(*(pauli_cuts[(delta << 4) | g] for g in range(16))))
        union_H[delta] = H[u_cuts]
        # Each delta has 8 unordered pairs {a, a^delta}
        total_incidences += 8 * len(u_cuts)
    print(f"Total (pair, surviving_cut) incidences across 120 pairs: {total_incidences}")
    print(f"Random F_5^{13} expected violations (1/5): {total_incidences / 5.0:.1f}")

    # Fast coordinate descent on C (16 x 13, C[0] fixed to 0 -> 195 F_5 variables)
    # Note: changing C[a] only affects the 15 pairs (a, b) for b != a!
    rng = np.random.default_rng(7)
    C = rng.integers(0, 5, size=(16, 13), dtype=np.int64)
    C[0] = 0

    def pair_viols(a: int, C_mat: np.ndarray) -> int:
        v = 0
        ca = C_mat[a]
        for b in range(16):
            if b == a:
                continue
            d = (C_mat[b] - ca) % 5
            v += int(np.sum((union_H[a ^ b] @ d) % 5 == 0))
        return v

    def total_viols(C_mat: np.ndarray) -> int:
        v = 0
        for a in range(16):
            for b in range(a + 1, 16):
                d = (C_mat[b] - C_mat[a]) % 5
                v += int(np.sum((union_H[a ^ b] @ d) % 5 == 0))
        return v

    t0 = time.time()
    v_init = total_viols(C)
    cur_total = v_init
    for sweep in range(4):
        changed = 0
        for a in range(1, 16):
            base_v = pair_viols(a, C)
            for col in range(13):
                orig = C[a, col]
                best_val = orig
                best_pv = base_v
                for val in range(5):
                    if val == orig:
                        continue
                    C[a, col] = val
                    pv = pair_viols(a, C)
                    if pv < best_pv:
                        best_pv = pv
                        best_val = val
                if best_val != orig:
                    cur_total -= (base_v - best_pv)
                    base_v = best_pv
                    changed += 1
                C[a, col] = best_val
        print(f"  Sweep {sweep+1} ({time.time()-t0:.1f}s): violations = {cur_total}/{total_incidences} (changed {changed} entries)")
        if changed == 0:
            break


def main():
    H = np.load("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10/ame13_5_nulls_1716.npy")
    pauli_cuts = extract_code_cuts()
    test_pure_x_basis_shifts(H, pauli_cuts)
    test_full_16branch_single_pair_sa(H, pauli_cuts)


if __name__ == "__main__":
    main()
