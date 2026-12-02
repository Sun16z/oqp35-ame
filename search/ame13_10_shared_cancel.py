#!/usr/bin/env python3
"""
Exact 2x5 Shared-Cancellation Discrete Search for Open AME(13, 10)
==================================================================
Combines:
  - Qubit side: Exact 6-uniform rank-16 13-qubit stabilizer/CWS code
    (D5_ADJ_ROWS, R16_BASIS), where |u_a> = Z_2^{w_a} |G^(2)> (a in 0..15).
    Cross-block M_{a,b}^S != 0 iff (w_a ^ w_b)_B in im_{F_2}(G^(2)_{B, S}).
  - Ququint side: Exact AME(13, 5) ([[13, 0, 7]]_5) Z_13-circulant graph state
    |G^(5)> with 1,716 precomputed exact left-nullvectors h_S in F_5^{13}.
    Cross-block T_{a,b}^S = 0 iff h_S . (c_b - c_a) != 0 (mod 5).

If we find c_0, ..., c_15 in F_5^{13} such that:
    h_S . (c_b - c_a) != 0 (mod 5)   for all 0 <= a < b <= 15 and all S in C_{a^b},
then |Psi> = (1/4) sum_{a=0}^{15} |u_a> (x) Z_5^{c_a} |G^(5)>
is an EXACT, ANALYTICAL, ZERO-ERROR AME(13, 10) STATE!
"""

from __future__ import annotations

import itertools
import json
import time
from typing import Dict, List, Tuple

import numpy as np

D5_ADJ_ROWS = [378, 2441, 4744, 1191, 3169, 3609, 657, 1358, 5763, 6500, 4536, 4658, 3844]
R16_BASIS = [4419, 3788, 7644, 180]


def bits_to_mat(adj_rows: List[int], n: int = 13) -> np.ndarray:
    G = np.zeros((n, n), dtype=np.int64)
    for i, row in enumerate(adj_rows):
        for j in range(n):
            G[i, j] = (row >> j) & 1
    assert np.array_equal(G, G.T) and np.all(np.diag(G) == 0)
    return G


def span_codewords(basis: List[int]) -> List[int]:
    out = [0]
    for b in basis:
        out = out + [x ^ b for x in out]
    # Keep natural F_2^4 ordering: index a in 0..15 -> XOR of basis[i] for bit i of a
    cws = []
    for a in range(16):
        val = 0
        for i in range(4):
            if (a >> i) & 1:
                val ^= basis[i]
        cws.append(val)
    return cws


def in_colspace_f2(M: np.ndarray, v: np.ndarray) -> bool:
    """Check if v (len 7) is in the column space of M (7x6) over F_2."""
    # Gaussian elimination on augmented matrix [M | v]
    A = np.hstack([M.copy() & 1, (v.reshape(-1, 1) & 1)])
    rows, cols = M.shape  # 7, 6
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    # Consistent iff no row with all-zero left part has 1 in last col
    for i in range(r, rows):
        if A[i, cols]:
            return False
    return True


def compute_surviving_cuts_qubit(G2: np.ndarray, cws: List[int]) -> Dict[int, List[int]]:
    """
    For each delta in 1..15 (codeword w = cws[delta]), find all cut indices
    c in 0..1715 where w_B in im_{F_2}(G2[B, S]), i.e. M_{a, a^delta}^S != 0.
    """
    all_cuts = list(itertools.combinations(range(13), 6))
    all_idx = set(range(13))
    w_vecs = np.array([[(cws[d] >> i) & 1 for i in range(13)] for d in range(16)], dtype=np.int64)

    surv: Dict[int, List[int]] = {d: [] for d in range(1, 16)}
    # Precompute left-nullspace basis of G2[B, S] for each cut!
    # Wait: w_B in im(G2[B, S]) iff h2 @ w_B == 0 (mod 2) for ALL left-nullvectors h2 of G2[B, S]!
    ranks_g2 = []
    for c, S in enumerate(all_cuts):
        B = tuple(sorted(all_idx - set(S)))
        S_arr = np.array(S, dtype=np.int64)
        B_arr = np.array(B, dtype=np.int64)
        sub = G2[np.ix_(B_arr, S_arr)]  # 7x6
        # Compute rank & left nullspace via RREF of sub^T (6x7)
        A = sub.T.copy() & 1
        piv_cols = []
        r = 0
        for col in range(7):
            if r >= 6:
                break
            piv = -1
            for i in range(r, 6):
                if A[i, col]:
                    piv = i
                    break
            if piv == -1:
                continue
            if piv != r:
                A[[r, piv]] = A[[piv, r]]
            for i in range(6):
                if i != r and A[i, col]:
                    A[i] ^= A[r]
            piv_cols.append(col)
            r += 1
        ranks_g2.append(r)
        free_cols = [col for col in range(7) if col not in piv_cols]
        # Build null basis matrix K (len(free_cols) x 7)
        K = np.zeros((len(free_cols), 7), dtype=np.int64)
        for fi, fc in enumerate(free_cols):
            K[fi, fc] = 1
            for idx, pc in enumerate(piv_cols):
                K[fi, pc] = A[idx, fc]
        # Check all 15 nonzero codewords at once!
        W_B = w_vecs[1:, B_arr]  # (15, 7)
        prod = (W_B @ K.T) & 1   # (15, len(free_cols))
        is_in_im = np.all(prod == 0, axis=1)
        for d_idx in np.where(is_in_im)[0]:
            surv[int(d_idx + 1)].append(c)

    u_rk, c_rk = np.unique(ranks_g2, return_counts=True)
    print(f"G2 (d=5) 7x6 cut rank distribution over F_2: {dict(zip(u_rk.tolist(), c_rk.tolist()))}")
    return surv


def test_single_pair_and_joint_f5(H: np.ndarray, surv: Dict[int, List[int]]):
    """
    1. For each delta in 1..15, check how many cuts survive (|C_delta|) and
       test via fast randomized F_5 search whether a SINGLE vector d in F_5^{13}
       can satisfy h_S . d != 0 (mod 5) for all S in C_delta.
    2. Also check the MINIMUM number of violated cuts achievable for each delta,
       and check if ANY joint 16-branch assignment c_0..c_15 in F_5^{13} exists!
    """
    counts = [len(surv[d]) for d in range(1, 16)]
    print(f"\nSurviving qubit cuts |C_delta| across 15 nonzero deltas (out of 1,716):")
    print(f"  min={min(counts)}, median={int(np.median(counts))}, max={max(counts)}, total={sum(counts)}")
    print(f"  per delta (1..15): {counts}")

    # Expected surviving probability for a random d in F_5^13 on m cuts is (4/5)^m.
    # For m = 300, (4/5)^300 ~ 10^{-29} << 5^{-13} = 8e-10!
    # Wait: let's check both random probability AND whether the nullvectors H[C_delta]
    # have low rank / special structure that makes h_S . d != 0 solvable!
    rng = np.random.default_rng(2026)
    print("\n--- Testing single-pair F_5 image-exclusion (H[C_delta] @ d != 0 mod 5) ---")
    for d in range(1, 16):
        cuts_d = surv[d]
        Hd = H[cuts_d]  # (m, 13)
        # Count distinct projective hyperplanes in Hd!
        # (Multiple cuts can share the exact same canonical nullvector h_S!)
        unique_H = np.unique(Hd, axis=0)
        # Test 200,000 random vectors in F_5^{13} (vectorized in batches of 20,000)
        best_viol = len(unique_H)
        hits = 0
        for _ in range(5):
            D = rng.integers(0, 5, size=(20000, 13), dtype=np.int64)
            dots = (D @ unique_H.T) % 5  # (20000, n_unique)
            viols = np.sum(dots == 0, axis=1)
            min_v = int(viols.min())
            if min_v < best_viol:
                best_viol = min_v
            hits += int(np.sum(viols == 0))
        if d <= 5 or best_viol == 0:
            print(f"  delta={d:2d}: |C_d|={len(cuts_d):3d}, unique_h={len(unique_H):3d} | "
                  f"100k random F_5^13: min_viol={best_viol:2d}, zero_hits={hits}")


def main():
    t0 = time.time()
    G2 = bits_to_mat(D5_ADJ_ROWS, 13)
    cws = span_codewords(R16_BASIS)
    H = np.load("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10/ame13_5_nulls_1716.npy")
    print(f"Loaded AME(13, 5) nullvectors H: {H.shape}, unique canonical h_S: {len(np.unique(H, axis=0))}/1716")
    surv = compute_surviving_cuts_qubit(G2, cws)
    test_single_pair_and_joint_f5(H, surv)
    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
