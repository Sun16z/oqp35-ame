#!/usr/bin/env python3
"""
Construct and rigorously verify an exact AME(13, 5) ([[13, 0, 7]]_5)
stabilizer graph state skeleton over F_5, and precompute all 1,716
exact left-nullvectors h_S in F_5^{13} (supp(h_S) subset B = S^c,
h_{S,B} @ Gamma_{B,S} = 0 mod 5) for 2x5 shared cancellation on AME(13, 10).
"""

from __future__ import annotations

import itertools
import json
import os
import time
from typing import List, Tuple

import numpy as np

INV5 = [0, 1, 3, 2, 4]  # multiplicative inverses mod 5


def rank_and_left_null_mod5(M: np.ndarray) -> Tuple[int, np.ndarray | None]:
    """
    M has shape (7, 6) over F_5.
    Compute rank(M) over F_5; if rank == 6, also return the unique (up to scalar)
    nonzero left-nullvector h in F_5^7 such that h @ M = 0 (mod 5).
    We compute right-nullspace of M^T (shape 6x7) via RREF over F_5!
    """
    A = (M.T.copy() % 5).astype(np.int64)  # shape (6, 7)
    rows, cols = A.shape
    piv_cols = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i, c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv_p = INV5[int(A[r, c])]
        A[r] = (A[r] * inv_p) % 5
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % 5
        piv_cols.append(c)
        r += 1

    if r < 6:
        return r, None

    # Exactly one free column in 0..6
    free_col = next(c for c in range(7) if c not in piv_cols)
    h = np.zeros(7, dtype=np.int64)
    h[free_col] = 1
    for idx, pc in enumerate(piv_cols):
        h[pc] = (-A[idx, free_col]) % 5
    # Canonicalize: make first nonzero entry 1
    first_nz = int(np.argmax(h != 0))
    h = (h * INV5[int(h[first_nz])]) % 5
    return 6, h


def get_z13_cut_orbits() -> List[Tuple[int, ...]]:
    """
    Return the 132 Z_13-orbit representatives of 6-subsets of {0..12}.
    Since 13 is prime, every 6-subset has orbit size 13 (1716 / 13 = 132).
    """
    seen = set()
    reps = []
    for S in itertools.combinations(range(13), 6):
        if S in seen:
            continue
        reps.append(S)
        for shift in range(13):
            seen.add(tuple(sorted((x + shift) % 13 for x in S)))
    assert len(reps) == 132
    return reps


def search_circulant_ame13_5(max_hits: int = 10) -> List[np.ndarray]:
    """
    Search symmetric Z_13-circulant 13x13 matrices over F_5 (zero diagonal).
    First row: c_0=0, c_k = c_{13-k} for k=1..6 -> 5^6 = 15,625 candidates.
    Using Z_13 symmetry, only 132 orbit cuts need to be checked!
    Further, we can break on the VERY FIRST singular cut (99% fail on cut 0..5).
    """
    reps = get_z13_cut_orbits()
    all_idx = set(range(13))
    rep_pairs = [(np.array(S, dtype=np.int64), np.array(sorted(all_idx - set(S)), dtype=np.int64))
                 for S in reps]

    hits = []
    checked = 0
    for c1 in range(1, 5):  # fix c1 != 0 or allow 0? Actually test all, skip scaling c -> 2c
        pass

    # To avoid trivial scalar duplicates Gamma and 2*Gamma, fix first nonzero c_k == 1
    for vec in itertools.product(range(5), repeat=6):
        if not any(vec):
            continue
        first_nz = next(x for x in vec if x != 0)
        if first_nz != 1:
            continue
        checked += 1
        row0 = [0, vec[0], vec[1], vec[2], vec[3], vec[4], vec[5],
                vec[5], vec[4], vec[3], vec[2], vec[1], vec[0]]
        G = np.zeros((13, 13), dtype=np.int64)
        for i in range(13):
            for j in range(13):
                G[i, j] = row0[(j - i) % 13]
        ok = True
        for S_arr, B_arr in rep_pairs:
            sub = G[np.ix_(B_arr, S_arr)]
            rk, _ = rank_and_left_null_mod5(sub)
            if rk < 6:
                ok = False
                break
        if ok:
            hits.append(G)
            if len(hits) >= max_hits:
                break
    print(f"Checked {checked} projective Z_13-circulant graphs over F_5 -> {len(hits)} hits (cap={max_hits})")
    return hits


def verify_all_1716_and_extract_nulls(Gamma: np.ndarray) -> Tuple[bool, np.ndarray]:
    """
    Verify ALL 1,716 6-subsets S of {0..12} explicitly (no symmetry shortcut)
    and return H of shape (1716, 13) where H[c] is the canonical left-nullvector
    supported on B = S^c satisfying H[c, B] @ Gamma[B, S] == 0 (mod 5).
    """
    all_idx = set(range(13))
    H = np.zeros((1716, 13), dtype=np.int64)
    for c, S in enumerate(itertools.combinations(range(13), 6)):
        B = tuple(sorted(all_idx - set(S)))
        S_arr = np.array(S, dtype=np.int64)
        B_arr = np.array(B, dtype=np.int64)
        sub = Gamma[np.ix_(B_arr, S_arr)]
        rk, h_B = rank_and_left_null_mod5(sub)
        if rk < 6 or h_B is None:
            return False, H
        # Explicit verification: h_B @ Gamma[B, S] == 0 mod 5
        assert np.all(((h_B @ sub) % 5) == 0)
        assert np.any(h_B != 0)
        H[c, B_arr] = h_B
    return True, H


def main() -> None:
    t0 = time.time()
    print("=== Searching exact AME(13, 5) ([[13, 0, 7]]_5) Z_13-circulant graph states ===")
    hits = search_circulant_ame13_5(max_hits=5)
    if not hits:
        print("No Z_13-circulant AME(13, 5) found!")
        return

    Gamma = hits[0]
    ok, H = verify_all_1716_and_extract_nulls(Gamma)
    print(f"\nFirst verified AME(13, 5) skeleton (first row = {Gamma[0].tolist()}):")
    print(f"  All 1,716 cuts exact rank 6 over F_5: {ok}")
    print(f"  Extracted 1,716 canonical left-nullvectors H: shape={H.shape}")
    # Check weight distribution of left-nullvectors h_S!
    weights = np.sum(H != 0, axis=1)
    u_w, c_w = np.unique(weights, return_counts=True)
    print(f"  Left-nullvector Hamming weight distribution: {dict(zip(u_w.tolist(), c_w.tolist()))}")

    os.makedirs("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10", exist_ok=True)
    out_json = "/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10/ame13_5_skeletons.json"
    with open(out_json, "w") as f:
        json.dump({"circulant_hits": [g.tolist() for g in hits]}, f, indent=2)
    np.save("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10/ame13_5_nulls_1716.npy", H)
    print(f"Saved {len(hits)} verified AME(13, 5) skeletons + 1,716 nullvectors in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
