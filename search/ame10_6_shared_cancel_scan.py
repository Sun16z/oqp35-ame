#!/usr/bin/env python3
"""
Exact discrete scan for 2x3 Shared-Cancellation on the verified circulant
AME(10, 3) graph state skeleton Gamma:

Part A: Exhaustive scan of all 3^10 - 1 = 59,048 Z-shift vectors v in F_3^10
        to find the maximum number of 5-cuts (out of 252) killed by the
        3-branch cyclic phase cancellation condition:
            v_S . (Gamma_{B,S}^{-1} v_B^T) != 0 (mod 3).
        Also inspect the exact structure of the remaining uncancelled cuts!

Part B: Check 2-branch / 2^m-branch order-2 qutrit local unitaries on |G>:
        Specifically local charge-conjugation C|x> = |-x mod 3> and local
        diagonal phase flips, checking whether T_{0,1}^S is Hermitian/anti-Hermitian
        or whether multi-branch sums sum_a (-1)^{chi(a)} T_{a, a^d}^S vanish.

Part C: Search for 5-uniform 10-qubit stabilizer projectors of minimal rank
        K = 2^{10-r} (r = 8 -> K=4, r = 7 -> K=8, r = 6 -> K=16), i.e.
        commuting 10-qubit Pauli groups of size 2^r with minimum weight >= 6
        (using cyclic/dihedral/structured binary symplectic search).
"""

from __future__ import annotations

import itertools
import json
import time
from typing import List, Tuple

import numpy as np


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


def scan_z_shift_3branch_cancellation(Gamma: np.ndarray) -> dict:
    """
    For each of the 126 complementary cut pairs (S, B), precompute the 10x10
    symmetric quadratic form matrix M_S over F_3 such that:
        v_S . (v_B @ Gamma_{S,B}^{-1})  (mod 3)
    Note: (v_B @ Gamma_{S,B}^{-1}) . v_S = v_B @ Gamma_{S,B}^{-1} @ v_S^T.
    Check symmetry between S and B:
        v_S @ Gamma_{B,S}^{-1} @ v_B^T = v_S @ (Gamma_{S,B}^T)^{-1} @ v_B^T
        = (v_B @ Gamma_{S,B}^{-1} @ v_S^T)^T = SAME scalar!
    So the condition depends ONLY on the unordered bipartition {S, B} (126 cuts)!
    """
    t0 = time.time()
    all_idx = set(range(10))
    # Only need 126 unordered bipartitions (fix 0 in S)
    cuts_126 = []
    # For each cut, store (S_idx, B_idx, G_SB_inv)
    G_invs = []
    for S_rest in itertools.combinations(range(1, 10), 4):
        S = (0,) + S_rest
        B = tuple(sorted(all_idx - set(S)))
        G_SB = Gamma[np.ix_(S, B)]
        G_invs.append((np.array(S), np.array(B), inv_mod3(G_SB)))
        cuts_126.append(S)

    # Generate all 3^10 - 1 nonzero vectors in F_3^10, up to sign (v and 2v give
    # identical quadratic form value since (2)^2 = 1 mod 3!) -> 29,524 vectors!
    grid = np.array(list(itertools.product([0, 1, 2], repeat=10)), dtype=np.int64)
    # Keep canonical nonzero representatives (first nonzero entry == 1)
    first_nz = np.argmax(grid != 0, axis=1)
    is_canon = (grid.any(axis=1)) & (grid[np.arange(len(grid)), first_nz] == 1)
    V = grid[is_canon]  # (29524, 10)

    # Evaluate quadratic form for all 29,524 vectors across all 126 bipartitions
    # kills[i, c] = 1 iff V[i, B] @ G_SB_inv @ V[i, S]^T != 0 (mod 3)
    kills = np.zeros((len(V), 126), dtype=np.uint8)
    for c, (S_arr, B_arr, Ginv) in enumerate(G_invs):
        VS = V[:, S_arr]  # (N, 5)
        VB = V[:, B_arr]  # (N, 5)
        tmp = (VB @ Ginv) % 3  # (N, 5)
        vals = np.sum(tmp * VS, axis=1) % 3
        kills[:, c] = (vals != 0).astype(np.uint8)

    kill_counts = kills.sum(axis=1)  # out of 126 bipartitions (x2 for 252 cuts)
    max_k = int(kill_counts.max())
    best_indices = np.where(kill_counts == max_k)[0]
    best_v = V[best_indices[0]]
    surviving_126 = [cuts_126[c] for c in range(126) if kills[best_indices[0], c] == 0]

    # Also check distribution of kill counts
    unique_k, counts_k = np.unique(kill_counts, return_counts=True)
    top5 = list(zip(unique_k[-5:].tolist(), counts_k[-5:].tolist()))

    print(f"=== Part A: Exhaustive 3-branch Z-shift cancellation (all 29,524 projective v in F_3^10) ===")
    print(f"Elapsed: {time.time() - t0:.2f}s")
    print(f"Max bipartitions killed by a single v: {max_k}/126 ({2*max_k}/252 cuts)")
    print(f"Number of projective v achieving max ({max_k}/126): {len(best_indices)}")
    print(f"Top-5 kill count histogram (bipartitions_killed, num_projective_v): {top5}")
    print(f"Sample best v: {best_v.tolist()}")
    print(f"Number of surviving (uncancelled) bipartitions: {len(surviving_126)}/126 ({2*len(surviving_126)}/252 cuts)")
    print(f"First 10 surviving bipartitions: {surviving_126[:10]}")

    # Check if TWO independent shifts (v1, v2) spanning F_3^2 (9 branches!) can cover all 126 bipartitions
    # Wait: for 9 branches indexed by (t1, t2) in F_3^2 with c_{t1,t2} = t1*v1 + t2*v2,
    # a shift (d1, d2) in F_3^2 \ {0} has delta = d1*v1 + d2*v2, and the sum over (t1,t2) of
    # omega^{(t1*v1_S + t2*v2_S) . Delta_S(delta_B)} vanishes iff EITHER
    # v1_S . Delta_S(delta_B) != 0 OR v2_S . Delta_S(delta_B) != 0 (mod 3)!
    # That is a HUGE advantage of 9 branches (F_3^2): for EACH nonzero shift delta,
    # TWO linear forms must BOTH vanish for it to survive!
    # Let's check the bilinear form B_c(u, w) = u_S @ G_{B,S}^{-1} @ w_B^T (mod 3)!
    # Note: for u=v1, w=v2, we check if there exists a 2D subspace <v1, v2> in F_3^10
    # such that for EVERY cut c in 0..125 and EVERY nonzero delta in <v1, v2>,
    # the linear functional u -> B_c(u, delta) is NONZERO on <v1, v2>!
    # Equivalently, the 2x2 matrix [[B_c(v1,v1), B_c(v1,v2)], [B_c(v2,v1), B_c(v2,v2)]]
    # has NO nonzero right-nullvector, i.e. its determinant != 0 (mod 3) for ALL 126 cuts!!
    print("\n--- Testing 9-branch F_3^2 subspace <v1, v2> (2x2 bilinear nondegeneracy on all 126 cuts) ---")
    # Test top best_v paired with random / high-kill v2
    best_pair_killed = 0
    best_pair = None
    # Precompute bilinear matrices on top 500 high-kill vectors
    top_pool_idx = np.argsort(-kill_counts)[:400]
    pool_V = V[top_pool_idx]
    # Actually let's test v1 = best_v against ALL 29,524 v2!
    v1 = best_v
    # Precompute for each cut c:
    # a11[c] = B_c(v1, v1)
    # row1[c] = v1_S @ G_{B,S}^{-1}  (length 5, dotted with v2_B gives B_c(v1, v2))
    # col1[c] = G_{S,B}^{-1} @ v1_B  (length 5, dotted with v2_S gives B_c(v2, v1))
    det_nz = np.zeros(len(V), dtype=np.int32)
    for c, (S_arr, B_arr, Ginv) in enumerate(G_invs):
        v1S = v1[S_arr]
        v1B = v1[B_arr]
        # B_c(u, w) = (w_B @ Ginv) @ u_S^T
        # So B_c(v1, v1) = (v1B @ Ginv) @ v1S
        a11 = int(((v1B @ Ginv) % 3 @ v1S) % 3)
        # B_c(v1, v2) = (v2B @ Ginv) @ v1S = v2B @ (Ginv @ v1S)
        vec_for_v2B = (Ginv @ v1S) % 3
        # B_c(v2, v1) = (v1B @ Ginv) @ v2S
        vec_for_v2S = (v1B @ Ginv) % 3

        VS = V[:, S_arr]
        VB = V[:, B_arr]
        a12 = (VB @ vec_for_v2B) % 3
        a21 = (VS @ vec_for_v2S) % 3
        a22 = np.sum(((VB @ Ginv) % 3) * VS, axis=1) % 3
        det2 = (a11 * a22 - a12 * a21) % 3
        det_nz += (det2 != 0).astype(np.int32)

    max_det_nz = int(det_nz.max())
    idx2 = int(np.argmax(det_nz))
    print(f"With v1={v1.tolist()}, best v2={V[idx2].tolist()}:")
    print(f"  2x2 bilinear form nondegenerate on {max_det_nz}/126 bipartitions ({2*max_det_nz}/252 cuts)!")

    return {
        "max_1d_bipartitions": max_k,
        "best_v1": v1.tolist(),
        "surviving_126": [list(s) for s in surviving_126],
        "max_2d_bipartitions": max_det_nz,
        "best_v2": V[idx2].tolist(),
    }


def check_10qubit_stabilizer_projectors():
    """
    Check the minimum rank K = 2^{10-r} of a 5-uniform 10-qubit stabilizer projector,
    i.e. a commuting 10-qubit Pauli subgroup S_bin of dimension r with min Pauli weight >= 6.
    First test structured circulant/bordered/double-circulant 10-qubit graph states
    and subcodes of known [[10, k, d]]_2 codes (e.g. from F_4 self-orthogonal codes).
    """
    print("\n=== Part C: 10-qubit 5-uniform stabilizer projectors (min Pauli weight >= 6) ===")
    # A 10-qubit graph state has 10 commuting generators X_i prod_{j in N(i)} Z_j.
    # A subcode of dimension r has r linear combinations of these 10 generators
    # (or general commuting Pauli generators).
    # First check: what is the max min-weight of ANY 10-qubit circulant graph state's
    # full stabilizer group (r=10), and can we pick an r=8 (K=4) or r=7 (K=8) subgroup
    # of minimum weight >= 6?
    # Note: Over F_4 = {0, 1, w, w^2}, a 10-qubit commuting Pauli subgroup of size 2^r
    # with min weight >= 6 is an additive self-orthogonal (10, 2^r, >=6)_4 code!
    # Wait: the dodecacode is [[12, 0, 6]]_2 (an additive self-dual (12, 2^12, 6)_4 code)!
    # SHORTENING the dodecacode by 2 qubits gives an additive self-orthogonal
    # (10, 2^8, >=6)_4 code!!
    # WAIT A SECOND!! CHECK THAT!!
    # Take the [[12, 0, 6]]_2 dodecacode (12-qubit AME(12,2)? No! Dodecacode is [[11, 1, 5]]_2
    # or [[12, 0, 6]]_2! Wait: [[12, 0, 6]]_2 IS the famous 12-qubit dodecacode with distance 6!!
    # Shortening a (12, 2^12, 6)_4 self-dual code on 2 coordinates (restricting to codewords
    # that are I on qubits 10 and 11 — 4 linear constraints over F_2!) gives a
    # COMMUTING 10-qubit Pauli subgroup of dimension r >= 12 - 4 = 8 (size 2^8 = 256,
    # RANK K = 2^{10-8} = 4!!) whose EVERY non-identity element has weight >= 6!!
    print("Constructing the [[12, 0, 6]]_2 dodecacode and shortening by 2 qubits -> r=8 (K=4)!")

    # The [[12, 0, 6]]_2 dodecacode is a 12-vertex graph state!
    # Specifically, the bordered circulant graph on 1 + 11 vertices (Paley / QR_11 graph!)
    # Wait: let's check the 12-vertex Paley / QR_11 bordered circulant graph!
    # Quadratic residues mod 11: {1, 3, 4, 5, 9} -> symmetric? No, -1 = 10 is NOT a QR mod 11.
    # Wait: the dodecacode graph is the 12-vertex icosahedron? No, let's search all
    # 1+Z_11 bordered circulant (only 2^5 = 32 graphs!) and Z_12 circulant (2^6 = 64 graphs)
    # and 6+6 double circulant graphs for distance 6 on 12 qubits!
    found_12 = None
    # Check 1 + Z_11 bordered circulant: row11 has c_0=0, c_k = c_{11-k} for k=1..5 (32 graphs)
    for bits in itertools.product([0, 1], repeat=5):
        row11 = [0, bits[0], bits[1], bits[2], bits[3], bits[4],
                 bits[4], bits[3], bits[2], bits[1], bits[0]]
        G12 = np.zeros((12, 12), dtype=np.int64)
        G12[0, 1:] = 1
        G12[1:, 0] = 1
        for i in range(11):
            for j in range(11):
                G12[i + 1, j + 1] = row11[(j - i) % 11]
        # Check min Pauli weight over all 2^12 - 1 = 4095 nonzero words!
        X = np.array(list(itertools.product([0, 1], repeat=12)), dtype=np.int64)[1:]
        Z = (X @ G12) % 2
        w = ((X != 0) | (Z != 0)).sum(axis=1)
        if int(w.min()) >= 6:
            found_12 = ("bordered_Z11", G12, int(w.min()))
            break

    if found_12 is None:
        # Check Z_12 circulant (64 graphs)
        for bits in itertools.product([0, 1], repeat=6):
            row12 = [0, bits[0], bits[1], bits[2], bits[3], bits[4], bits[5],
                     bits[4], bits[3], bits[2], bits[1], bits[0]]
            G12 = np.zeros((12, 12), dtype=np.int64)
            for i in range(12):
                for j in range(12):
                    G12[i, j] = row12[(j - i) % 12]
            X = np.array(list(itertools.product([0, 1], repeat=12)), dtype=np.int64)[1:]
            Z = (X @ G12) % 2
            w = ((X != 0) | (Z != 0)).sum(axis=1)
            if int(w.min()) >= 6:
                found_12 = ("circulant_Z12", G12, int(w.min()))
                break

    if found_12 is not None:
        name, G12, minw = found_12
        print(f"FOUND [[12, 0, {minw}]]_2 dodecacode graph ({name})!")
        # Shorten on qubits 10, 11: keep all (x, z) with x_10=x_11=z_10=z_11=0!
        X_all = np.array(list(itertools.product([0, 1], repeat=12)), dtype=np.int64)
        Z_all = (X_all @ G12) % 2
        mask = (X_all[:, 10] == 0) & (X_all[:, 11] == 0) & (Z_all[:, 10] == 0) & (Z_all[:, 11] == 0)
        X10 = X_all[mask, :10]
        Z10 = Z_all[mask, :10]
        n_elem = len(X10)
        r = int(round(np.log2(n_elem)))
        K = 2 ** (10 - r)
        nz = np.arange(1, n_elem)
        w10 = ((X10[nz] != 0) | (Z10[nz] != 0)).sum(axis=1)
        print(f"Shortened to 10 qubits: |S_bin| = {n_elem} (r = {r}), rank K = {K}!")
        print(f"Exact min Pauli weight on 10 qubits: {int(w10.min())} (5-uniform iff >= 6: {int(w10.min()) >= 6})")
        # Weight distribution!
        u_w, c_w = np.unique(w10, return_counts=True)
        print(f"Weight distribution of S_bin: {dict(zip(u_w.tolist(), c_w.tolist()))}")
        return {"r": r, "K": K, "min_weight": int(w10.min()), "G12": G12.tolist()}
    else:
        print("Did not find [[12, 0, 6]]_2 in bordered_Z11 or circulant_Z12.")
        return {}


def main():
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/ame10_3_skeletons.json") as f:
        data = json.load(f)
    Gamma = np.array(data["circulant_Z10"], dtype=np.int64) % 3
    res_a = scan_z_shift_3branch_cancellation(Gamma)
    res_c = check_10qubit_stabilizer_projectors()
    out = {"part_a": res_a, "part_c": res_c}
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/scan_summary.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
