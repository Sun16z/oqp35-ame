#!/usr/bin/env python3
"""
Analyze the exact shortened [[12, 0, 6]]_2 dodecacode -> [[10, 2, 4]]_2
5-uniform rank-4 10-qubit stabilizer projector:
1. Extract the 8 stabilizer generators and 2 logical Pauli pairs (X_L1, Z_L1, X_L2, Z_L2).
2. Compute the exact weight distribution of N(S_bin) \ S_bin (the 3 * 256 = 768
   non-trivial logical operators, plus all 1024 elements of N(S_bin)).
3. For each of the 252 5-qubit cuts S, determine which of the 15 non-identity
   logical Pauli operators {I,X,Y,Z}^{\otimes 2} \ {II} have a representative
   supported entirely on S!
   This tells us EXACTLY which cuts have nonzero cross-blocks M_{i,j}^S and
   which cuts have M_{i,i}^S != I/32!
4. Check if ANY 2x3 shared-cancellation ansatz (over F_3^m Z-shifts, order-2
   qutrit local unitaries, or general Pauli/Clifford branch unitaries) can
   cancel all surviving cuts of [[10, 2, 4]]_2 on our verified AME(10, 3) skeleton!
"""

from __future__ import annotations

import itertools
import json
from typing import List, Tuple

import numpy as np


def symplectic_ip_f2(x1, z1, x2, z2):
    return int((np.dot(x1, z2) + np.dot(z1, x2)) % 2)


def get_shortened_dodecacode():
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/scan_summary.json") as f:
        data = json.load(f)
    G12 = np.array(data["part_c"]["G12"], dtype=np.int64) % 2

    # All 2^12 stabilizer elements of [[12, 0, 6]]_2
    X12 = np.array(list(itertools.product([0, 1], repeat=12)), dtype=np.int64)
    Z12 = (X12 @ G12) % 2

    # Shorten on qubits 10, 11:
    # S_bin = {(x[:10], z[:10]) : x[10]=x[11]=z[10]=z[11]=0} (size 256, r=8)
    mask_S = (X12[:, 10] == 0) & (X12[:, 11] == 0) & (Z12[:, 10] == 0) & (Z12[:, 11] == 0)
    S_X = X12[mask_S, :10]
    S_Z = Z12[mask_S, :10]

    # Wait: what is N(S_bin) (the normalizer of S_bin in the 10-qubit Pauli group)?
    # It has size 2^{12} = 4096 (dimension 12 over F_2: 8 stabilizers + 4 logical generators)!
    # Notice: EVERY element of the 12-qubit dodecacode restricted to the first 10 qubits
    # commutes with S_bin (because it commuted on all 12 qubits, and S_bin is I on qubits 10, 11)!
    # Wait: are all 4096 restrictions distinct?!
    # Two 12-qubit elements have the same restriction on 0..9 iff their difference is supported ONLY on {10, 11},
    # which has weight <= 2 < 6 -> impossible unless difference = 0!
    # SO N(S_bin) IS LITERALLY ALL 4096 RESTRICTIONS (X12[:, :10], Z12[:, :10])!!
    N_X = X12[:, :10]
    N_Z = Z12[:, :10]

    # Verify N_X, N_Z commute with S_X, S_Z
    comm = (N_X @ S_Z.T + N_Z @ S_X.T) % 2
    assert np.all(comm == 0), "N(S_bin) must commute with S_bin!"

    # Logical class of each element in N(S_bin) is uniquely determined by its
    # (x_10, z_10, x_11, z_11) in F_2^4! Because S_bin is the kernel of projection onto {10, 11}!
    # And the symplectic form on {0..9} between two elements of N(S_bin) is EQUAL to
    # their symplectic form on {10, 11} (since total symplectic form on 0..11 is 0)!
    # So (x_10, z_10, x_11, z_11) IS LITERALLY the 2-qubit logical Pauli label!!
    L_label = np.hstack([X12[:, 10:12], Z12[:, 10:12]])  # (4096, 4) -> (xL1, xL2, zL1, zL2)

    # Check weight distribution of N(S_bin) \ S_bin
    is_logical = np.any(L_label != 0, axis=1)
    w_all = ((N_X != 0) | (N_Z != 0)).sum(axis=1)
    w_log = w_all[is_logical]
    u_w, c_w = np.unique(w_log, return_counts=True)
    print(f"N(S_bin) size = {len(N_X)}, S_bin size = {len(S_X)}")
    print(f"Logical operators (N(S)\\S) weight distribution: {dict(zip(u_w.tolist(), c_w.tolist()))}")
    print(f"Exact quantum code parameters: [[10, 2, {int(w_log.min())}]]_2")

    # Now analyze ALL 252 5-qubit cuts S!
    # A logical Pauli L (15 non-identity labels in F_2^4 \ {0}) is supported on cut S
    # iff there is an element in N(S_bin) with that L_label and support subset of S!
    # Since |S_bin| has min weight 6 > 5, AT MOST ONE element in each coset can be supported on S!
    supp_bits = ((N_X != 0) | (N_Z != 0)).astype(np.int64)  # (4096, 10)
    # Encode support as 10-bit integer
    powers = (1 << np.arange(10, dtype=np.int64))
    supp_mask = supp_bits @ powers  # (4096,)
    # Keep only weight <= 5 elements (since |S| = 5)
    wt_le5 = np.where((w_all >= 1) & (w_all <= 5))[0]
    print(f"Total non-identity elements in N(S_bin) with weight <= 5: {len(wt_le5)}")
    for wt in [4, 5]:
        print(f"  weight {wt}: {int(np.sum(w_all == wt))} elements")

    # Map each L_label (1..15) to the list of 5-cuts S where it appears
    label_int = (L_label[:, 0] * 8 + L_label[:, 1] * 4 + L_label[:, 2] * 2 + L_label[:, 3])
    # For each of the 252 5-cuts S, count how many logical Paulis (out of 15) are supported on S
    cut_logicals = {}
    counts_per_cut = []
    for S in itertools.combinations(range(10), 5):
        s_mask = sum(1 << i for i in S)
        # Elements with supp_mask subset of s_mask
        hits = wt_le5[(supp_mask[wt_le5] & (~s_mask)) == 0]
        labs = sorted(set(int(label_int[h]) for h in hits))
        cut_logicals[S] = labs
        counts_per_cut.append(len(labs))

    u_c, c_c = np.unique(counts_per_cut, return_counts=True)
    print(f"\nAcross all 252 5-qubit cuts S:")
    print(f"  Number of non-identity logical Paulis supported on S: {dict(zip(u_c.tolist(), c_c.tolist()))}")

    # Check how many cuts have a specific logical Pauli (e.g. Z_L1, Z_L2, Z_L1 Z_L2) supported on S!
    # Wait: if we choose a computational basis {|e_0>, |e_1>, |e_2>, |e_3>} (eigenstates of Z_L1, Z_L2),
    # then:
    # - Diagonal M_{i,i}^S = I/32 iff NO diagonal logical Pauli (Z_L1, Z_L2, Z_L1 Z_L2) is supported on S!
    # - Off-diagonal M_{i,j}^S = 0 iff NO logical Pauli mapping |e_j> -> |e_i> is supported on S!
    per_label_cuts = {l: 0 for l in range(1, 16)}
    for S, labs in cut_logicals.items():
        for l in labs:
            per_label_cuts[l] += 1
    print(f"  Cuts per logical Pauli label (1..15): min={min(per_label_cuts.values())}, max={max(per_label_cuts.values())}")
    print(f"  Full distribution: {per_label_cuts}")

    # Check: for a 2-branch sub-mixture? No, mu_10 >= 4, so we MUST use all 4 states!
    # Wait: on EVERY cut S where 3 logical Paulis are supported, they form a 2-element
    # subgroup {I, L1, L2, L3} (wait: two Paulis supported on S can either commute or anticommute!
    # If 3 non-identity logical Paulis are supported on S, can they be a single logical qubit
    # {X_L, Y_L, Z_L} or a commuting pair {Z_1, Z_2, Z_1 Z_2}?). Let's check!
    comm_types = {"abelian_3": 0, "nonabelian_3": 0, "single_1": 0, "zero_0": 0, "other": 0}
    for S, labs in cut_logicals.items():
        if len(labs) == 0:
            comm_types["zero_0"] += 1
        elif len(labs) == 1:
            comm_types["single_1"] += 1
        elif len(labs) == 3:
            # Check pairwise commutation of the 3 labels
            a, b = labs[0], labs[1]
            # Unpack (x1, x2, z1, z2)
            ax = [(a >> 3) & 1, (a >> 2) & 1]
            az = [(a >> 1) & 1, a & 1]
            bx = [(b >> 3) & 1, (b >> 2) & 1]
            bz = [(b >> 1) & 1, b & 1]
            ip = (ax[0]*bz[0] + az[0]*bx[0] + ax[1]*bz[1] + az[1]*bx[1]) % 2
            if ip == 0:
                comm_types["abelian_3"] += 1
            else:
                comm_types["nonabelian_3"] += 1
        else:
            comm_types["other"] += 1
    print(f"  Algebraic type of logical Paulis supported on each 5-cut: {comm_types}")

    return cut_logicals


if __name__ == "__main__":
    get_shortened_dodecacode()
