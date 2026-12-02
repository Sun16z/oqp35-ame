#!/usr/bin/env python3
"""
Exact 255-logical-Pauli 1,716-cut analysis of our 6-uniform rank-16
13-qubit stabilizer code [[13, 4, d]]_2 (from D5_ADJ_ROWS + R16_BASIS),
and exact F_5 shared-cancellation test on our verified AME(13, 5) skeleton!

Key check:
  1. Compute the exact stabilizer group S_bin (size 2^9 = 512, min weight >= 7)
     and its full normalizer N(S_bin) (size 2^17 = 131,072).
  2. For each of the 255 non-identity logical Paulis L in N(S_bin) / S_bin,
     compute the EXACT number of 6-qubit cuts S (out of 1,716) on which L
     has a representative supported entirely on S!
  3. Check if ANY logical Paulis have 0 surviving cuts (min weight >= 7),
     and check the exact min/max surviving cuts across all 255 logical Paulis!
  4. Test Kitamura-style / single-pair / grouped F_5 image-exclusion on
     our verified AME(13, 5) left-nullvectors H (1716 x 13)!
"""

from __future__ import annotations

import itertools
import time
from typing import List, Tuple

import numpy as np

D5_ADJ_ROWS = [378, 2441, 4744, 1191, 3169, 3609, 657, 1358, 5763, 6500, 4536, 4658, 3844]
R16_BASIS = [4419, 3788, 7644, 180]


def bits_to_mat(adj_rows: List[int], n: int = 13) -> np.ndarray:
    G = np.zeros((n, n), dtype=np.int64)
    for i, row in enumerate(adj_rows):
        for j in range(n):
            G[i, j] = (row >> j) & 1
    return G


def rref_f2(M: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    A = M.copy() & 1
    rows, cols = A.shape
    pivs = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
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
        pivs.append(c)
        r += 1
    return A[:r], pivs


def nullspace_f2(M: np.ndarray) -> np.ndarray:
    """Return basis of right nullspace {v : M @ v = 0 mod 2} as rows."""
    R, pivs = rref_f2(M)
    cols = M.shape[1]
    free = [c for c in range(cols) if c not in pivs]
    basis = np.zeros((len(free), cols), dtype=np.int64)
    for fi, fc in enumerate(free):
        basis[fi, fc] = 1
        for idx, pc in enumerate(pivs):
            basis[fi, pc] = R[idx, fc]
    return basis


def analyze_13_4_code():
    t0 = time.time()
    G2 = bits_to_mat(D5_ADJ_ROWS, 13)
    # The 13 graph-state stabilizer generators are [I_13 | G2] (in [X | Z] form).
    # Our R=16 linear CWS projector rho = (1/16) sum_{w in C_16} Z^w |G2><G2| Z^w
    # is stabilized by all graph-state stabilizers g(x) = (x, x @ G2) that COMMUTE
    # with Z^w for all w in R16_BASIS, i.e., x . w = 0 (mod 2) for all w in R16_BASIS!
    W_basis = np.array([[(b >> i) & 1 for i in range(13)] for b in R16_BASIS], dtype=np.int64)  # (4, 13)
    X_stab_gen = nullspace_f2(W_basis)  # (9, 13)
    assert X_stab_gen.shape == (9, 13)
    Z_stab_gen = (X_stab_gen @ G2) & 1  # (9, 13)
    S_gen = np.hstack([X_stab_gen, Z_stab_gen])  # (9, 26)

    # Verify S_gen is self-orthogonal and compute weight distribution of all 512 elements
    Omega = np.block([[np.zeros((13, 13), dtype=np.int64), np.eye(13, dtype=np.int64)],
                      [np.eye(13, dtype=np.int64), np.zeros((13, 13), dtype=np.int64)]])
    assert np.all(((S_gen @ Omega @ S_gen.T) & 1) == 0)

    # Compute N(S_bin) = {v in F_2^26 : S_gen @ Omega @ v^T = 0 mod 2} -> dimension 26 - 9 = 17!
    N_gen = nullspace_f2((S_gen @ Omega) & 1)  # (17, 26)
    assert N_gen.shape == (17, 26)

    # Extract 8 logical generators (extending S_gen to N_gen)
    # Build canonical symplectic basis for the 4 logical qubits!
    # First find 8 rows of N_gen independent modulo S_gen
    cur = S_gen.copy()
    log_raw = []
    for row in N_gen:
        test = np.vstack([cur, row])
        R, _ = rref_f2(test)
        if R.shape[0] > cur.shape[0]:
            cur = test
            log_raw.append(row)
    log_raw = np.array(log_raw, dtype=np.int64)  # (8, 26)
    assert log_raw.shape == (8, 26)

    # Gram-Schmidt symplectic orthogonalization of log_raw into 4 pairs (X_L0, Z_L0, ..., X_L3, Z_L3)
    rem = list(log_raw)
    X_L = []
    Z_L = []
    for _ in range(4):
        u = rem.pop(0)
        # Find partner v with u Omega v = 1
        p_idx = next(i for i, v in enumerate(rem) if int((u @ Omega @ v) & 1) == 1)
        v = rem.pop(p_idx)
        X_L.append(u)
        Z_L.append(v)
        # Orthogonalize remaining vectors against u and v
        new_rem = []
        for w in rem:
            a = int((w @ Omega @ v) & 1)
            b = int((w @ Omega @ u) & 1)
            w = (w ^ (a * u) ^ (b * v)) & 1
            new_rem.append(w)
        rem = new_rem
    L_gen = np.array(X_L + Z_L, dtype=np.int64)  # (8, 26): [X_L0..3, Z_L0..3]
    # Verify symplectic relations on L_gen
    J4 = np.block([[np.zeros((4, 4), dtype=np.int64), np.eye(4, dtype=np.int64)],
                   [np.eye(4, dtype=np.int64), np.zeros((4, 4), dtype=np.int64)]])
    assert np.array_equal((L_gen @ Omega @ L_gen.T) & 1, J4)

    # Now compute ALL 2^17 = 131,072 elements of N(S_bin), and filter those with weight <= 6!
    # Wait: even faster! For each of the 1,716 6-cuts S, the elements of N(S_bin)
    # supported on S are simply the kernel of restricting N_gen to the 7 complement qubits B!
    # Each cut S gives a 3-dimensional subspace of N(S_bin) (7 non-identity logical Paulis)!
    # Let's compute the EXACT 7 logical Paulis supported on EACH of the 1,716 cuts!
    full_basis = np.vstack([S_gen, L_gen])  # (17, 26): first 9 are S, last 8 are [X_L0..3, Z_L0..3]
    all_cuts = list(itertools.combinations(range(13), 6))
    all_idx = set(range(13))

    # Map each logical Pauli label l in 1..255 -> list of cut indices c in 0..1715
    pauli_cuts = {l: [] for l in range(1, 256)}
    cut_counts = []
    min_weights_per_pauli = {l: 13 for l in range(1, 256)}
    pow8 = (1 << np.arange(7, -1, -1, dtype=np.int64))

    for c, S in enumerate(all_cuts):
        B = sorted(all_idx - set(S))
        # Columns of full_basis corresponding to B (both X_B and Z_B -> 14 columns)
        cols_B = B + [b + 13 for b in B]
        M_B = full_basis[:, cols_B].T  # (14, 17)
        ker = nullspace_f2(M_B)  # (dim, 17)
        dim = ker.shape[0]
        # Generate all 2^dim - 1 nonzero linear combinations of ker
        coeffs = np.array(list(itertools.product([0, 1], repeat=dim)), dtype=np.int64)[1:]
        vecs17 = (coeffs @ ker) & 1  # (2^dim - 1, 17)
        # Logical part is last 8 bits!
        log_bits = vecs17[:, 9:]  # (2^dim - 1, 8)
        labels = log_bits @ pow8
        cut_counts.append(len(labels))
        # Also compute actual Pauli weights
        phys = (vecs17 @ full_basis) & 1
        wts = ((phys[:, :13] != 0) | (phys[:, 13:] != 0)).sum(axis=1)
        for lab, wt in zip(labels.tolist(), wts.tolist()):
            assert lab != 0, "Found stabilizer of weight <= 6!"
            pauli_cuts[lab].append(c)
            if wt < min_weights_per_pauli[lab]:
                min_weights_per_pauli[lab] = wt

    u_cc, c_cc = np.unique(cut_counts, return_counts=True)
    print(f"Elapsed: {time.time() - t0:.2f}s")
    print(f"Number of non-identity logical Paulis supported per 6-cut (across 1,716 cuts): {dict(zip(u_cc.tolist(), c_cc.tolist()))}")

    lens = [len(pauli_cuts[l]) for l in range(1, 256)]
    print(f"Surviving cuts per logical Pauli (255 total): min={min(lens)}, median={int(np.median(lens))}, max={max(lens)}")
    zero_cut_paulis = [l for l in range(1, 256) if len(pauli_cuts[l]) == 0]
    print(f"Logical Paulis with ZERO surviving 6-cuts (min weight >= 7): {len(zero_cut_paulis)}/255")

    u_mw, c_mw = np.unique(list(min_weights_per_pauli.values()), return_counts=True)
    print(f"Min Pauli weight across the 255 logical classes (capped at 13 if >6): {dict(zip(u_mw.tolist(), c_mw.tolist()))}")

    # Histogram of cut counts per logical Pauli
    u_l, c_l = np.unique(lens, return_counts=True)
    print(f"Cut-count distribution (num_cuts: count_of_logical_Paulis): {dict(zip(u_l.tolist()[:15], c_l.tolist()[:15]))}")

    # Check if there exists a 4-qubit commuting subgroup (15 non-identity diagonal Paulis Z_L)
    # vs off-diagonal Paulis! Wait: ANY 15-element maximal abelian subgroup of logical Paulis
    # can be mapped to the diagonal {Z^gamma} by a logical Clifford!
    # AND in our F_5 image-exclusion:
    # For a fixed logical basis {|e_a>}_{a in F_2^4}, each non-zero shift delta in F_2^4 \ {0}
    # has 16 logical Paulis {Z^gamma X^delta}.
    # If we use 16 distinct c_a in F_5^13, a single pair (a, b) with delta = a ^ b has
    # M_{a, b}^S != 0 iff AT LEAST ONE of the 16 Paulis {Z^gamma X^delta} is supported on S!
    # Let's check the UNION size |union_gamma C(Z^gamma X^delta)| vs single Pauli |C(L)|!
    union_sizes = []
    for delta in range(1, 16):
        u_set = set()
        for gamma in range(16):
            lab = (delta << 4) | gamma
            u_set.update(pauli_cuts[lab])
        union_sizes.append(len(u_set))
    print(f"\nUnion size |union_gamma C(Z^gamma X^delta)| for 15 shifts delta: min={min(union_sizes)}, max={max(union_sizes)}")

    # NOW TEST THE KEY F_5 QUESTION ON INDIVIDUAL LOGICAL PAULIS (size ~47 cuts!!):
    # For a single logical Pauli L with ~47 surviving cuts, how easily does a random
    # d in F_5^{13} satisfy h_S . d != 0 (mod 5) for all S in C(L)?
    H = np.load("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame13_10/ame13_5_nulls_1716.npy")
    rng = np.random.default_rng(42)
    sample_labs = sorted(range(1, 256), key=lambda l: len(pauli_cuts[l]))[:5]
    print("\n--- Testing single logical-Pauli F_5 image-exclusion (top-5 sparsest Paulis) ---")
    for lab in sample_labs:
        cuts_l = pauli_cuts[lab]
        if not cuts_l:
            print(f"  L={lab:3d}: 0 cuts (auto-cancelled!)")
            continue
        Hl = H[cuts_l]
        D = rng.integers(0, 5, size=(100000, 13), dtype=np.int64)
        viols = np.sum((D @ Hl.T) % 5 == 0, axis=1)
        print(f"  L={lab:3d}: |C(L)|={len(cuts_l):2d} | 100k random F_5^13: min_viol={int(viols.min())}, zero_hits={int(np.sum(viols == 0))}")


if __name__ == "__main__":
    analyze_13_4_code()
