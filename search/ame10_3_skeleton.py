#!/usr/bin/env python3
"""
Construct and rigorously verify an exact AME(10, 3) ([[10, 0, 6]]_3)
stabilizer graph state skeleton over F_3.

A qutrit graph state |G> with symmetric adjacency matrix Gamma in F_3^{10x10}
(zero diagonal) is AME(10, 3) iff for every 5-subset S of {0,...,9},
the 5x5 submatrix Gamma[S, S^c] is invertible over F_3 (rank 5, det != 0 mod 3).
Equivalently, the stabilizer generator matrix [I_10 | Gamma] over F_3 has
symplectic distance 6 (no nonzero linear combination of rows has symplectic weight <= 5).
"""

from __future__ import annotations

import itertools
import json
import os
import time
from typing import List, Tuple

import numpy as np


def det_mod3(M: np.ndarray) -> int:
    """Exact determinant of an n x n matrix over F_3 via Gaussian elimination."""
    A = (M.copy() % 3).astype(np.int64)
    n = A.shape[0]
    det = 1
    for col in range(n):
        pivot = -1
        for row in range(col, n):
            if A[row, col] % 3 != 0:
                pivot = row
                break
        if pivot == -1:
            return 0
        if pivot != col:
            A[[col, pivot]] = A[[pivot, col]]
            det = (-det) % 3
        piv_val = int(A[col, col] % 3)
        det = (det * piv_val) % 3
        # In F_3, inv(1)=1, inv(2)=2
        inv_p = piv_val
        for row in range(col + 1, n):
            factor = (A[row, col] * inv_p) % 3
            if factor:
                A[row, col:] = (A[row, col:] - factor * A[col, col:]) % 3
    return int(det % 3)


def verify_ame10_3_graph(Gamma: np.ndarray) -> Tuple[bool, int, List[Tuple[int, ...]]]:
    """
    Verify that Gamma in F_3^{10x10} is symmetric, zero-diagonal, and every
    5x5 off-diagonal submatrix Gamma[S, S^c] has det != 0 (mod 3).
    Note: Gamma[S^c, S] = Gamma[S, S^c]^T, so checking all 252 5-subsets
    checks every cut explicitly.
    """
    Gamma = np.asarray(Gamma, dtype=np.int64) % 3
    assert Gamma.shape == (10, 10)
    assert np.array_equal(Gamma, Gamma.T), "Gamma is not symmetric"
    assert np.all(np.diag(Gamma) == 0), "Gamma diagonal is not zero"

    bad_cuts: List[Tuple[int, ...]] = []
    all_idx = set(range(10))
    for S in itertools.combinations(range(10), 5):
        Sc = tuple(sorted(all_idx - set(S)))
        sub = Gamma[np.ix_(S, Sc)]
        if det_mod3(sub) == 0:
            bad_cuts.append(S)
    return (len(bad_cuts) == 0, 252 - len(bad_cuts), bad_cuts)


def verify_symplectic_distance6(Gamma: np.ndarray) -> Tuple[bool, int]:
    """
    Exhaustively check all 3^10 - 1 = 59048 nonzero stabilizer words
    (x, z) = (c, c @ Gamma mod 3) for c in F_3^10 \ {0}.
    The symplectic weight of (x, z) is |{i : x_i != 0 or z_i != 0}|.
    An AME(10, 3) graph state has minimum weight exactly 6.
    """
    Gamma = np.asarray(Gamma, dtype=np.int64) % 3
    # Generate all 3^10 vectors in F_3^10
    grid = np.array(list(itertools.product([0, 1, 2], repeat=10)), dtype=np.int64)
    grid = grid[1:]  # exclude 0
    Z = (grid @ Gamma) % 3
    supp = (grid != 0) | (Z != 0)
    weights = supp.sum(axis=1)
    min_w = int(weights.min())
    return (min_w == 6, min_w)


def search_circulant_ame10_3() -> List[np.ndarray]:
    """
    Exhaustively search all symmetric circulant 10x10 matrices over F_3 with
    zero diagonal. First row has c_0=0, c_1=c_9, c_2=c_8, c_3=c_7, c_4=c_6, c_5.
    Only 3^5 = 243 candidates!
    """
    hits = []
    for c1, c2, c3, c4, c5 in itertools.product([0, 1, 2], repeat=5):
        row0 = [0, c1, c2, c3, c4, c5, c4, c3, c2, c1]
        G = np.zeros((10, 10), dtype=np.int64)
        for i in range(10):
            for j in range(10):
                G[i, j] = row0[(j - i) % 10]
        ok, good, _ = verify_ame10_3_graph(G)
        if ok:
            hits.append(G)
    return hits


def search_bordered_circulant_ame10_3() -> List[np.ndarray]:
    """
    Search symmetric bordered-circulant 10x10 matrices over F_3:
    vertex 0 connected with uniform weight b in {1, 2} to vertices 1..9,
    and vertices 1..9 form a symmetric circulant graph over Z_9 (4 free params).
    Only 2 * 3^4 = 162 candidates!
    """
    hits = []
    for b in [1, 2]:
        for c1, c2, c3, c4 in itertools.product([0, 1, 2], repeat=4):
            row9 = [0, c1, c2, c3, c4, c4, c3, c2, c1]
            G = np.zeros((10, 10), dtype=np.int64)
            for i in range(1, 10):
                G[0, i] = b
                G[i, 0] = b
            for i in range(9):
                for j in range(9):
                    G[i + 1, j + 1] = row9[(j - i) % 9]
            ok, good, _ = verify_ame10_3_graph(G)
            if ok:
                hits.append(G)
    return hits


def search_double_circulant_ame10_3() -> List[np.ndarray]:
    """
    Search symmetric 2-block circulant (5+5) matrices over F_3:
    Gamma = [[A, B], [B^T, C]] where A, C are symmetric circulant 5x5 (zero diag)
    and B is circulant 5x5.
    A has 2 params, C has 2 params (try C = A or C = 2A first), B has 5 params.
    """
    hits = []
    # Quick structured family: C = A or C = -A (2*A mod 3)
    for sign_c in [1, 2]:
        for a1, a2 in itertools.product([0, 1, 2], repeat=2):
            A = np.zeros((5, 5), dtype=np.int64)
            ra = [0, a1, a2, a2, a1]
            for i in range(5):
                for j in range(5):
                    A[i, j] = ra[(j - i) % 5]
            C = (sign_c * A) % 3
            for bvec in itertools.product([0, 1, 2], repeat=5):
                if bvec[0] == 0 and all(x == 0 for x in bvec):
                    continue
                B = np.zeros((5, 5), dtype=np.int64)
                for i in range(5):
                    for j in range(5):
                        B[i, j] = bvec[(j - i) % 5]
                # Fast pre-check: B itself is the (0..4 | 5..9) cut!
                if det_mod3(B) == 0:
                    continue
                G = np.block([[A, B], [B.T, C]]) % 3
                ok, _, _ = verify_ame10_3_graph(G)
                if ok:
                    hits.append(G)
                    if len(hits) >= 10:
                        return hits
    return hits


def construct_from_hermitian_self_dual_f9() -> np.ndarray | None:
    """
    Construct the canonical [[10, 0, 6]]_3 stabilizer code from the Hermitian
    self-dual [10, 5, 6]_9 code (extended quadratic residue / generalized RS
    over F_9) and convert via local Clifford (symplectic reduction) to a
    graph state [I_10 | Gamma] over F_3.
    """
    # F_9 = F_3[i] with i^2 = -1 = 2 (mod 3).
    # Represent a + b*i as (a, b) in F_3^2.
    # Hermitian conjugate: (a + b*i)^3 = a - b*i.
    def f9_mul(x, y):
        a, b = x
        c, d = y
        return ((a * c - b * d) % 3, (a * d + b * c) % 3)

    def f9_add(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def f9_conj(x):
        return (x[0] % 3, (-x[1]) % 3)

    def f9_pow(x, e):
        res = (1, 0)
        for _ in range(e):
            res = f9_mul(res, x)
        return res

    elems = [(a, b) for a in range(3) for b in range(3)]  # 9 elements of F_9

    # Extended GRS [10, 5, 6]_9: need weights w_0..w_8, w_inf in F_3^* = {1, 2}
    # (since v_j^4 in {1, 2}) such that sum_{j=0}^8 w_j x_j^{a + 3b} + w_inf * delta_{a,4}*delta_{b,4} = 0
    # Wait: (a,b) in {0..4}^2 has 25 pairs; a+3b in 0..16.
    # Actually let's check if ANY w in {1,2}^10 satisfies all Hermitian inner products!
    # Wait: x^8 = 1 for all nonzero x in F_9, 0^8 = 0.
    # For a=0, b=0: sum_{j=0}^8 w_j = 0 mod 3.
    # Let's test all 2^10 = 1024 weight vectors w in {1, 2}^10!
    # Wait: for w_j = v_j^4, every element of F_3^* is a 4th power in F_9^*?
    # Let's check: (1,0)^4 = (1,0), (1,1)^2 = (0,2), (1,1)^4 = (2,0) = 2! YES!
    # Every w in {1, 2} has a 4th root v in F_9^*: w=1 -> v=(1,0), w=2 -> v=(1,1).
    v_for_w = {1: (1, 0), 2: (1, 1)}
    # Precompute M_{ab, j} = x_j^a * (x_j^3)^b for j=0..8, and delta_{a,4}delta_{b,4} for j=9
    # Wait: we need Hermitian inner product of rows a, b to vanish for 0 <= a <= b <= 4.
    pairs = [(a, b) for a in range(5) for b in range(a, 5)]
    for w_bits in itertools.product([1, 2], repeat=10):
        ok = True
        for a, b in pairs:
            acc = (0, 0)
            for j in range(9):
                x = elems[j]
                term = f9_mul(f9_pow(x, a), f9_conj(f9_pow(x, b)))
                term = ((w_bits[j] * term[0]) % 3, (w_bits[j] * term[1]) % 3)
                acc = f9_add(acc, term)
            if a == 4 and b == 4:
                acc = f9_add(acc, (w_bits[9], 0))
            if acc != (0, 0):
                ok = False
                break
        if ok:
            # Build 10x20 F_3 symplectic matrix [X | Z] from the 5 F_9 rows and their i*rows!
            # Trace symplectic form: Tr_{F_9/F_3}(u * conj(v)) = 2*(u0*v0 + u1*v1)
            # Wait: standard correspondence from Hermitian self-dual C over F_9 to F_3 symplectic:
            # For each row r of G (over F_9), both r and i*r are in C;
            # Write r_j = x_j + i * z_j. Then Hermitian inner product of (x+iz) and (x'+iz') is:
            # (x.x' + z.z') + i*(z.x' - x.z') = 0!
            # The imaginary part is literally the symplectic inner product z.x' - x.z' = 0!
            rows_X = []
            rows_Z = []
            for a in range(5):
                row_f9 = []
                for j in range(9):
                    row_f9.append(f9_mul(v_for_w[w_bits[j]], f9_pow(elems[j], a)))
                row_f9.append(v_for_w[w_bits[9]] if a == 4 else (0, 0))
                # Row 1: row_f9
                rows_X.append([c[0] for c in row_f9])
                rows_Z.append([c[1] for c in row_f9])
                # Row 2: i * row_f9
                row_i = [f9_mul((0, 1), c) for c in row_f9]
                rows_X.append([c[0] for c in row_i])
                rows_Z.append([c[1] for c in row_i])
            X = np.array(rows_X, dtype=np.int64) % 3
            Z = np.array(rows_Z, dtype=np.int64) % 3
            # Verify symplectic orthogonality: X Z^T - Z X^T = 0 mod 3
            assert np.all(((X @ Z.T - Z @ X.T) % 3) == 0), "Not symplectically self-orthogonal!"
            # Convert [X | Z] to graph state [I_10 | Gamma] by local Clifford operations:
            # At each column j where we can't pivot in X, apply local Hadamard (swap X_j, Z_j with sign: X_j -> -Z_j, Z_j -> X_j)
            # Then row-reduce X to I_10, giving Gamma = X^{-1} Z mod 3 (automatically symmetric!).
            # Finally zero out diagonal of Gamma using local Phase gates (Z_j -> Z_j - Gamma_{jj} X_j).
            Xc = X.copy()
            Zc = Z.copy()
            for col in range(10):
                # Find pivot in rows col..9 in Xc[:, col]
                piv = -1
                for r in range(col, 10):
                    if Xc[r, col] != 0:
                        piv = r
                        break
                if piv == -1:
                    # Apply local Hadamard on qudit col: (x, z) -> (z, -x)
                    tmp = Xc[:, col].copy()
                    Xc[:, col] = Zc[:, col] % 3
                    Zc[:, col] = (-tmp) % 3
                    for r in range(col, 10):
                        if Xc[r, col] != 0:
                            piv = r
                            break
                assert piv != -1, "Rank < 10!"
                if piv != col:
                    Xc[[col, piv]] = Xc[[piv, col]]
                    Zc[[col, piv]] = Zc[[piv, col]]
                inv_p = int(Xc[col, col] % 3)
                Xc[col] = (Xc[col] * inv_p) % 3
                Zc[col] = (Zc[col] * inv_p) % 3
                for r in range(10):
                    if r != col and Xc[r, col] != 0:
                        fac = int(Xc[r, col])
                        Xc[r] = (Xc[r] - fac * Xc[col]) % 3
                        Zc[r] = (Zc[r] - fac * Zc[col]) % 3
            assert np.array_equal(Xc, np.eye(10, dtype=np.int64))
            Gamma = Zc.copy() % 3
            assert np.array_equal(Gamma, Gamma.T), "Reduced Gamma not symmetric!"
            # Zero diagonal via local phase gates (preserves AME property!)
            np.fill_diagonal(Gamma, 0)
            return Gamma
    return None


def main() -> None:
    t0 = time.time()
    print("=== Searching exact AME(10, 3) stabilizer graph state skeletons ===")

    circ_hits = search_circulant_ame10_3()
    print(f"[1] Circulant (Z_10) search (243 candidates): {len(circ_hits)} hits")

    bord_hits = search_bordered_circulant_ame10_3()
    print(f"[2] Bordered circulant (1+Z_9) search (162 candidates): {len(bord_hits)} hits")

    dc_hits = search_double_circulant_ame10_3()
    print(f"[3] Double-circulant (5+5) search: {len(dc_hits)} hits")

    grs_gamma = construct_from_hermitian_self_dual_f9()
    print(f"[4] Extended GRS Hermitian self-dual [10,5,6]_9 -> graph state: {'FOUND' if grs_gamma is not None else 'NONE'}")

    candidates = []
    if circ_hits:
        candidates.append(("circulant_Z10", circ_hits[0]))
    if bord_hits:
        candidates.append(("bordered_Z9", bord_hits[0]))
    if dc_hits:
        candidates.append(("double_circulant_5x5", dc_hits[0]))
    if grs_gamma is not None:
        candidates.append(("extended_GRS_F9", grs_gamma))

    os.makedirs("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6", exist_ok=True)
    saved = {}
    for name, G in candidates:
        ok_cuts, n_good, _ = verify_ame10_3_graph(G)
        ok_dist, min_w = verify_symplectic_distance6(G)
        print(f"\n--- Candidate: {name} ---")
        print(f"252 cuts full rank over F_3: {ok_cuts} ({n_good}/252)")
        print(f"Exhaustive 59,048 stabilizer words min symplectic weight: {min_w} (pass={ok_dist})")
        print("Adjacency matrix Gamma (mod 3):")
        print(G)
        if ok_cuts and ok_dist:
            saved[name] = G.tolist()

    out_path = "/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/ame10_3_skeletons.json"
    with open(out_path, "w") as f:
        json.dump(saved, f, indent=2)
    print(f"\nSaved {len(saved)} verified AME(10, 3) skeletons to {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
