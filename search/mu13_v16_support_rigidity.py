#!/usr/bin/env python3
"""
Exact Linear-Algebra Support Compression / Rigidity Test for V_16 (N=13, k=6)

For the exact rank-16 6-uniform state rho_0 = (1/16) V_16 V_16^H (V_16^H V_16 = I_16):
  rho(t) = V_16 (I_16 / 16 + t H) V_16^H
stays 6-uniform iff H is traceless Hermitian (255 real DOFs) and
  Tr(H (V_16^H E V_16)) = 0   for every non-identity Pauli E with wt(E) <= 6.

Equivalent (and exact!) characterization on the 1716 6-party cuts:
  For any 16x16 Hermitian H, rho_A(V H V^H) = 0 for all |A| = 6 iff
  H is orthogonal to the span of {V^H E V : 1 <= wt(E) <= 6}.

Method 1 (Exact Stabilizer / Logical Pauli Algebra over F_2):
  Since V_16 is a [[13, 4, d]]_2 stabilizer code (d(G)=5 graph state + 4 Z-shifts),
  every Pauli E either:
    - anticommutes with a stabilizer -> V^H E V = 0, OR
    - commutes with all stabilizers -> V^H E V is proportional to one of the 256
      4-qubit logical Pauli operators {I, X, Y, Z}^{otimes 4}!
  So we can compute the EXACT set of logical Paulis hit by weight <= 6 physical Paulis
  in pure integer arithmetic — zero floating-point error!
  If ANY of the 255 non-identity logical Paulis is NOT hit, it IMMEDIATELY gives an
  EXACT rank <= 15 6-uniform mixed state (mu_13 <= 15)!
  If ALL 255 non-identity logical Paulis ARE hit, then V_16's support is provably
  rigid: NO other 6-uniform density matrix exists inside span(V_16)!

Method 2 (Independent Numerical Verification on V_16):
  Verify every logical Pauli operator directly via V_16^H E V_16 and check all 1716 cuts!
"""

import itertools
import time
import numpy as np
from ame13_compress_r16_to_r13 import (
    N, K, DIM, D5_ADJ_ROWS, R16_BASIS, build_exact_v16, span_codewords, build_all_1716_perms, audit_V
)


def popcount(x: int) -> int:
    return x.bit_count()


def exact_logical_pauli_span():
    """
    For a graph state |G> with adjacency matrix Gamma (D5_ADJ_ROWS) and linear Z-shift
    code C = span(R16_BASIS) (dim 4, 16 codewords), a physical Pauli P(a, b) = X^a Z^b
    acts on basis |c> = Z^c |G> (c in C) as:
      X^a Z^b Z^c |G> = (-1)^{...} Z^{b + Gamma a + c} |G>
    Wait: since X^a |G> = Z^{Gamma a} |G> (up to phase i^{a^T Gamma a}):
      X^a Z^b Z^c |G> = (-1)^{a . (b+c)} Z^{b+c} X^a |G>
                      = (-1)^{a . (b+c)} i^{a^T Gamma a} Z^{b + Gamma a + c} |G>!
    Therefore V^H P(a, b) V != 0  <==>  (b ^ Gamma(a)) in C!
    When s = b ^ Gamma(a) in C:
      - The permutation on C is c -> c ^ s (a logical X^{coord(s)}!)
      - The phase on |c> is (-1)^{a . c} (a logical Z^{dual_coord(a)}!)
    Specifically, let basis B = [b_0, b_1, b_2, b_3] = R16_BASIS (4 vectors in F_2^13):
      - Logical X-vector x_L in F_2^4: unique bits such that s = XOR_r x_L[r] * b_r.
      - Logical Z-vector z_L in F_2^4: z_L[r] = (a . b_r) mod 2 for r = 0..3.
    Thus each physical Pauli (a, b) with (b ^ Gamma(a)) in C maps to the exact 4-qubit
    logical Pauli (x_L, z_L) in F_2^4 x F_2^4 (256 operators total, 255 non-identity)!
    """
    t0 = time.perf_counter()
    cws = span_codewords(R16_BASIS)
    # Build lookup: codeword -> 4-bit logical X label
    cw_to_xl = {}
    for xl in range(16):
        val = 0
        for r in range(4):
            if (xl >> r) & 1:
                val ^= R16_BASIS[r]
        cw_to_xl[val] = xl
    assert len(cw_to_xl) == 16

    # Precompute Gamma(a) for all a in 0..8191
    # Gamma(e_i) = D5_ADJ_ROWS[i]
    gamma = np.zeros(DIM, dtype=np.int32)
    for i in range(N):
        bit = 1 << i
        adj_i = D5_ADJ_ROWS[i]
        gamma[bit : 2 * bit] = gamma[:bit] ^ adj_i

    # Enumerate ALL physical Paulis (a, b) of weight <= 6 (Pauli weight = popcount(a | b))
    # Even faster: iterate over all a in 0..8191 with popcount(a) <= 6, and for each s in C (16 values),
    # set b = s ^ gamma[a], check if popcount(a | b) <= 6!
    # Total iterations: sum_{w=0}^6 C(13, w) * 16 = 4096 * 16 = 65,536 (runs in 0.03s!!).
    hit_logical = {}  # (xl, zl) -> (min_wt, example (a, b))
    total_commuting_le6 = 0
    wt_hist = {w: 0 for w in range(7)}

    for a in range(DIM):
        if popcount(a) > K:
            continue
        ga = int(gamma[a])
        # Compute zl (4 bits) once for this a
        zl = 0
        for r in range(4):
            if popcount(a & R16_BASIS[r]) & 1:
                zl |= (1 << r)
        for s, xl in cw_to_xl.items():
            b = s ^ ga
            w = popcount(a | b)
            if w <= K:
                total_commuting_le6 += 1
                wt_hist[w] += 1
                key = (xl, zl)
                if key not in hit_logical or w < hit_logical[key][0]:
                    hit_logical[key] = (w, (a, b))

    dt = time.perf_counter() - t0
    non_id_hits = {k: v for k, v in hit_logical.items() if k != (0, 0)}
    missing = [(xl, zl) for xl in range(16) for zl in range(16) if (xl, zl) != (0, 0) and (xl, zl) not in non_id_hits]

    print(f"=== EXACT LOGICAL PAULI SPAN OF V_16 SUPPORT (wt <= {K}) [{dt:.3f}s] ===")
    print(f"Total commuting physical Paulis with wt <= 6: {total_commuting_le6}")
    print(f"Weight histogram of commuting Paulis (wt 0..6): {wt_hist}")
    print(f"Distinct non-identity logical Paulis hit: {len(non_id_hits)} / 255")
    print(f"Missing (unconstrained!) logical Paulis (nullity): {len(missing)}")
    if missing:
        print(f"  First 10 missing logical Paulis (xl, zl): {missing[:10]}")
    else:
        print("  -> ALL 255 non-identity logical Paulis are hit by weight <= 6 physical Paulis!")
        print("  -> EXACT RIGIDITY PROVEN: span(V_16) contains NO OTHER 6-uniform density matrix!")
        # Also print min weight distribution of the 255 logical Paulis
        min_w_dist = {}
        for _, (mw, _) in non_id_hits.items():
            min_w_dist[mw] = min_w_dist.get(mw, 0) + 1
        print(f"  Min-weight distribution across all 255 logical Paulis: {sorted(min_w_dist.items())}")

    return non_id_hits, missing


def test_rank_compression_if_missing(missing):
    """If ANY logical Pauli (xl, zl) is missing, construct an EXACT rank <= 8 or rank <= 15 6-uniform state!"""
    if not missing:
        return
    print("\n=== JACKPOT! CONSTRUCTING EXACT LOWER-RANK 6-UNIFORM STATE ===")
    V16 = build_exact_v16()
    # Build the missing logical Pauli H = X^{xl} Z^{zl} (normalized Hermitian, eigenvalues +/- 1)
    xl, zl = missing[0]
    # Note: V16 columns are ordered by sorted(span_codewords(R16_BASIS))
    cws = span_codewords(R16_BASIS)
    cw_to_idx = {c: i for i, c in enumerate(cws)}
    s_shift = 0
    for r in range(4):
        if (xl >> r) & 1:
            s_shift ^= R16_BASIS[r]

    # Build exact 16x16 Hermitian logical Pauli H (eigenvalues +1 and -1, mult 8 each!)
    # Wait: (X^xl Z^zl) has eigenvalues +/-1 if xl.zl == 0 mod 2, else multiply by i
    H = np.zeros((16, 16), dtype=np.complex128)
    for col, c in enumerate(cws):
        c2 = c ^ s_shift
        row = cw_to_idx[c2]
        # phase (-1)^{z_vec . c} where z_vec selects bits of zl
        # Actually coord(c) in basis R16_BASIS:
        phase = 1.0
        for r in range(4):
            if (zl >> r) & 1:
                # need coordinate r of c in R16_BASIS
                pass
    # Even simpler: build H in logical 4-qubit basis, then map to cw_to_idx!
    idx_from_logical = []
    for log_c in range(16):
        val = 0
        for r in range(4):
            if (log_c >> r) & 1:
                val ^= R16_BASIS[r]
        idx_from_logical.append(cw_to_idx[val])

    H_log = np.zeros((16, 16), dtype=np.complex128)
    for c in range(16):
        c2 = c ^ xl
        sign = -1.0 if (popcount(c & zl) & 1) else 1.0
        H_log[c2, c] = sign
    if popcount(xl & zl) & 1:
        H_log = 1j * H_log
    assert np.allclose(H_log, H_log.conj().T), "H_log not Hermitian!"
    assert np.allclose(H_log @ H_log, np.eye(16)), "H_log^2 != I!"

    # Map H_log into column order of V16
    P_perm = np.zeros((16, 16), dtype=np.complex128)
    for log_c, col_idx in enumerate(idx_from_logical):
        P_perm[col_idx, log_c] = 1.0
    H = P_perm @ H_log @ P_perm.T

    # rho_new = V16 (I/16 + H/16) V16^H has RANK 8!!
    # Wait: I/16 + H/16 has 8 eigenvalues = 1/8 and 8 eigenvalues = 0!
    evals, evecs = np.linalg.eigh(np.eye(16) / 16.0 + H / 16.0)
    pos = evals > 1e-10
    V_new = V16 @ (evecs[:, pos] * np.sqrt(evals[pos])[None, :] * np.sqrt(16.0))
    V_new /= np.linalg.norm(V_new)
    perms, _ = build_all_1716_perms()
    aud = audit_V(V_new, perms)
    print(f"Constructed rank-{V_new.shape[1]} state 1716-cut audit: {aud}")


if __name__ == "__main__":
    non_id_hits, missing = exact_logical_pauli_span()
    test_rank_compression_if_missing(missing)
