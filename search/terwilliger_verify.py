#!/usr/bin/env python3
"""
Exact Verification of the Quaternary (q=4) Terwilliger Algebra Block-Diagonalization
(Gijswijt-Schrijver-Tanaka 2006 / Gijswijt 2009 Eq. 61 / Munne-Nemec-Huber 2025)
====================================================================================
Verifies our closed-form alpha(i, j, t, p, a, k) against the exact 4^n x 4^n
matrices M_{i,j}^{t,p} for n = 2 (16x16) and n = 3 (64x64) to machine precision!
"""

from __future__ import annotations

import itertools
import math
from typing import Dict, List, Tuple

import numpy as np


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def beta_binary(i: int, j: int, t: int, k: int, n: int) -> float:
    """
    Schrijver (2005) binary Terwilliger block entry for M_{i,j}^t on {0,1}^n,
    block index k (0 <= k <= n//2), rows/cols i,j in [k, n-k].
    For the UN-normalized (0-1) basis matrix M_{i,j}^t (entry 1 iff wt(x)=i, wt(y)=j, |x & y|=t):
      beta(i,j,t,k;n) = sum_u (-1)^{u-t} C(u,t) C(n-2k, u-k) C(n-k-u, i-u) C(n-k-u, j-u)
                        * sqrt( C(n-2k, i-k) * C(n-2k, j-k) )^{-1}  ?
    Wait: in Schrijver (2005), M_{i,j}^t has row sum C(i,t) C(n-i, j-t), and the
    orthogonal similarity transformation scales by:
      alpha_bin(i,j,t,k;n) = sum_u (-1)^{u-t} C(u,t) C(n-2k, u-k) C(n-k-u, i-u) C(n-k-u, j-u)
                             / sqrt( C(n-2k, i-k) * C(n-2k, j-k) )   <-- let's check!
    Actually, let's check the exact scaling:
    In Schrijver 2005 Eq. (17), for the (0,1)-matrix M_{i,j}^t:
      beta_{i,j,t}^k = sum_{u=0}^n (-1)^{u-t} C(u, t) C(n-2k, u-k) C(n-k-u, i-u) C(n-k-u, j-u)
    and the entry of the block-diagonalized matrix is:
      beta_{i,j,t}^k / sqrt( C(n-2k, i-k) * C(n-2k, j-k) )   (NO! Wait: C(n-2k, i-k) is in numerator or denominator?)
    Let's test directly! At k=0, t=0, i=0, j=0: M_{0,0}^0 has a single 1 at (0,0), eigenvalue = 1.
    Formula gives u=0: C(0,0) C(n,0) C(n,0) C(n,0) = 1.
    At k=0, i=0, j=1, t=0: M_{0,1}^0 has n ones in row 0 -> singular value sqrt(n)!
    u=0: C(0,0) C(n,0) C(n,0) C(n,1) = n. Divided by sqrt(C(n,0)*C(n,1)) = sqrt(n) -> gives sqrt(n)!! YES!!
    """
    denom = math.sqrt(comb(n - 2 * k, i - k) * comb(n - 2 * k, j - k))
    if denom == 0.0:
        return 0.0
    s = 0.0
    # Valid u: t <= u <= min(i, j, n - k) and u >= k
    u_min = max(t, k)
    u_max = min(i, j, n - k)
    for u in range(u_min, u_max + 1):
        term = (
            ((-1) ** (u - t))
            * comb(u, t)
            * comb(n - 2 * k, u - k)
            * comb(n - k - u, i - u)
            * comb(n - k - u, j - u)
        )
        s += term
    return s / denom


def alpha_gst(i: int, j: int, t: int, p: int, a: int, k: int, n: int, q: int = 4) -> float:
    """
    Gijswijt-Schrijver-Tanaka (2006) / Gijswijt (2009 Eq. 61) block-diagonalization
    entry for the (0,1)-basis matrix M_{i,j}^{t,p} of the q-ary Terwilliger algebra A_{q,n}!
    Block indices: 0 <= a <= k <= n + a - k  (equivalently 0 <= a <= n, 0 <= k' <= (n-a)//2 with k = a + k').
    Row/col indices inside block (a, k): i, j in [k, n + a - k].
    """
    if not (0 <= p <= t <= min(i, j) and i + j <= t + n):
        return 0.0
    if a > t:
        return 0.0
    # Gijswijt Eq. (61):
    # nu_1 = n - i - j + t, nu_2 = i - t, nu_3 = j - t, nu_4 = p, nu_5 = t - p
    # w = a, n' = n - a, i' = i - a, j' = j - a, t' = t - a, k' = k - a
    # Wait: in Eq. (61), the matrix A_{(nu1, nu2; nu3, t-a)} is the binary matrix of length n-a
    # with weights i' = nu2 + (t-a) = i - a, j' = nu3 + (t-a) = j - a, overlap t' = t - a!
    n_p = n - a
    i_p = i - a
    j_p = j - a
    t_p = t - a
    k_p = k - a

    b_val = beta_binary(i_p, j_p, t_p, k_p, n_p)
    if b_val == 0.0:
        return 0.0

    # Krawtchouk-like factor in Eq. (61):
    # sum_g C(t - a, g) C(a, t - p - g) (q - 2)^g (-1)^{t - p - g}
    # Wait: check sign! At a = 0: g must equal t - p, so C(t, t-p) (q-2)^{t-p}!
    # Wait: for M_{i,j}^{t,p} with t=1, p=0 (one anti-commuting pair, e.g. X vs Y), at n=1:
    # M_{1,1}^{1,0} on {I, X, Y, Z}: I-block is 0, {X,Y,Z}-block is J_3 - I_3, eigenvalues are +2 (mult 1) and -1 (mult 2)!
    # Let's check our formula at n=1, i=1, j=1, t=1, p=0, q=4:
    #   - Block a=0, k=0: n'=1, i'=1, j'=1, t'=1, k'=0 -> beta_binary(1,1,1,0;1) = 1.
    #     K_gst(1, 0, 0): g=1 -> C(1,1) C(0,0) 2^1 (-1)^0 = +2!  Matches eigenvalue +2!!
    #   - Block a=1, k=1: n'=0, i'=0, j'=0, t'=0, k'=0 -> beta_binary(0,0,0,0;0) = 1.
    #     K_gst(1, 0, 1): g=0 -> C(0,0) C(1,1) 2^0 (-1)^1 = -1!  Matches eigenvalue -1!!
    # EXACT MATCH AT n=1!!
    k_sum = 0.0
    nu5 = t - p
    g_min = max(0, nu5 - a)
    g_max = min(t - a, nu5)
    for g in range(g_min, g_max + 1):
        k_sum += comb(t - a, g) * comb(a, nu5 - g) * ((q - 2) ** g) * ((-1) ** (nu5 - g))

    scale = (q - 1) ** ((i + j - 2 * t) / 2.0)
    return b_val * k_sum * scale


def verify_exact_eigenvalues(n: int, q: int = 4):
    """Build exact q^n x q^n random symmetric matrix in A_{q,n} and compare eigenvalues."""
    rng = np.random.default_rng(42 + n)
    words = list(itertools.product(range(q), repeat=n))
    N_dim = len(words)

    # Enumerate valid (i, j, t, p)
    params = []
    for i in range(n + 1):
        for j in range(i, n + 1):
            for t in range(0, min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(0, t + 1):
                    params.append((i, j, t, p))

    # Assign random symmetric weights x_{i,j}^{t,p} = x_{j,i}^{t,p}
    x: Dict[Tuple[int, int, int, int], float] = {}
    for (i, j, t, p) in params:
        val = float(rng.normal())
        x[(i, j, t, p)] = val
        x[(j, i, t, p)] = val

    # Build full q^n x q^n matrix
    G_full = np.zeros((N_dim, N_dim), dtype=np.float64)
    for r, w1 in enumerate(words):
        i = sum(1 for c in w1 if c != 0)
        for c_idx, w2 in enumerate(words):
            j = sum(1 for c in w2 if c != 0)
            t = sum(1 for a1, b1 in zip(w1, w2) if a1 != 0 and b1 != 0)
            p = sum(1 for a1, b1 in zip(w1, w2) if a1 != 0 and a1 == b1)
            G_full[r, c_idx] = x[(i, j, t, p)]

    eigs_full = np.linalg.eigvalsh(G_full)
    # Deduplicate eigenvalues (within 1e-9)
    uniq_full = []
    for ev in eigs_full:
        if not uniq_full or abs(ev - uniq_full[-1]) > 1e-8:
            uniq_full.append(ev)

    # Build all Terwilliger blocks (a, k)
    eigs_blocks = []
    for a in range(n + 1):
        for k in range(a, (n + a) // 2 + 1):
            lo, hi = k, n + a - k
            sz = hi - lo + 1
            B = np.zeros((sz, sz), dtype=np.float64)
            for ri, i in enumerate(range(lo, hi + 1)):
                for cj, j in enumerate(range(lo, hi + 1)):
                    s = 0.0
                    for t in range(0, min(i, j) + 1):
                        if i + j > t + n:
                            continue
                        for p in range(0, t + 1):
                            s += alpha_gst(i, j, t, p, a, k, n, q) * x[(i, j, t, p)]
                    B[ri, cj] = s
            # Check symmetry of B!
            asym = float(np.max(np.abs(B - B.T)))
            assert asym < 1e-12, f"Block ({a},{k}) asymmetric: {asym}"
            eigs_blocks.extend(np.linalg.eigvalsh(B).tolist())

    eigs_blocks.sort()
    uniq_blocks = []
    for ev in eigs_blocks:
        if not uniq_blocks or abs(ev - uniq_blocks[-1]) > 1e-8:
            uniq_blocks.append(ev)

    max_diff = max(abs(a - b) for a, b in zip(uniq_full, uniq_blocks)) if len(uniq_full) == len(uniq_blocks) else float("inf")
    print(f"[n={n}, q={q}, full_dim={N_dim}] uniq_full={len(uniq_full)}, uniq_blocks={len(uniq_blocks)}, max_eig_diff={max_diff:.3e}")
    assert len(uniq_full) == len(uniq_blocks) and max_diff < 1e-12


if __name__ == "__main__":
    for n_test in [1, 2, 3]:
        verify_exact_eigenvalues(n_test, q=4)
    print("ALL QUATERNARY TERWILLIGER BLOCK-DIAGONALIZATION TESTS PASSED TO < 1e-12!")
