#!/usr/bin/env python3
"""
Part 1: Exact Symplectic Sp(4, F_2) wr S_n Terwilliger SPO SDP for Open AME(8, 4)
=================================================================================
Preserves ALL anti-commutation zeroes (u = t - p - c odd => Gamma_{E,F} = 0)!

On each ququart C^4 = C^2 x C^2 with Hermitian involutory Pauli basis E_1^{(4)} = {I,X,Y,Z}^{otimes 2},
the symplectic group Sp(4, F_2) splits distinct non-I pairs into:
  - commuting distinct (c): SRG(15, 6, 1, 3), eigenvalues +6 (mult 1), +1 (mult 9), -3 (mult 5)
  - anti-commuting     (u): complement SRG(15, 8, 4, 4), eigenvalues +8 (1), -2 (9), +2 (5)

Thus the 1-site invariant *-algebra is B_1 = C^{2x2} (+) C (+) C, and the n-site
invariant algebra B_n = Sym^n(B_1) block-diagonalizes into binary Terwilliger blocks
indexed by (a, b, k) with a, b >= 0, a + b <= n, 0 <= k' <= (n - a - b) // 2, k = a + b + k',
with entry:
  alpha_sp(i, j, t, p, c; a, b, k, n) =
      beta_binary(i - a - b, j - a - b, t - a - b, k - a - b; n - a - b)
      * [x^p y^c z^u] (x + 6y + 8z)^{t - a - b} (x + y - 2z)^a (x - 3y + 2z)^b
      * 15^{(i + j - 2t) / 2}.

For ANY commuting pair (u = t - p - c even), S_3 triple symmetry preserves (c, u) too!
Wait: verify (c', u') for (E, G=EF):
  - both I (nu1): both I
  - only E (i-t): same non-I (p' = i-t)
  - only F (j-t): only G
  - same non-I (p): only E
  - commuting distinct (c): E_m != F_m commute => G_m = +- E_m F_m is distinct from E_m and commutes with E_m! So c' = c!
  - anti-commuting (u): E_m != F_m anti-commute => G_m = +- i E_m F_m is distinct from E_m and anti-commutes with E_m! So u' = u!
  SO BOTH c AND u ARE 100% INVARIANT UNDER S_3 TRIPLE PERMUTATIONS!!
"""

from __future__ import annotations

import itertools
import math
import time
from functools import lru_cache
from typing import Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog

from terwilliger_verify import beta_binary, comb
from ame8_4_terwilliger_sdp import krawtchouk_q


@lru_cache(maxsize=None)
def poly_coeff_trinomial(t_rem: int, a: int, b: int) -> Dict[Tuple[int, int, int], int]:
    """
    Exact integer coefficients of (x + 6y + 8z)^{t_rem} * (x + y - 2z)^a * (x - 3y + 2z)^b
    mapped by (p, c, u) with p + c + u = t_rem + a + b.
    """
    poly: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1}
    for count, (wx, wy, wz) in [(t_rem, (1, 6, 8)), (a, (1, 1, -2)), (b, (1, -3, 2))]:
        for _ in range(count):
            nxt: Dict[Tuple[int, int, int], int] = {}
            for (p, c, u), val in poly.items():
                k1 = (p + 1, c, u); nxt[k1] = nxt.get(k1, 0) + val * wx
                k2 = (p, c + 1, u); nxt[k2] = nxt.get(k2, 0) + val * wy
                k3 = (p, c, u + 1); nxt[k3] = nxt.get(k3, 0) + val * wz
            poly = nxt
    return poly


def alpha_sp(i: int, j: int, t: int, p: int, c: int, a: int, b: int, k: int, n: int) -> float:
    u = t - p - c
    if not (0 <= p and 0 <= c and 0 <= u and t <= min(i, j) and i + j <= t + n):
        return 0.0
    if a + b > t:
        return 0.0
    b_val = beta_binary(i - a - b, j - a - b, t - a - b, k - a - b, n - a - b)
    if b_val == 0.0:
        return 0.0
    coeffs = poly_coeff_trinomial(t - a - b, a, b)
    pc = coeffs.get((p, c, u), 0)
    if pc == 0:
        return 0.0
    return b_val * float(pc) * (15.0 ** ((i + j - 2 * t) / 2.0))


def gamma_count_sp(n: int, i: int, j: int, t: int, p: int, c: int) -> int:
    """Exact number of ordered pairs (E, F) in (E_1^{(4)})^n of symplectic type (i, j, t, p, c)."""
    u = t - p - c
    if not (p >= 0 and c >= 0 and u >= 0 and t <= min(i, j) and i + j <= t + n):
        return 0
    return (
        comb(n, i)
        * (15 ** i)
        * comb(i, t)
        * (math.factorial(t) // (math.factorial(p) * math.factorial(c) * math.factorial(u)))
        * (6 ** c)
        * (8 ** u)
        * comb(n - i, j - t)
        * (15 ** (j - t))
    )


def canonical_orbit_sp(i: int, j: int, t: int, p: int, c: int) -> Tuple[int, int, int, int, int]:
    """S_3 orbit of commuting triple (E, F, G=EF): c and u=t-p-c are invariant!"""
    w = i + j - t - p
    return min(
        (i, j, t, p, c),
        (j, i, t, p, c),
        (i, w, i - p, i - t, c),
        (w, i, i - p, i - t, c),
        (j, w, j - p, j - t, c),
        (w, j, j - p, j - t, c),
    )


def verify_symplectic_blocks():
    """Verify alpha_sp against exact 16x16 (n=1) and 256x256 (n=2) Sp(4,F_2) wr S_n matrices!"""
    # Build 2-qubit Pauli commutation table on 0..15 (0 = II, 1..15 = non-II)
    # Encode each 2-qubit Pauli as 4 bits (x1, z1, x2, z2); symplectic inner product mod 2
    def symp_ip(a: int, b: int) -> int:
        x1a, z1a, x2a, z2a = (a >> 3) & 1, (a >> 2) & 1, (a >> 1) & 1, a & 1
        x1b, z1b, x2b, z2b = (b >> 3) & 1, (b >> 2) & 1, (b >> 1) & 1, b & 1
        return ((x1a & z1b) ^ (z1a & x1b) ^ (x2a & z2b) ^ (z2a & x2b)) & 1

    for n in [1, 2]:
        rng = np.random.default_rng(700 + n)
        words = list(itertools.product(range(16), repeat=n))
        dim = len(words)
        x = {}
        for i in range(n + 1):
            for j in range(i, n + 1):
                for t in range(0, min(i, j) + 1):
                    if i + j > t + n:
                        continue
                    for p in range(0, t + 1):
                        for c in range(0, t - p + 1):
                            v = float(rng.normal())
                            x[(i, j, t, p, c)] = v
                            x[(j, i, t, p, c)] = v
        G = np.zeros((dim, dim), dtype=np.float64)
        for r, w1 in enumerate(words):
            i = sum(1 for a1 in w1 if a1 != 0)
            for col, w2 in enumerate(words):
                j = sum(1 for b1 in w2 if b1 != 0)
                t = p = c = 0
                for a1, b1 in zip(w1, w2):
                    if a1 != 0 and b1 != 0:
                        t += 1
                        if a1 == b1:
                            p += 1
                        elif symp_ip(a1, b1) == 0:
                            c += 1
                G[r, col] = x[(i, j, t, p, c)]
        e_full = np.linalg.eigvalsh(G)
        u_full = []
        for ev in e_full:
            if not u_full or abs(ev - u_full[-1]) > 1e-7:
                u_full.append(ev)

        e_blk = []
        for a in range(n + 1):
            for b in range(n - a + 1):
                for kp in range((n - a - b) // 2 + 1):
                    k = a + b + kp
                    lo, hi = k, n - kp
                    sz = hi - lo + 1
                    B = np.zeros((sz, sz), dtype=np.float64)
                    for ri, i in enumerate(range(lo, hi + 1)):
                        for cj, j in enumerate(range(lo, hi + 1)):
                            s = 0.0
                            for t in range(0, min(i, j) + 1):
                                if i + j > t + n:
                                    continue
                                for p in range(0, t + 1):
                                    for c in range(0, t - p + 1):
                                        s += alpha_sp(i, j, t, p, c, a, b, k, n) * x[(i, j, t, p, c)]
                            B[ri, cj] = s
                    assert float(np.max(np.abs(B - B.T))) < 1e-11
                    e_blk.extend(np.linalg.eigvalsh(B).tolist())
        e_blk.sort()
        u_blk = []
        for ev in e_blk:
            if not u_blk or abs(ev - u_blk[-1]) > 1e-7:
                u_blk.append(ev)
        diff = max(abs(e1 - e2) for e1, e2 in zip(u_full, u_blk)) if len(u_full) == len(u_blk) else float("inf")
        print(f"[Verify Sp(4,F_2) wr S_{n} | dim={dim}] uniq_full={len(u_full)}, uniq_blk={len(u_blk)}, max_diff={diff:.3e}")
        assert len(u_full) == len(u_blk) and diff < 1e-11


def solve_ame_symplectic_sdp(n: int, max_iters: int = 120, tol: float = 1e-6):
    """
    Test feasibility of pure AME(n, 4) (k = n // 2) under Sp(4, F_2) wr S_n
    WITH ALL ANTI-COMMUTATION ZEROES (u = t - p - c odd => x = 0)!
    """
    t0 = time.time()
    d = 4
    q = 16
    k_unif = n // 2

    orbit_to_idx: Dict[Tuple[int, int, int, int, int], int] = {}
    tuple_to_idx: Dict[Tuple[int, int, int, int, int], int] = {}
    free_orbits: List[Tuple[int, int, int, int, int]] = []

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
                    w = i + j - t - p
                    if 1 <= w <= k_unif:
                        continue
                    for c in range(0, t - p + 1):
                        u = t - p - c
                        if u % 2 == 1:
                            continue  # EXACT ANTI-COMMUTATION ZERO!!
                        if i == 0 and j == 0:
                            tuple_to_idx[(0, 0, 0, 0, 0)] = -1
                            continue
                        rep = canonical_orbit_sp(i, j, t, p, c)
                        if rep not in orbit_to_idx:
                            orbit_to_idx[rep] = len(free_orbits)
                            free_orbits.append(rep)
                        tuple_to_idx[(i, j, t, p, c)] = orbit_to_idx[rep]

    n_vars = len(free_orbits)
    diag_var = {i: tuple_to_idx[(i, 0, 0, 0, 0)] for i in range(k_unif + 1, n + 1)}
    diag_set = set(diag_var.values())
    # Extra variable t_margin at index n_vars
    bounds = [(0.0, 1.0) if v in diag_set else (-1.0, 1.0) for v in range(n_vars)] + [(-1e6, 1e3)]
    c_obj = np.zeros(n_vars + 1, dtype=np.float64)
    c_obj[n_vars] = -1.0  # maximize t_margin

    # Exact linear equalities: MacWilliams self-duality + pure-state row-sum equalities
    A_eq_list, b_eq_list = [], []
    for j in range(n + 1):
        row = np.zeros(n_vars + 1, dtype=np.float64)
        for i in range(k_unif + 1, n + 1):
            row[diag_var[i]] = (krawtchouk_q(n, j, i, q) / float(d ** n) - (1.0 if i == j else 0.0)) * comb(n, i) * (15 ** i)
        rhs = (1.0 if j == 0 else 0.0) - krawtchouk_q(n, j, 0, q) / float(d ** n)
        if np.any(np.abs(row) > 1e-15):
            nm = max(1.0, float(np.max(np.abs(row))))
            A_eq_list.append(row / nm)
            b_eq_list.append(rhs / nm)

    for i in range(n + 1):
        if 1 <= i <= k_unif:
            continue
        row = np.zeros(n_vars + 1, dtype=np.float64)
        c_i = 0.0
        for j in range(n + 1):
            if 1 <= j <= k_unif:
                continue
            for t in range(0, min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(0, t + 1):
                    for c in range(0, t - p + 1):
                        if (i, j, t, p, c) not in tuple_to_idx:
                            continue
                        g = float(gamma_count_sp(n, i, j, t, p, c))
                        idx = tuple_to_idx[(i, j, t, p, c)]
                        if idx == -1:
                            c_i += g
                        else:
                            row[idx] += g
        rhs = -c_i + (float(d ** n) if i == 0 else 0.0)
        if i > 0:
            row[diag_var[i]] -= float(d ** n) * comb(n, i) * (15 ** i)
        nm = max(1.0, float(np.max(np.abs(row))))
        A_eq_list.append(row / nm)
        b_eq_list.append(rhs / nm)

    # Build all Sp(4, F_2) wr S_n blocks (a, b, k)
    blocks = []
    for a in range(n + 1):
        for b in range(n - a + 1):
            for kp in range((n - a - b) // 2 + 1):
                k = a + b + kp
                lo, hi = k, n - kp
                active = [i for i in range(lo, hi + 1) if not (1 <= i <= k_unif)]
                sz = len(active)
                if sz == 0:
                    continue
                C0 = np.zeros((sz, sz), dtype=np.float64)
                Cv_map: Dict[int, np.ndarray] = {}
                for ri, i in enumerate(active):
                    for cj, j in enumerate(active):
                        for t in range(0, min(i, j) + 1):
                            if i + j > t + n:
                                continue
                            for p in range(0, t + 1):
                                for c in range(0, t - p + 1):
                                    if (i, j, t, p, c) not in tuple_to_idx:
                                        continue
                                    cf = alpha_sp(i, j, t, p, c, a, b, k, n)
                                    if abs(cf) < 1e-15:
                                        continue
                                    idx = tuple_to_idx[(i, j, t, p, c)]
                                    if idx == -1:
                                        C0[ri, cj] += cf
                                    else:
                                        if idx not in Cv_map:
                                            Cv_map[idx] = np.zeros((sz, sz), dtype=np.float64)
                                        Cv_map[idx][ri, cj] += cf
                if not Cv_map and np.all(np.abs(C0) < 1e-15):
                    continue
                v_idx = np.array(sorted(Cv_map.keys()), dtype=np.int64)
                C_stack = np.array([Cv_map[v] for v in v_idx], dtype=np.float64)
                blocks.append(((a, b, k), sz, C0, v_idx, C_stack))

    A_ub_list, b_ub_list = [], []
    for (_, sz, C0, v_idx, C_stack) in blocks:
        for r in range(sz):
            row = np.zeros(n_vars + 1, dtype=np.float64)
            row[v_idx] = -C_stack[:, r, r]
            row[n_vars] = 1.0
            A_ub_list.append(row)
            b_ub_list.append(float(C0[r, r]))

    A_eq = np.array(A_eq_list, dtype=np.float64)
    b_eq = np.array(b_eq_list, dtype=np.float64)
    print(
        f"\n=== Sp(4, F_2) wr S_{n} SDP for AME({n}, 4) [anti-commutation ZEROES ACTIVE!] ===\n"
        f"  vars={n_vars}, eqs={len(A_eq)}, blocks={len(blocks)}, max_block={max(b[1] for b in blocks)}x{max(b[1] for b in blocks)} (prep {time.time()-t0:.2f}s)"
    )

    for it in range(max_iters):
        res = linprog(c_obj, A_ub=np.array(A_ub_list), b_ub=np.array(b_ub_list), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            print(f"  >>> LP FAILED/INFEASIBLE at iter {it}: {res.message}")
            return False
        x = res.x[:n_vars]
        t_ub = float(res.x[n_vars])
        worst_eig = 1e9
        nc = 0
        for (_, sz, C0, v_idx, C_stack) in blocks:
            B = C0 + np.tensordot(x[v_idx], C_stack, axes=(0, 0))
            B = 0.5 * (B + B.T)
            ev, vc = np.linalg.eigh(B)
            for idx_e in range(sz):
                if ev[idx_e] < worst_eig:
                    worst_eig = float(ev[idx_e])
                if ev[idx_e] < t_ub - tol:
                    v = vc[:, idx_e]
                    row = np.zeros(n_vars + 1, dtype=np.float64)
                    row[v_idx] = -np.einsum("i,kij,j->k", v, C_stack, v)
                    row[n_vars] = 1.0
                    A_ub_list.append(row)
                    b_ub_list.append(float(v @ C0 @ v))
                    nc += 1
        if it in (0, 2, 5, 10, 20, 40, 80) or nc == 0 or t_ub < -1e-4 or worst_eig >= -1e-7:
            print(f"  [iter {it:3d}] t_ub={t_ub:+.6f}, min_eig={worst_eig:+.6f}, cuts={nc}, rows={len(A_ub_list)} ({time.time()-t0:.2f}s)")
        if t_ub < -1e-4:
            print(f"  *** BREAKTHROUGH: AME({n}, 4) PROVED INFEASIBLE UNDER Sp(4, F_2) wr S_{n} SDP! t* <= {t_ub:.6f} < 0! ***")
            return False
        if worst_eig >= -1e-7 or nc == 0:
            print(f"  >>> FEASIBLE at iter {it} (t_ub={t_ub:+.6f}, min_eig={worst_eig:+.2e}, {time.time()-t0:.2f}s)")
            return True
    return True


if __name__ == "__main__":
    verify_symplectic_blocks()
    # Calibration: AME(4, 4) [EXISTS]
    solve_ame_symplectic_sdp(4, max_iters=60)
    # MAIN TARGET: OPEN AME(8, 4)!!
    solve_ame_symplectic_sdp(8, max_iters=120)
