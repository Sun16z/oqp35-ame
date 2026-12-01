#!/usr/bin/env python3
"""
Exact Rational Shadow LP & Farkas Certificate Generator (N = 9..25 odd)
=======================================================================
Reproduces Pandya (arXiv:2611.17216v1, Nov 2026) Proposition II.7 & extends to
N = 11, 19, 21, 23, 25 using row-scaled HiGHS dual LP + exact SymPy rational
solve + independent fractions.Fraction verification, and compares every N
against Pandya's Proposition G.1 exponential rank-packing bound:
    mu_N >= ceil( V_N(floor(k/2)) / 2^N ),  V_N(t) = sum_{j=0}^t 3^j C(N, j).
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# Exact rational Krawtchouk / MacWilliams & Shadow transform matrices
# ---------------------------------------------------------------------------

def poly_mul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(base: List[Fraction], exp: int) -> List[Fraction]:
    res = [Fraction(1)]
    for _ in range(exp):
        res = poly_mul(res, base)
    return res


def build_exact_transforms(N: int) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """
    Build exact (N+1) x (N+1) rational matrices M_b and M_s such that:
      b_m = sum_{j=0}^N M_b[m][j] * a_j   from 2^{-N} (z + 3w)^{N-j} (z - w)^j
      s_m = sum_{j=0}^N M_s[m][j] * a_j   from 2^{-N} (z + 3w)^{N-j} (w - z)^j
    """
    scale = Fraction(1, 1 << N)
    M_b = [[Fraction(0)] * (N + 1) for _ in range(N + 1)]
    M_s = [[Fraction(0)] * (N + 1) for _ in range(N + 1)]

    p_plus = [Fraction(1), Fraction(3)]       # 1 + 3w
    p_minus = [Fraction(1), Fraction(-1)]     # 1 - w
    p_shadow = [Fraction(-1), Fraction(1)]    # -1 + w

    for j in range(N + 1):
        p1 = poly_pow(p_plus, N - j)
        pb = poly_mul(p1, poly_pow(p_minus, j))
        ps = poly_mul(p1, poly_pow(p_shadow, j))
        for m in range(N + 1):
            M_b[m][j] = pb[m] * scale
            M_s[m][j] = ps[m] * scale

    return M_b, M_s


def pandya_packing_bound(N: int) -> Tuple[int, int, int]:
    """
    Proposition G.1 of arXiv:2611.17216v1:
      k = N // 2, t = k // 2, V_N(t) = sum_{j=0}^t 3^j * C(N, j)
      packing_lb = ceil(V_N(t) / 2^N).
    Returns (t, V_N(t), packing_lb).
    """
    k = N // 2
    t = k // 2
    vol = sum((3 ** j) * math.comb(N, j) for j in range(t + 1))
    denom = 1 << N
    lb = (vol + denom - 1) // denom
    return t, vol, lb


# ---------------------------------------------------------------------------
# Build exact inequality system:  c_i + sum_{j=k+1}^N A[i][j] * a_j >= 0
# ---------------------------------------------------------------------------

def build_inequality_system(
    N: int,
    R: int,
    M_b: List[List[Fraction]],
    M_s: List[List[Fraction]],
    extra_valid: bool = False,
    projector_eq: bool = False,
) -> Tuple[List[str], List[Fraction], List[List[Fraction]]]:
    k = N // 2
    free_js = list(range(k + 1, N + 1))

    names: List[str] = []
    consts: List[Fraction] = []
    rows: List[List[Fraction]] = []

    def add_ineq(name: str, full_coeffs: List[Fraction], extra_const: Fraction = Fraction(0)) -> None:
        c_val = full_coeffs[0] + extra_const
        row = [full_coeffs[j] for j in free_js]
        if c_val == 0 and all(x == 0 for x in row):
            return
        names.append(name)
        consts.append(c_val)
        rows.append(row)

    # 1. a_j >= 0 for j > k
    for j in free_js:
        fc = [Fraction(0)] * (N + 1)
        fc[j] = Fraction(1)
        add_ineq(f"a_{j}", fc)

    # 2. s_m >= 0 for 0 <= m <= N
    for m in range(N + 1):
        add_ineq(f"s_{m}", list(M_s[m]))

    # 3. D_j = R * b_j - a_j >= 0 for 0 <= j <= N
    for j in range(N + 1):
        fc = [Fraction(R) * M_b[j][col] for col in range(N + 1)]
        fc[j] -= Fraction(1)
        add_ineq(f"D_{j}", fc)

    # 4. D_s^c = sum_{j=0}^s C(N-j, s-j) (R * a_j - b_j) >= 0 for 0 <= s <= N
    for s in range(N + 1):
        fc = [Fraction(0)] * (N + 1)
        for j in range(s + 1):
            w = Fraction(math.comb(N - j, s - j))
            fc[j] += w * Fraction(R)
            for col in range(N + 1):
                fc[col] -= w * M_b[j][col]
        add_ineq(f"Dc_{s}", fc)

    # 5. b_0 <= 1  <=>  1 - b_0 >= 0
    add_ineq("P_0", [-M_b[0][col] for col in range(N + 1)], extra_const=Fraction(1))

    # 6. Purity upper bound: C(N, s) 2^s - sum_{j=0}^s C(N-j, s-j) a_j >= 0
    for s in range(N + 1):
        fc = [Fraction(0)] * (N + 1)
        for j in range(s + 1):
            fc[j] -= Fraction(math.comb(N - j, s - j))
        add_ineq(f"P_{s}", fc, extra_const=Fraction(math.comb(N, s) * (1 << s)))

    if extra_valid:
        for s in range(N + 1):
            fc = [Fraction(0)] * (N + 1)
            for j in range(s + 1):
                w = Fraction(math.comb(N - j, s - j))
                for col in range(N + 1):
                    fc[col] += w * M_b[j][col]
            min_dim = min(1 << (N - s), (1 << s) * R)
            rhs = Fraction(math.comb(N, s) * (1 << s), min_dim)
            add_ineq(f"CompLB_{s}", fc, extra_const=-rhs)

        for j in range(1, N + 1):
            cap = Fraction((3 ** j) * math.comb(N, j))
            fc_b = [cap * M_b[0][col] - M_b[j][col] for col in range(N + 1)]
            add_ineq(f"Bcap_{j}", fc_b)
            if j > k:
                fc_a = [Fraction(0)] * (N + 1)
                fc_a[j] = Fraction(-1)
                add_ineq(f"Acap_{j}", fc_a, extra_const=cap)

    if projector_eq:
        add_ineq("Proj_b0_ub", [-M_b[0][col] for col in range(N + 1)], extra_const=Fraction(1, R))

    return names, consts, rows


# ---------------------------------------------------------------------------
# Row-scaled HiGHS dual LP + exact SymPy rational Farkas extraction
# ---------------------------------------------------------------------------

def canonical_basis_names(N: int) -> Optional[List[str]]:
    """
    Universal exact Farkas basis family discovered across N = 9..25:
      - N = 4m + 1 (m >= 2): {s_0..s_m, D_1..D_m, Dc_{3m+1}}
      - N = 4m + 3 (m >= 4): {s_1..s_{m+1}, D_1..D_{m+1}, Dc_{3m+2}}
    """
    if N % 4 == 1 and N >= 9:
        m = (N - 1) // 4
        return [f"s_{i}" for i in range(m + 1)] + [f"D_{i}" for i in range(1, m + 1)] + [f"Dc_{3 * m + 1}"]
    if N % 4 == 3 and N >= 19:
        m = (N - 3) // 4
        return [f"s_{i}" for i in range(1, m + 2)] + [f"D_{i}" for i in range(1, m + 2)] + [f"Dc_{3 * m + 2}"]
    return None


def exact_solve_basis(
    N: int,
    R: int,
    names: List[str],
    consts: List[Fraction],
    rows: List[List[Fraction]],
    active: List[int],
) -> Optional[Dict[str, object]]:
    """Solve exact rational Farkas system on a given list of row indices `active`."""
    import sympy as sp

    n = len(rows[0])
    A_sub = sp.Matrix(
        [[sp.Rational(rows[i][col].numerator, rows[i][col].denominator) for i in active] for col in range(n)]
    )
    ones_row = sp.Matrix([[sp.Integer(1) for _ in active]])
    M_sys = A_sub.col_join(ones_row)
    rhs = sp.Matrix([sp.Integer(0)] * n + [sp.Integer(1)])

    sol_list = sp.linsolve((M_sys, rhs))
    if not sol_list:
        return None
    sol_tuple = next(iter(sol_list))
    free_syms = list(sol_tuple.free_symbols)
    if free_syms:
        sol_tuple = sol_tuple.subs({sym: 0 for sym in free_syms})
    y_exact = [Fraction(int(v.p), int(v.q)) for v in sol_tuple]
    if any(v < 0 for v in y_exact):
        return None

    col_sums = [Fraction(0)] * n
    rhs_val = Fraction(0)
    for pos, row_i in enumerate(active):
        w = y_exact[pos]
        rhs_val += w * consts[row_i]
        for col in range(n):
            col_sums[col] += w * rows[row_i][col]

    if not (all(s == 0 for s in col_sums) and rhs_val < 0):
        return None

    lcm_d = 1
    for w in y_exact:
        lcm_d = math.lcm(lcm_d, w.denominator)
    int_mults = [int(w * lcm_d) for w in y_exact]
    g = 0
    for v in int_mults:
        g = math.gcd(g, v)
    if g > 1:
        int_mults = [v // g for v in int_mults]
    int_rhs = Fraction(0)
    for pos, row_i in enumerate(active):
        int_rhs += Fraction(int_mults[pos]) * consts[row_i]
    if int_rhs.denominator != 1:
        d = int_rhs.denominator
        int_mults = [v * d for v in int_mults]
        int_rhs *= d

    return {
        "N": N,
        "R": R,
        "feasible": False,
        "exact_farkas_verified": True,
        "normalized_contradiction": str(rhs_val),
        "integer_contradiction": str(int_rhs),
        "num_terms": sum(1 for v in int_mults if v > 0),
        "terms": [
            {"ineq": names[row_i], "int_mult": int_mults[pos]}
            for pos, row_i in enumerate(active)
            if int_mults[pos] > 0
        ],
    }


def check_rank_and_extract_farkas(
    N: int,
    R: int,
    M_b: List[List[Fraction]],
    M_s: List[List[Fraction]],
    extra_valid: bool = False,
    projector_eq: bool = False,
    extract_cert: bool = True,
) -> Dict[str, object]:
    names, consts, rows = build_inequality_system(
        N, R, M_b, M_s, extra_valid=extra_valid, projector_eq=projector_eq
    )
    m = len(rows)
    n = len(rows[0])

    # Fast exact check on canonical basis first (100% immune to float64 scaling noise!)
    if not extra_valid and not projector_eq:
        canon = canonical_basis_names(N)
        if canon is not None:
            name_to_idx = {nm: idx for idx, nm in enumerate(names)}
            if all(nm in name_to_idx for nm in canon):
                active_canon = [name_to_idx[nm] for nm in canon]
                cert_c = exact_solve_basis(N, R, names, consts, rows, active_canon)
                if cert_c is not None:
                    return cert_c

    A_raw = np.array([[float(x) for x in r] for r in rows], dtype=np.float64)
    c_raw = np.array([float(x) for x in consts], dtype=np.float64)

    row_norms = np.maximum(np.max(np.abs(A_raw), axis=1), np.abs(c_raw))
    row_norms = np.where(row_norms > 0.0, row_norms, 1.0)
    A_sc = A_raw / row_norms[:, None]
    c_sc = c_raw / row_norms

    col_norms = np.max(np.abs(A_sc), axis=0)
    col_norms = np.where(col_norms > 0.0, col_norms, 1.0)
    A_sc_col = A_sc / col_norms[None, :]

    A_eq = np.vstack([A_sc_col.T, np.ones((1, m), dtype=np.float64)])
    b_eq = np.zeros(n + 1, dtype=np.float64)
    b_eq[-1] = 1.0

    res = linprog(c_sc, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs-ds")
    if not res.success or res.x is None or res.fun >= -1e-12:
        return {"N": N, "R": R, "feasible": True, "dual_obj": float(res.fun) if res.success else None}

    if not extract_cert:
        return {"N": N, "R": R, "feasible": False, "dual_obj": float(res.fun)}

    y_sc = res.x
    pos_idx = [i for i in range(m) if y_sc[i] > 0.0]
    pos_idx.sort(key=lambda i: y_sc[i], reverse=True)
    active = pos_idx[: n + 1]
    cert = exact_solve_basis(N, R, names, consts, rows, active)
    if cert is not None:
        return cert

    return {"N": N, "R": R, "feasible": True, "note": "float dual did not certify exactly"}


def find_min_rank_bound_fast(
    N: int,
    extra_valid: bool = False,
    projector_eq: bool = False,
) -> Tuple[int, Dict[str, object]]:
    """
    Exponential bracket + binary search for the exact LP threshold mu_N_LP,
    requiring exact rational Farkas verification at every infeasible step
    (100% immune to float64 numerical noise at large N).
    """
    M_b, M_s = build_exact_transforms(N)

    lo = 0
    hi = 1
    last_cert: Dict[str, object] = {}
    while True:
        res = check_rank_and_extract_farkas(
            N, hi, M_b, M_s, extra_valid=extra_valid, projector_eq=projector_eq, extract_cert=True
        )
        if res["feasible"]:
            break
        lo = hi
        last_cert = res
        hi *= 2

    while lo + 1 < hi:
        mid = (lo + hi) // 2
        res = check_rank_and_extract_farkas(
            N, mid, M_b, M_s, extra_valid=extra_valid, projector_eq=projector_eq, extract_cert=True
        )
        if res["feasible"]:
            hi = mid
        else:
            lo = mid
            last_cert = res

    assert last_cert.get("exact_farkas_verified"), f"Exact Farkas verification failed at N={N}, R={lo}: {last_cert}"
    return hi, last_cert


def main() -> None:
    import argparse

    p = argparse.ArgumentParser(description="Exact Rational Shadow LP Rank Lower Bounds (N=9..max_n odd).")
    p.add_argument("--max-n", type=int, default=33, help="Maximum odd N to compute (default 33)")
    args = p.parse_args()

    out_dir = Path("checkpoints_farkas")
    out_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.perf_counter()

    ns = list(range(9, args.max_n + 1, 2))
    print(f"=== Exact Rational Shadow LP Rank Lower Bounds vs. Pandya Prop. G.1 (N=9..{args.max_n}) ===")
    print(
        f"{'N':>3s} {'k':>3s} {'t':>2s} | {'Packing LB':>10s} | {'Shadow LP LB':>12s} | "
        f"{'Gain':>7s} | {'step+4':>6s} | {'rate/N':>7s} | {'Terms':>5s} | {'Verified':>8s} | {'Time':>6s}"
    )
    print("-" * 104)

    records: Dict[str, object] = {}
    lb_by_n: Dict[int, int] = {}

    for N in ns:
        t0 = time.perf_counter()
        t_pack, vol, pack_lb = pandya_packing_bound(N)
        lp_lb, cert = find_min_rank_bound_fast(N, extra_valid=False, projector_eq=False)
        lb_by_n[N] = lp_lb
        ratio = lp_lb / pack_lb
        elapsed = time.perf_counter() - t0

        step4_str = "   -  "
        rate_str = "   -   "
        step4_ratio: Optional[float] = None
        local_exp: Optional[float] = None
        if (N - 4) in lb_by_n:
            step4_ratio = lp_lb / lb_by_n[N - 4]
            local_exp = math.log2(step4_ratio) / 4.0
            step4_str = f"{step4_ratio:5.3f}x"
            rate_str = f"{local_exp:7.5f}"

        print(
            f"{N:3d} {N//2:3d} {t_pack:2d} | {pack_lb:10d} | {lp_lb:12d} | "
            f"{ratio:6.2f}x | {step4_str} | {rate_str} | "
            f"{cert['num_terms']:5d} | {str(cert['exact_farkas_verified']):>8s} | {elapsed:5.2f}s",
            flush=True,
        )
        records[str(N)] = {
            "N": N,
            "k": N // 2,
            "t_packing": t_pack,
            "V_N_t": vol,
            "packing_lb": pack_lb,
            "shadow_lp_lb": lp_lb,
            "gain_vs_packing": round(ratio, 4),
            "step4_ratio": round(step4_ratio, 6) if step4_ratio is not None else None,
            "local_exponent_log2_per_N": round(local_exp, 6) if local_exp is not None else None,
            "certificate": cert,
        }

    # Estimate asymptotic exponent log2(mu_N) ~ alpha * N + c on the upper tail (N >= 17)
    print("\n=== Asymptotic Growth Rate Estimate (log2(mu_N) / N) ===")
    packing_asymp = 1.0 - 0.5 * math.log2(3.0)
    print(f"  Pandya Prop. G.1 packing exponent : {packing_asymp:.6f}  (2^{packing_asymp:.4f} N)")
    for mod4 in (1, 3):
        sub_ns = [n for n in ns if n >= 17 and n % 4 == mod4]
        if len(sub_ns) >= 2:
            xs = np.array(sub_ns, dtype=np.float64)
            ys = np.array([math.log2(lb_by_n[n]) for n in sub_ns], dtype=np.float64)
            slope, _intercept = np.polyfit(xs, ys, 1)
            last_rate = math.log2(lb_by_n[sub_ns[-1]] / lb_by_n[sub_ns[-2]]) / 4.0
            print(
                f"  Shadow LP (N == {mod4} mod 4, N={sub_ns[0]}..{sub_ns[-1]}): "
                f"OLS slope = {slope:.6f}, last +4 step rate = {last_rate:.6f} "
                f"(+{slope - packing_asymp:.4f} over Prop. G.1)"
            )

    out_path = out_dir / f"pandya_farkas_N9_to_N{args.max_n}.json"
    out_path.write_text(json.dumps(records, indent=2), encoding="utf-8")
    print(f"\nAll {len(ns)} odd N values (9..{args.max_n}) verified in {time.perf_counter()-t_all:.2f}s. Saved to {out_path}")


if __name__ == "__main__":
    main()
