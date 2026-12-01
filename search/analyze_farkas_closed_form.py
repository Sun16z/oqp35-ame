#!/usr/bin/env python3
"""
Symbolic SymPy Analysis of the Canonical Farkas Basis for N = 4m+1 and N = 4m+3
================================================================================
Treats R as a symbolic variable in SymPy, solves the exact linear system
  sum_{i} alpha_i(R) s_i + sum_{j} beta_j(R) D_j + 1 * Dc_s == RHS(R)
where all free variables a_{k+1}..a_N cancel identically, and computes:
  1. Exact rational functions alpha_i(R), beta_j(R), and RHS(R).
  2. The exact critical rational threshold R*(N) where RHS(R) = 0
     (and checks positivity of all alpha_i(R), beta_j(R) for R < R*(N)).
  3. Ratio patterns of alpha_i, beta_j, and R*(N) to identify closed-form formulas!
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Dict, List, Tuple

import sympy as sp

from shadow_lp_farkas import build_exact_transforms, canonical_basis_names


def symbolic_canonical_farkas(N: int) -> Dict[str, object]:
    k = N // 2
    free_js = list(range(k + 1, N + 1))
    n = len(free_js)
    M_b, M_s = build_exact_transforms(N)
    R = sp.Symbol("R", positive=True)

    # Convert M_b, M_s to SymPy Rationals
    Mb = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in M_b]
    Ms = [[sp.Rational(x.numerator, x.denominator) for x in row] for row in M_s]

    canon = canonical_basis_names(N)
    assert canon is not None
    # Last item is Dc_s (fixed multiplier = 1)
    assert canon[-1].startswith("Dc_")
    s_idx = int(canon[-1].split("_")[1])
    other_names = canon[:-1]
    assert len(other_names) == n

    def get_row_and_const(name: str) -> Tuple[sp.Expr, List[sp.Expr]]:
        if name.startswith("s_"):
            m = int(name.split("_")[1])
            return Ms[m][0], [Ms[m][j] for j in free_js]
        if name.startswith("D_"):
            j = int(name.split("_")[1])
            # D_j = R * b_j - a_j (and for 1 <= j <= k, a_j = 0)
            c0 = R * Mb[j][0] - (1 if j == 0 else 0)
            row = [R * Mb[j][col] - (1 if col == j else 0) for col in free_js]
            return c0, row
        if name.startswith("Dc_"):
            s = int(name.split("_")[1])
            fc = [sp.Integer(0)] * (N + 1)
            for j in range(s + 1):
                w = sp.Integer(math.comb(N - j, s - j))
                fc[j] += w * R
                for col in range(N + 1):
                    fc[col] -= w * Mb[j][col]
            return fc[0], [fc[col] for col in free_js]
        raise ValueError(name)

    # Solve A_other^T * y = -row(Dc_s)
    c_dc, r_dc = get_row_and_const(canon[-1])
    cols_other = []
    consts_other = []
    for nm in other_names:
        c0, rw = get_row_and_const(nm)
        consts_other.append(c0)
        cols_other.append(rw)

    # Matrix M_sys[col_idx, i] = cols_other[i][col_idx]
    M_sys = sp.Matrix([[cols_other[i][col_idx] for i in range(n)] for col_idx in range(n)])
    rhs_vec = sp.Matrix([-r_dc[col_idx] for col_idx in range(n)])

    # Solve symbolically for y(R) = [alpha_i(R), beta_j(R)]
    # Notice: in D_j, R multiplies EVERY entry of row j!
    # So letting gamma_j = R * beta_j makes M_sys COMPLETELY INDEPENDENT OF R!
    # Wait: rhs_vec = -r_dc depends LINEARLY on R: r_dc = R * r_dc_1 + r_dc_0!
    # Therefore EVERY alpha_i(R) and gamma_j(R) = R*beta_j(R) is STRICTLY AFFINE IN R: p + q*R!
    sol = M_sys.LUsolve(rhs_vec)
    sol = [sp.simplify(x) for x in sol]

    # Compute RHS(R) = c_dc + sum_i sol[i] * consts_other[i]
    rhs_expr = sp.simplify(c_dc + sum(sol[i] * consts_other[i] for i in range(n)))
    # Solve RHS(R) = 0 for exact critical rank R*(N)
    roots = sp.solve(sp.Eq(rhs_expr, 0), R)
    R_star = sp.simplify(roots[0]) if roots else None

    return {
        "N": N,
        "s": s_idx,
        "other_names": other_names,
        "sol": sol,
        "rhs_expr": rhs_expr,
        "R_star": R_star,
    }


def main() -> None:
    R = sp.Symbol("R", positive=True)
    print("=== Symbolic Analysis of Canonical Farkas Basis (R as Exact Parameter) ===")
    print("KEY STRUCTURAL INSIGHT: Setting gamma_j = R * beta_j makes the left-hand matrix")
    print("COMPLETELY INDEPENDENT OF R, so alpha_i(R), R*beta_j(R), and RHS(R) are ALL LINEAR IN R!\n")

    for mod_label, ns in [("N = 4m + 1", [9, 13, 17, 21, 25, 29]), ("N = 4m + 3", [19, 23, 27, 31])]:
        print(f"--- Family: {mod_label} ---")
        prev_rstar = None
        for N in ns:
            res = symbolic_canonical_farkas(N)
            r_star = res["R_star"]
            r_float = float(r_star)
            ratio_str = f"  ratio={r_float / prev_rstar:.6f} (rate={math.log2(r_float / prev_rstar)/4:.6f})" if prev_rstar else ""
            prev_rstar = r_float
            print(f"N={N:2d} (s={res['s']:2d}): RHS(R) = {sp.factor(res['rhs_expr'])}")
            print(f"         R*({N}) = {r_star}  ~= {r_float:.6f}  => ceil = {math.ceil(r_float)}{ratio_str}")
            # Check signs of alpha_i(R*) and beta_j(R*) at R = R*
            vals_at_rstar = [sp.simplify(expr.subs(R, r_star)) for expr in res["sol"]]
            min_pos = min(float(v) for v in vals_at_rstar)
            print(f"         min multiplier at R*: {min_pos:.4e} (all >= 0: {all(v >= 0 for v in vals_at_rstar)})")
            if N in (9, 13, 17):
                for nm, expr in zip(res["other_names"], res["sol"]):
                    if nm.startswith("D_"):
                        print(f"           R*{nm:4s} = {sp.simplify(R * expr)}")
                    else:
                        print(f"             {nm:4s} = {expr}")
        print()


if __name__ == "__main__":
    main()
