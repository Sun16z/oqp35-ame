#!/usr/bin/env python3
"""
Benchmark our Quaternary Terwilliger SPO SDP against:
  1. Munne-Nemec-Huber (arXiv:2408.10323v2) flagship non-existence proofs:
     ((8, 9, 3))_2  (n=8, k=2, R=9)  and  ((10, 5, 4))_2  (n=10, k=3, R=5)
  2. Odd-N mu_N scan: N = 11, 13, 15, 17 (comparing 1-copy Shadow LP vs Terwilliger SDP
     in both 'projector' and 'mixed' modes).
"""

from __future__ import annotations

import math
import time

import numpy as np
from scipy.optimize import linprog

from terwilliger_mu_sdp import krawtchouk
from terwilliger_projector_and_mixed_sdp import check_feasibility_sdp


def shadow_lp_min_rank(n: int, k: int) -> float:
    n_vars = n - k
    c = -np.ones(n_vars, dtype=np.float64) / float(1 << n)
    A_ub = []
    b_ub = []
    for j in range(n + 1):
        A_ub.append([-krawtchouk(n, j, i) for i in range(k + 1, n + 1)])
        b_ub.append(float(krawtchouk(n, j, 0)))
        A_ub.append([-((-1) ** i) * krawtchouk(n, j, i) for i in range(k + 1, n + 1)])
        b_ub.append(float(krawtchouk(n, j, 0)))
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    b0 = (1.0 / (1 << n)) - float(res.fun)
    return 1.0 / b0


def main():
    print("=== 1. Calibration vs Munne-Nemec-Huber (arXiv:2408.10323v2) ===")
    # Note: ((8, 9, 3))_2 is a pure/impure code with K=9, delta=3 (k=2).
    # Wait: in our code, we assume PURE (a_1..a_k = 0), which is STRONGER than general impure!
    for n, k, R, name in [
        (7, 3, 1, "((7, 1, 4))_2"),
        (8, 2, 9, "((8, 9, 3))_2 pure"),
        (8, 2, 8, "((8, 8, 3))_2 pure [exists: [[8,3,3]]]"),
        (10, 3, 5, "((10, 5, 4))_2 pure"),
        (10, 3, 4, "((10, 4, 4))_2 pure [exists: [[10,2,4]]]"),
    ]:
        t0 = time.time()
        lp_r = shadow_lp_min_rank(n, k)
        feas, me, it = check_feasibility_sdp(n, k, R, mode="projector", use_shadow=True, max_iters=70)
        print(f"  {name:38s} | LP R*={lp_r:6.3f} | SDP(proj) feas={str(feas):5s} it={it:2d} me={me:+.1e} ({time.time()-t0:.2f}s)")

    print("\n=== 2. Odd-N mu_N Scan: N = 11, 13, 15, 17 ===")
    for n in [11, 13, 15, 17]:
        k = (n - 1) // 2
        lp_r = shadow_lp_min_rank(n, k)
        r_lp = math.ceil(lp_r - 1e-9)
        t0 = time.time()
        feas_proj, me_p, it_p = check_feasibility_sdp(n, k, r_lp, mode="projector", use_shadow=True, max_iters=60)
        t1 = time.time()
        feas_mix, me_m, it_m = check_feasibility_sdp(n, k, r_lp, mode="mixed", use_shadow=True, max_iters=60)
        print(
            f"  N={n:2d}, k={k}: LP R*={lp_r:7.3f} (ceil={r_lp:2d}) | "
            f"SDP(proj, R={r_lp:2d})={str(feas_proj):5s} ({it_p:2d}it, {t1-t0:.2f}s) | "
            f"SDP(mix, R={r_lp:2d})={str(feas_mix):5s} ({it_m:2d}it, {time.time()-t1:.2f}s)"
        )
        # If infeasible at r_lp, test r_lp + 1, r_lp + 2...
        if not feas_proj:
            for r_try in range(r_lp + 1, r_lp + 10):
                fp, mep, itp = check_feasibility_sdp(n, k, r_try, mode="projector", use_shadow=True, max_iters=60)
                print(f"    -> N={n:2d} SDP(proj, R={r_try:2d}) = {fp} ({itp}it, me={mep:+.1e})")
                if fp:
                    break


if __name__ == "__main__":
    main()
