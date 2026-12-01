#!/usr/bin/env python3
"""
CWS 13-Qubit MILP & High-Distance (d=5) Graph State Search for AME(13, 26)
==========================================================================
1. Finds 13-vertex graph states |G> with minimum stabilizer weight d(G) = 5
   (minimizing |U_{<=4}(G)| -> 0, then minimizing |U_{<=6}(G)|).
2. Finds an exact rank-16 ([[13, 4]]_2) 6-uniform linear CWS calibration solution
   C_16 = span(v1, v2, v3, v4) such that every u in U_{<=6}(G) has u . v_i = 1
   for at least one i in {1..4} (equivalently C_16^perp intersect U_{<=6}(G) = empty).
3. Runs scipy.optimize.milp (HiGHS MILP):
     min  sum_c z_c
     s.t. A_G lambda = 0,  sum_c lambda_c = 1,
          0 <= lambda_c <= z_c,  z_c in {0, 1},  z_0 = 1,
          sum_c z_c <= R_max
   - Calibration check: verify MILP recovers exact rank-16 solution on C_16 + distractors.
   - Target search: test exact feasibility of R <= 13 (unequal weights allowed!) on
     structured pools (C_16 + Hamming-1/2 neighbors, weight shells, or full 8192 space).
4. Verifies any discovered R <= 13 solution with exact fractions.Fraction arithmetic.

Usage examples:
  uv run python cws13_milp.py --find-d5 --d5-restarts 20 --calibrate --search-r13
  uv run python cws13_milp.py --find-d5 --search-r13 --pool-size 256 --time-limit 60
  uv run python cws13_milp.py --full-milp --rank-max 13 --time-limit 120
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

N = 13
K = 6
DIM = 1 << N  # 8192


# ---------------------------------------------------------------------------
# Fast bit-vector stabilizer weight enumerator (pure Python & NumPy)
# ---------------------------------------------------------------------------

def graph_weight_stats_fast(rows: Sequence[int]) -> Tuple[int, int, int, List[int]]:
    """
    Compute (min_wt, count_le4, count_le6, u_le6_list) for a 13-vertex graph state
    using vectorized NumPy.
    """
    u = np.arange(DIM, dtype=np.uint16)
    z = np.zeros(DIM, dtype=np.uint16)
    for i in range(N):
        bit_i = (u >> i) & 1
        z ^= np.where(bit_i != 0, np.uint16(rows[i]), np.uint16(0))
    supp = u | z
    w = (
        (supp & 1)
        + ((supp >> 1) & 1)
        + ((supp >> 2) & 1)
        + ((supp >> 3) & 1)
        + ((supp >> 4) & 1)
        + ((supp >> 5) & 1)
        + ((supp >> 6) & 1)
        + ((supp >> 7) & 1)
        + ((supp >> 8) & 1)
        + ((supp >> 9) & 1)
        + ((supp >> 10) & 1)
        + ((supp >> 11) & 1)
        + ((supp >> 12) & 1)
    )
    w[0] = 99
    min_w = int(np.min(w))
    c_le4 = int(np.sum(w <= 4))
    u_le6 = np.nonzero(w <= K)[0].astype(np.int32).tolist()
    return min_w, c_le4, len(u_le6), u_le6


def build_sign_matrix(u_list: Sequence[int], codewords: Sequence[int]) -> np.ndarray:
    """Return M x C float64 matrix A[r, c] = (-1)^{popcount(u_list[r] & codewords[c])}."""
    u_arr = np.asarray(u_list, dtype=np.uint16)[:, None]
    cw_arr = np.asarray(codewords, dtype=np.uint16)[None, :]
    inter = u_arr & cw_arr
    p = inter ^ (inter >> 8)
    p ^= p >> 4
    p ^= p >> 2
    p ^= p >> 1
    return np.where((p & 1) == 0, 1.0, -1.0)


def exact_verify_cws(
    u_low: Sequence[int],
    codewords: Sequence[int],
    weights_float: Sequence[float],
    max_denom: int = 100000,
) -> Dict[str, object]:
    """Exact rational verification via fractions.Fraction."""
    A = build_sign_matrix(u_low, codewords)
    w_arr = np.asarray(weights_float, dtype=np.float64)
    float_err = float(np.max(np.abs(A @ w_arr))) if len(u_low) > 0 else 0.0

    fracs = [Fraction(float(w)).limit_denominator(max_denom) for w in weights_float]
    total = sum(fracs)
    if total > 0:
        fracs = [f / total for f in fracs]

    exact_zero = True
    max_frac_err = Fraction(0)
    for u in u_low:
        acc = Fraction(0)
        for c, f in zip(codewords, fracs):
            acc += f if ((u & c).bit_count() & 1) == 0 else -f
        if acc != 0:
            exact_zero = False
            if abs(acc) > max_frac_err:
                max_frac_err = abs(acc)

    return {
        "rank": len(codewords),
        "float_max_err": float_err,
        "exact_rational_verified": exact_zero,
        "exact_max_err": str(max_frac_err),
        "rational_weights": [str(f) for f in fracs],
    }


# ---------------------------------------------------------------------------
# Stage 1: Find d(G) = 5 13-vertex graph states
# ---------------------------------------------------------------------------

def flip_edge(rows: List[int], i: int, j: int) -> None:
    rows[i] ^= 1 << j
    rows[j] ^= 1 << i


def find_d5_graph(
    restarts: int = 25,
    steps_per_restart: int = 800,
    seed: int = 20261201,
) -> Tuple[List[int], int, List[int]]:
    """
    Search for a 13-vertex graph state with minimum stabilizer weight d(G) = 5
    by directly minimizing |U_{<=4}(G)| (hitting 0 => d(G) >= 5!), then refining
    to minimize |U_{<=6}(G)|.
    """
    rng = random.Random(seed)
    edges = [(i, j) for i in range(N) for j in range(i + 1, N)]
    t0 = time.perf_counter()

    best_rows: List[int] = []
    best_min_w = 0
    best_c_le4 = 999999
    best_u_le6: List[int] = []

    for r_id in range(restarts):
        rows = [0] * N
        for i, j in edges:
            if rng.random() < 0.5:
                flip_edge(rows, i, j)
        min_w, c_le4, c_le6, u_le6 = graph_weight_stats_fast(rows)
        cur_obj = 1000 * c_le4 + c_le6

        T_start, T_end = 80.0, 0.3
        for step in range(1, steps_per_restart + 1):
            i, j = rng.choice(edges)
            flip_edge(rows, i, j)
            nw, nc4, nc6, nu6 = graph_weight_stats_fast(rows)
            new_obj = 1000 * nc4 + nc6
            delta = new_obj - cur_obj
            temp = T_start * ((T_end / T_start) ** (step / steps_per_restart))
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                min_w, c_le4, c_le6, u_le6 = nw, nc4, nc6, nu6
                cur_obj = new_obj
                if (c_le4 < best_c_le4) or (c_le4 == best_c_le4 and c_le6 < len(best_u_le6)):
                    best_rows = list(rows)
                    best_min_w = min_w
                    best_c_le4 = c_le4
                    best_u_le6 = list(u_le6)
            else:
                flip_edge(rows, i, j)

        if best_min_w >= 5:
            print(
                f"  [d=5 FOUND at restart {r_id}] min_wt={best_min_w}, |U_<=4|={best_c_le4}, "
                f"|U_<=6|={len(best_u_le6)}, t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )
            break
        if (r_id + 1) % max(1, restarts // 5) == 0 or r_id == restarts - 1:
            print(
                f"  [d5 search {r_id+1}/{restarts}] best min_wt={best_min_w}, "
                f"best |U_<=4|={best_c_le4}, best |U_<=6|={len(best_u_le6)}, t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )

    return best_rows, best_min_w, best_u_le6


# ---------------------------------------------------------------------------
# Stage 2: Exact R=16 linear CWS calibration finder (4-vector hitting set)
# ---------------------------------------------------------------------------

def span_codewords(basis: Sequence[int]) -> List[int]:
    """Return all 2^k linear combinations of basis vectors in F_2^{13}."""
    out = [0]
    for b in basis:
        out = out + [x ^ b for x in out]
    return out


def find_rank16_linear_cws(
    u_le6: Sequence[int],
    max_trials: int = 2000,
    seed: int = 20261201,
) -> Optional[Tuple[List[int], List[int]]]:
    """
    Search for 4 basis vectors (v1, v2, v3, v4) in F_2^{13} such that EVERY u in u_le6
    has odd overlap with at least one v_i (so C = span(v1..v4) has |C| = 16 and
    sum_{c in C} (-1)^{u.c} = 0 for all u in u_le6).
    Uses fast vectorized greedy-randomized hitting set: pick v1, v2, v3, then test
    all 8191 candidates for v4 in one vectorized matrix-vector multiply!
    """
    if len(u_le6) == 0:
        basis = [1, 2, 4, 8]
        return basis, span_codewords(basis)

    rng = np.random.default_rng(seed)
    all_v = np.arange(1, DIM, dtype=np.uint16)
    u_arr = np.asarray(u_le6, dtype=np.uint16)
    # Precompute M x 8191 parity table: hit[r, j] == 1 iff popcount(u[r] & all_v[j]) is odd
    inter = u_arr[:, None] & all_v[None, :]
    p = inter ^ (inter >> 8)
    p ^= p >> 4
    p ^= p >> 2
    p ^= p >> 1
    hit = (p & 1).astype(np.bool_)  # shape (M, 8191)

    for _ in range(max_trials):
        # Greedy randomized selection of v1, v2, v3 from top-covering candidates
        rem_mask = np.ones(len(u_le6), dtype=np.bool_)
        chosen_idx: List[int] = []
        ok = True
        for step in range(3):
            rem_hits = hit[rem_mask]  # (m_rem, 8191)
            counts = rem_hits.sum(axis=0)
            best_c = int(counts.max())
            if best_c == 0:
                ok = False
                break
            # Sample among candidates within 2 of max coverage for diversity
            pool = np.nonzero(counts >= max(1, best_c - 2))[0]
            pick = int(rng.choice(pool))
            chosen_idx.append(pick)
            rem_mask &= ~hit[:, pick]
            if not np.any(rem_mask):
                # Already covered with <= 3 vectors (would mean rank <= 8, impossible for N=13!)
                break

        if not ok:
            continue
        if not np.any(rem_mask):
            basis = [int(all_v[i]) for i in chosen_idx]
            while len(basis) < 4:
                basis.append(1 << len(basis))
            return basis, span_codewords(basis)

        # Exact check across ALL 8191 choices for v4!
        rem_hits = hit[rem_mask]  # (m_rem, 8191)
        full_cover = np.all(rem_hits, axis=0)
        if np.any(full_cover):
            v4_idx = int(np.nonzero(full_cover)[0][0])
            basis = [int(all_v[i]) for i in chosen_idx] + [int(all_v[v4_idx])]
            cws = sorted(set(span_codewords(basis)))
            if len(cws) == 16:
                return basis, cws

    return None


def find_graph_supporting_r16(
    max_graphs: int = 30,
    d5_restarts: int = 15,
    d5_steps: int = 600,
    seed: int = 20261201,
) -> Tuple[List[int], int, List[int], Optional[Tuple[List[int], List[int]]]]:
    """
    Find a d(G)=5 (or best available) graph AND check whether it supports an exact
    rank-16 linear CWS state C_16. Tries up to max_graphs d=5 graphs (or local-complement
    / edge-perturbed variants) until one with an exact R=16 linear CWS state is found.
    """
    best_rows: List[int] = []
    best_mw = 0
    best_u: List[int] = []

    for g_idx in range(max_graphs):
        rows, mw, u_le6 = find_d5_graph(
            restarts=d5_restarts if g_idx == 0 else 5,
            steps_per_restart=d5_steps,
            seed=seed + 10007 * g_idx,
        )
        if mw > best_mw or (mw == best_mw and (not best_u or len(u_le6) < len(best_u))):
            best_rows, best_mw, best_u = rows, mw, u_le6

        r16 = find_rank16_linear_cws(u_le6, max_trials=1500, seed=seed + 313 * g_idx)
        if r16 is not None:
            print(
                f"  [R=16 LINEAR CWS FOUND on graph #{g_idx}!] min_wt={mw}, |U_<=6|={len(u_le6)}, "
                f"basis={r16[0]}",
                flush=True,
            )
            return rows, mw, u_le6, r16

    print(
        f"  No R=16 linear CWS found in {max_graphs} graphs; returning best graph "
        f"(min_wt={best_mw}, |U_<=6|={len(best_u)}).",
        flush=True,
    )
    return best_rows, best_mw, best_u, None


# ---------------------------------------------------------------------------
# Stage 3: HiGHS MILP exact minimum-rank solver
# ---------------------------------------------------------------------------

def solve_cws_milp(
    u_le6: Sequence[int],
    pool: Sequence[int],
    rank_max: int,
    fix_first_zero: bool = True,
    time_limit: float = 60.0,
) -> Dict[str, object]:
    """
    Solve exact MILP over candidate codeword pool P = [c_0, ..., c_{P-1}]:
        min  sum_{j=0}^{P-1} z_j
        s.t. A_{G, P} lambda = 0
             sum_j lambda_j = 1
             0 <= lambda_j <= z_j   (for all j)
             sum_j z_j <= rank_max
             z_j in {0, 1}
             (optional: z_0 = 1 if pool[0] == 0 and fix_first_zero)

    Variables x = [lambda_0..lambda_{P-1}, z_0..z_{P-1}] of length 2*P.
    """
    t0 = time.perf_counter()
    P = len(pool)
    M = len(u_le6)
    A_sign = build_sign_matrix(u_le6, pool)  # (M, P)

    # Objective: minimize sum z_j
    c_obj = np.zeros(2 * P, dtype=np.float64)
    c_obj[P:] = 1.0
    integrality = np.zeros(2 * P, dtype=np.int8)
    integrality[P:] = 1

    lb = np.zeros(2 * P, dtype=np.float64)
    ub = np.ones(2 * P, dtype=np.float64)
    if fix_first_zero and P > 0 and pool[0] == 0:
        lb[P] = 1.0  # z_0 = 1

    # Constraints:
    # 1) A_sign @ lambda == 0  (M rows)
    # 2) sum(lambda) == 1      (1 row)
    # 3) lambda_j - z_j <= 0   (P rows)
    # 4) sum(z_j) <= rank_max  (1 row)
    n_rows = M + 1 + P + 1
    A_mat = np.zeros((n_rows, 2 * P), dtype=np.float64)
    l_con = np.full(n_rows, -np.inf, dtype=np.float64)
    u_con = np.full(n_rows, np.inf, dtype=np.float64)

    # 1) A_sign @ lambda == 0
    A_mat[:M, :P] = A_sign
    l_con[:M] = 0.0
    u_con[:M] = 0.0

    # 2) sum(lambda) == 1
    A_mat[M, :P] = 1.0
    l_con[M] = 1.0
    u_con[M] = 1.0

    # 3) lambda_j - z_j <= 0
    idx = np.arange(P)
    A_mat[M + 1 + idx, idx] = 1.0
    A_mat[M + 1 + idx, P + idx] = -1.0
    u_con[M + 1 : M + 1 + P] = 0.0

    # 4) sum(z_j) <= rank_max
    A_mat[-1, P:] = 1.0
    l_con[-1] = 1.0
    u_con[-1] = float(rank_max)

    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_mat, l_con, u_con),
        options={"time_limit": time_limit, "disp": False},
    )
    elapsed = time.perf_counter() - t0

    out: Dict[str, object] = {
        "pool_size": P,
        "rank_max": rank_max,
        "status": int(res.status),
        "message": res.message,
        "success": bool(res.success),
        "elapsed_sec": elapsed,
    }
    if res.x is not None:
        lam = res.x[:P]
        z = res.x[P:]
        supp = np.nonzero(lam > 1e-8)[0]
        cws = [int(pool[i]) for i in supp]
        wts = [float(lam[i]) for i in supp]
        out["found_rank"] = len(cws)
        out["z_sum"] = float(np.sum(z))
        out["codewords"] = cws
        out["weights"] = wts
        out["exact_audit"] = exact_verify_cws(u_le6, cws, wts)
    return out


def build_structured_pool(
    base_cws: Optional[Sequence[int]],
    pool_size: int,
    seed: int = 20261201,
) -> List[int]:
    """
    Build a candidate codeword pool of size `pool_size` starting with 0,
    all `base_cws` (if provided), Hamming-1 neighbors of `base_cws`, and random fill.
    """
    rng = random.Random(seed)
    pool_set = {0}
    pool: List[int] = [0]

    def add(c: int) -> None:
        if c not in pool_set and len(pool) < pool_size:
            pool_set.add(c)
            pool.append(c)

    if base_cws:
        for c in base_cws:
            add(int(c))
        # Add Hamming-1 neighbors of base_cws
        neighbors = []
        for c in base_cws:
            for b in range(N):
                neighbors.append(int(c) ^ (1 << b))
        rng.shuffle(neighbors)
        for nb in neighbors:
            add(nb)

    while len(pool) < pool_size:
        add(rng.randrange(1, DIM))

    return pool


# ---------------------------------------------------------------------------
# Main CLI
# ---------------------------------------------------------------------------

def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="CWS 13-qubit d=5 graph finder + R=16 MILP calibration + R<=13 MILP search."
    )
    p.add_argument("--max-graphs", type=int, default=15, help="Max d=5 graphs to scan for R=16 support")
    p.add_argument("--d5-restarts", type=int, default=20, help="SA restarts to find d(G)=5 graph")
    p.add_argument("--d5-steps", type=int, default=800, help="SA steps per restart for d(G)=5 graph")
    p.add_argument("--pool-size", type=int, default=128, help="Candidate codeword pool size for MILP")
    p.add_argument("--rank-max", type=int, default=13, help="Target max rank for MILP search (e.g., 13)")
    p.add_argument("--time-limit", type=float, default=60.0, help="MILP time limit in seconds")
    p.add_argument("--seed", type=int, default=20261201, help="Base RNG seed")
    p.add_argument("--out-dir", type=str, default="checkpoints_milp", help="Output directory")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    print("=== Step 1 & 2: Searching for d(G)=5 13-Vertex Graph & Exact R=16 Linear CWS ===")
    rows, mw, u_le6, r16 = find_graph_supporting_r16(
        max_graphs=args.max_graphs,
        d5_restarts=args.d5_restarts,
        d5_steps=args.d5_steps,
        seed=args.seed,
    )
    print(f"Selected graph: min_wt={mw}, |U_<=6|={len(u_le6)}, adj_rows={rows}")

    base_cws: Optional[List[int]] = None
    if r16 is not None:
        basis, cws16 = r16
        base_cws = cws16
        audit16 = exact_verify_cws(u_le6, cws16, [1.0 / 16.0] * 16)
        print(
            f"Direct R=16 linear CWS exact check: verified={audit16['exact_rational_verified']}, "
            f"float_err={audit16['float_max_err']:.2e}, basis={basis}"
        )

        print(f"\n=== Step 3a: MILP Calibration (pool={args.pool_size}, R_max=16) ===")
        cal_pool = build_structured_pool(base_cws, pool_size=args.pool_size, seed=args.seed + 11)
        cal_res = solve_cws_milp(u_le6, cal_pool, rank_max=16, time_limit=args.time_limit)
        print(
            f"MILP Calibration result: success={cal_res['success']}, status={cal_res['status']} "
            f"({cal_res['message']}), found_rank={cal_res.get('found_rank')}, "
            f"t={cal_res['elapsed_sec']:.2f}s"
        )
        if "exact_audit" in cal_res:
            print(f"  Exact rational audit: {cal_res['exact_audit']}")
    else:
        print("Skipping R=16 linear calibration (no R=16 linear CWS found on scanned graphs).")

    print(f"\n=== Step 3b: Target MILP Search (pool={args.pool_size}, R_max={args.rank_max}) ===")
    search_pool = build_structured_pool(base_cws, pool_size=args.pool_size, seed=args.seed + 29)
    res = solve_cws_milp(u_le6, search_pool, rank_max=args.rank_max, time_limit=args.time_limit)
    print(
        f"MILP R<={args.rank_max} result: success={res['success']}, status={res['status']} "
        f"({res['message']}), found_rank={res.get('found_rank')}, t={res['elapsed_sec']:.2f}s"
    )
    if "exact_audit" in res:
        print(f"  Exact rational audit: {res['exact_audit']}")
        stem = f"cws13_milp_R{res['found_rank']}_pool{args.pool_size}"
        (out_dir / f"{stem}.json").write_text(
            json.dumps({"graph_adj_rows": rows, "min_wt": mw, "num_u_le6": len(u_le6), **res}, indent=2),
            encoding="utf-8",
        )
        print(f"  Saved hit to {out_dir / (stem + '.json')}")


if __name__ == "__main__":
    main()
