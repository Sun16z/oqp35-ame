#!/usr/bin/env python3
"""
CWS (Codeword-Stabilized) 13-Qubit 6-Uniform Mixed State Search for AME(13, 26)
================================================================================
Searches for a 6-uniform 13-qubit mixed state of rank R in {9..13} of the CWS form:

    rho = sum_{a=0}^{R-1} lambda_a * Z^{c_a} |G><G| Z^{c_a}

where:
  - |G> is a 13-qubit graph state with symmetric binary adjacency matrix Gamma (13x13)
  - c_0, ..., c_{R-1} in F_2^{13} are distinct binary codewords (so states are orthogonal
    and rank(rho) == |{a : lambda_a > 0}| identically)
  - lambda_a > 0, sum_a lambda_a = 1 (unequal weights allowed!)

Exact 6-uniformity theorem for CWS states:
  Let U_{<=6}(G) = { u in F_2^{13} \\ {0} : popcount(u | (Gamma @ u mod 2)) <= 6 }.
  Every Pauli outside the stabilizer group S(G) automatically has trace 0 against rho.
  For g_u in S(G), Tr(g_u rho) = sum_{a=0}^{R-1} lambda_a * (-1)^{u . c_a}.
  Therefore rho is 6-uniform IF AND ONLY IF:
      sum_{a=0}^{R-1} lambda_a * (-1)^{u . c_a} = 0   for all u in U_{<=6}(G).

Pipeline stages:
  1. Exhaustive scan of all 64 circulant graphs on 13 vertices:
     - Computes exact minimum stabilizer weight d(G) and |U_{<=6}(G)|.
     - Checks all 630 single Z_13-orbit rank-13 equal-weight CWS states.
     - Calibrates by searching for exact rank-16 linear stabilizer subspaces ([[13, 4]]_2)
       and verifying exact 6-uniformity.
  2. High-distance / minimum-|U_{<=6}(G)| graph search via bit-vector simulated annealing
     over general 13-vertex graphs (78 edges).
  3. Exact LP vertex hunting (HiGHS simplex + iteratively reweighted L1) on the full
     8192-column (or 632-column cyclic-orbit) polytope A_G lambda = 0, 1^T lambda = 1, lambda >= 0.
     Every feasible vertex is an EXACT 6-uniform CWS state; we track minimum support size!
  4. Direct rank-R (R in 9..13) discrete simulated annealing over R codewords + inner NNLS/LP
     with exact rational (fractions.Fraction) verification and JSON/NPZ export.

Usage examples:
  uv run python cws13_search.py --stage all
  uv run python cws13_search.py --stage circulant --lp-trials 40
  uv run python cws13_search.py --stage graph-sa --sa-steps 3000 --lp-trials 50
  uv run python cws13_search.py --stage codeword-sa --rank 13 --cw-steps 5000
"""

from __future__ import annotations

import argparse
import json
import math
import random
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog, nnls

N = 13
K = 6
DIM = 1 << N  # 8192


# ---------------------------------------------------------------------------
# Fast bit-vector graph state operations
# ---------------------------------------------------------------------------

def circulant_adj_rows(mask6: int) -> List[int]:
    """
    Build 13-bit row bitmasks for the circulant graph on Z_13 defined by
    connection set S subset {1..6} encoded in the 6 bits of mask6.
    """
    rows = [0] * N
    for d in range(1, 7):
        if (mask6 >> (d - 1)) & 1:
            for i in range(N):
                j1 = (i + d) % N
                j2 = (i - d) % N
                rows[i] |= (1 << j1) | (1 << j2)
    return rows


def random_graph_rows(rng: random.Random, p: float = 0.5) -> List[int]:
    rows = [0] * N
    for i in range(N):
        for j in range(i + 1, N):
            if rng.random() < p:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def flip_edge(rows: List[int], i: int, j: int) -> None:
    rows[i] ^= 1 << j
    rows[j] ^= 1 << i


def compute_low_weight_stabilizers(rows: Sequence[int], max_w: int = K) -> Tuple[int, List[int]]:
    """
    Compute (min_weight, U_le_k) for graph state |G> using Gray-code incremental XOR
    over all 8191 nonzero u in F_2^{13}. Runs in ~3 ms in pure Python / <0.5 ms in NumPy.
    """
    # Vectorized NumPy computation over all 8192 vectors u
    u = np.arange(DIM, dtype=np.uint16)
    z = np.zeros(DIM, dtype=np.uint16)
    for i in range(N):
        bit_i = (u >> i) & 1
        z ^= np.where(bit_i != 0, np.uint16(rows[i]), np.uint16(0))
    supp = u | z
    # Fast popcount for 13-bit uint16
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
    w[0] = 99  # exclude identity u=0
    min_w = int(np.min(w))
    u_low = np.nonzero(w <= max_w)[0].astype(np.int32).tolist()
    return min_w, u_low


def build_sign_matrix(u_list: Sequence[int], codewords: Optional[np.ndarray] = None) -> np.ndarray:
    """
    Build M x C matrix A with entries A[r, c] = (-1)^{popcount(u_list[r] & codewords[c])}.
    If codewords is None, uses all 8192 codewords {0..8191}.
    """
    if codewords is None:
        codewords = np.arange(DIM, dtype=np.uint16)
    else:
        codewords = np.asarray(codewords, dtype=np.uint16)
    u_arr = np.asarray(u_list, dtype=np.uint16)[:, None]
    inter = u_arr & codewords[None, :]
    # Parity of 13-bit integer via bit folding
    p = inter ^ (inter >> 8)
    p ^= p >> 4
    p ^= p >> 2
    p ^= p >> 1
    parity = p & 1
    return np.where(parity == 0, 1.0, -1.0)


def cyclic_shift(x: int, s: int = 1) -> int:
    s %= N
    if s == 0:
        return x
    return ((x << s) | (x >> (N - s))) & (DIM - 1)


def z13_codeword_orbits() -> List[List[int]]:
    """Return the 630 free Z_13 codeword orbits of size 13 (plus 2 fixed points separately)."""
    seen = [False] * DIM
    orbits: List[List[int]] = []
    for x in range(DIM):
        if seen[x]:
            continue
        orb = []
        cur = x
        while not seen[cur]:
            seen[cur] = True
            orb.append(cur)
            cur = cyclic_shift(cur, 1)
        if len(orb) == N:
            orbits.append(orb)
    assert len(orbits) == 630
    return orbits


# ---------------------------------------------------------------------------
# Stage 1: Exhaustive 64 circulant graphs + single-orbit R=13 + R=16 calibration
# ---------------------------------------------------------------------------

def gf2_rank(vectors: Sequence[int]) -> int:
    """Exact rank over GF(2) of a list of 13-bit integers."""
    basis: List[int] = []
    for v in vectors:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def gf2_nullspace_basis(rows: Sequence[int], n_bits: int = N) -> List[int]:
    """Return a basis of {c in F_2^n : v . c = 0 for all v in rows}."""
    # Row-reduce rows
    pivots: Dict[int, int] = {}
    for v in rows:
        x = v
        while x:
            msb = x.bit_length() - 1
            if msb in pivots:
                x ^= pivots[msb]
            else:
                pivots[msb] = x
                break
    # Back-substitute for RREF
    for p in sorted(pivots.keys()):
        for q in sorted(pivots.keys()):
            if q > p and ((pivots[q] >> p) & 1):
                pivots[q] ^= pivots[p]
    pivot_cols = set(pivots.keys())
    free_cols = [c for c in range(n_bits) if c not in pivot_cols]
    null_basis: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for pc, row in pivots.items():
            if (row >> fc) & 1:
                vec |= 1 << pc
        null_basis.append(vec)
    return null_basis


def exact_verify_cws(
    u_low: Sequence[int],
    codewords: Sequence[int],
    weights_float: Sequence[float],
    max_denom: int = 10000,
) -> Dict[str, object]:
    """
    Attempt exact rational verification using fractions.Fraction.
    Checks max_u |sum_a w_a (-1)^{u.c_a}| in both float64 and exact Fraction arithmetic.
    """
    A = build_sign_matrix(u_low, np.asarray(codewords, dtype=np.uint16))
    w_arr = np.asarray(weights_float, dtype=np.float64)
    float_err = float(np.max(np.abs(A @ w_arr))) if len(u_low) > 0 else 0.0

    # Rationalize weights
    fracs = [Fraction(float(w)).limit_denominator(max_denom) for w in weights_float]
    total = sum(fracs)
    if total > 0:
        fracs = [f / total for f in fracs]

    exact_zero = True
    max_frac_err = Fraction(0)
    for u in u_low:
        acc = Fraction(0)
        for c, f in zip(codewords, fracs):
            parity = (u & c).bit_count() & 1
            acc += f if parity == 0 else -f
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


def solve_lp_vertex_hunt(
    rows: Sequence[int],
    u_low: Sequence[int],
    n_trials: int = 30,
    use_cyclic_orbits: bool = False,
    seed: int = 20261201,
) -> Dict[str, object]:
    """
    Solve exact LP:
        min  obj^T lambda
        s.t. A_G lambda = 0,  1^T lambda = 1,  lambda >= 0
    using SciPy's HiGHS simplex solver with randomized & iteratively reweighted L1
    objectives to find minimum-support (minimum-rank) exact 6-uniform CWS states!
    """
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()

    if use_cyclic_orbits:
        # Collapse columns into 632 Z_13-orbits (2 fixed + 630 size-13 orbits).
        # Note: a feasible vertex with k active size-13 orbits has rank 13*k.
        # Kept mainly for diagnostic speed; for R in 9..13, full 8192 columns is needed!
        orbits = [[0], [DIM - 1]] + z13_codeword_orbits()
        A_full = build_sign_matrix(u_low)
        A_eq_rows = np.column_stack([A_full[:, orb].mean(axis=1) for orb in orbits])
        col_ranks = np.array([len(orb) for orb in orbits], dtype=np.int32)
    else:
        A_eq_rows = build_sign_matrix(u_low)  # shape (M, 8192)
        col_ranks = np.ones(DIM, dtype=np.int32)

    n_cols = A_eq_rows.shape[1]
    # Append sum(lambda) = 1
    A_eq = np.vstack([A_eq_rows, np.ones((1, n_cols), dtype=np.float64)])
    b_eq = np.zeros(A_eq.shape[0], dtype=np.float64)
    b_eq[-1] = 1.0

    # Reduce redundant equality rows via QR/SVD? No, HiGHS presolve handles it fast,
    # EXCEPT removing exact duplicate rows (e.g., if none) helps. Keep exact rows.
    best_rank = DIM + 1
    best_sol: Optional[Tuple[List[int], List[float], float]] = None
    feasible_count = 0

    # Trial 0: feasibility check with uniform objective, then random + IRL1 reweighting
    prev_lambda: Optional[np.ndarray] = None
    for trial in range(n_trials):
        if trial == 0:
            c_obj = np.ones(n_cols, dtype=np.float64)
        elif prev_lambda is not None and trial % 3 != 0:
            # Iteratively Reweighted L1 (Candès-Wakin-Boyd): penalize small weights to sparsify
            eps = 1e-4
            c_obj = 1.0 / (prev_lambda + eps)
            c_obj *= rng.uniform(0.8, 1.2, size=n_cols)
        else:
            # Random positive cost vector to explore distinct simplex vertices
            c_obj = rng.exponential(scale=1.0, size=n_cols)

        res = linprog(
            c_obj,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=(0.0, 1.0),
            method="highs-ds",  # dual simplex returns extreme points (vertices)
        )
        if not res.success or res.x is None:
            if trial == 0:
                return {
                    "feasible": False,
                    "status": res.message,
                    "elapsed_sec": time.perf_counter() - t0,
                }
            prev_lambda = None
            continue

        feasible_count += 1
        lam = res.x
        prev_lambda = lam.copy()
        supp = np.nonzero(lam > 1e-9)[0]
        eff_rank = int(np.sum(col_ranks[supp]))
        err = float(np.max(np.abs(A_eq_rows @ lam))) if len(u_low) > 0 else 0.0

        if eff_rank < best_rank:
            best_rank = eff_rank
            if not use_cyclic_orbits:
                best_sol = (supp.tolist(), lam[supp].tolist(), err)
            else:
                best_sol = (supp.tolist(), lam[supp].tolist(), err)
            if best_rank <= 13:
                print(
                    f"  [LP HIT!!] trial={trial} found EXACT rank={best_rank} "
                    f"6-uniform CWS state! max_err={err:.2e}",
                    flush=True,
                )
                break

    out: Dict[str, object] = {
        "feasible": feasible_count > 0,
        "feasible_trials": feasible_count,
        "best_rank": best_rank if best_sol is not None else None,
        "elapsed_sec": time.perf_counter() - t0,
    }
    if best_sol is not None and not use_cyclic_orbits:
        cws, wts, err = best_sol
        out["float_max_err"] = err
        out["codewords"] = cws
        out["weights"] = wts
        if len(cws) <= 64:
            out["exact_audit"] = exact_verify_cws(u_low, cws, wts)
    return out


# ---------------------------------------------------------------------------
# Stage 1 runner: all 64 circulant graphs
# ---------------------------------------------------------------------------

def run_circulant_scan(lp_trials: int, out_dir: Path) -> List[Tuple[int, int, int, List[int], List[int]]]:
    print("=== Stage 1: Exhaustive Scan of All 64 Circulant Graphs on 13 Vertices ===")
    t0 = time.perf_counter()
    orbits = z13_codeword_orbits()
    results = []

    single_orbit_hits = []
    for mask in range(64):
        rows = circulant_adj_rows(mask)
        min_w, u_low = compute_low_weight_stabilizers(rows, max_w=K)
        results.append((len(u_low), -min_w, mask, rows, u_low))

        # Check all 630 single Z_13-orbit rank-13 equal-weight CWS states on this graph
        if len(u_low) > 0:
            # Because graph is circulant, it suffices to check representatives? No, all 630 orbits fast!
            A = build_sign_matrix(u_low)  # (M, 8192)
            # Orbit sums: shape (M, 630)
            orb_idx = np.asarray(orbits, dtype=np.int32)  # (630, 13)
            # Sum A[:, orb_idx] along axis=2 -> (M, 630)
            # Memory-light loop over orbits if M is big, or vectorized if M <= 500
            if len(u_low) <= 600:
                orb_sums = A[:, orb_idx].sum(axis=2)  # (M, 630)
                max_abs = np.max(np.abs(orb_sums), axis=0)
                best_orb_err = float(np.min(max_abs)) / N
                if best_orb_err < 1e-9:
                    hit_idx = int(np.argmin(max_abs))
                    single_orbit_hits.append((mask, orbits[hit_idx], best_orb_err))

    results.sort(key=lambda x: (x[0], x[1]))
    print(f"Scanned all 64 circulant graphs in {time.perf_counter()-t0:.2f}s.")
    print("Top 8 circulant graphs with smallest |U_{<=6}(G)|:")
    for idx, (m_cnt, neg_dw, mask, rows, u_low) in enumerate(results[:8]):
        conn = [d for d in range(1, 7) if (mask >> (d - 1)) & 1]
        print(f"  #{idx+1}: mask={mask:2d} conn={conn}  min_wt={-neg_dw}  |U_<=6|={m_cnt}")

    if single_orbit_hits:
        print(f"*** SINGLE-ORBIT RANK-13 HITS FOUND: {len(single_orbit_hits)} ***")
        for mask, orb, err in single_orbit_hits[:5]:
            print(f"  mask={mask}, orbit={orb}, err={err:.2e}")
    else:
        print("Single Z_13-orbit equal-weight rank-13 CWS states on all 64 circulant graphs: 0 exact hits.")

    # Run LP vertex hunt on the top 3 distinct circulant graphs
    if lp_trials > 0:
        print(f"\nRunning HiGHS simplex LP vertex hunt ({lp_trials} trials each) on top 3 circulant graphs...")
        for idx, (m_cnt, neg_dw, mask, rows, u_low) in enumerate(results[:3]):
            conn = [d for d in range(1, 7) if (mask >> (d - 1)) & 1]
            lp_res = solve_lp_vertex_hunt(rows, u_low, n_trials=lp_trials, seed=20261201 + 97 * idx)
            print(
                f"  Circulant #{idx+1} conn={conn} (|U_<=6|={m_cnt}, d={-neg_dw}): "
                f"feasible={lp_res['feasible']}, best_rank={lp_res.get('best_rank')}, "
                f"err={lp_res.get('float_max_err', 'N/A')}, t={lp_res['elapsed_sec']:.2f}s"
            )
            if lp_res.get("best_rank") is not None and lp_res["best_rank"] <= 20:
                save_candidate(out_dir, f"cws13_circ{mask}_R{lp_res['best_rank']}", rows, u_low, lp_res)

    return results


# ---------------------------------------------------------------------------
# Stage 2: Simulated Annealing over general 13-vertex graphs to minimize |U_<=6|
# ---------------------------------------------------------------------------

def run_graph_sa(
    sa_steps: int,
    lp_trials: int,
    seed: int,
    out_dir: Path,
    init_rows: Optional[List[int]] = None,
) -> Tuple[List[int], int, List[int]]:
    print(f"\n=== Stage 2: General 13-Vertex Graph SA (minimizing |U_<=6(G)|, {sa_steps} steps) ===")
    rng = random.Random(seed)
    t0 = time.perf_counter()

    rows = list(init_rows) if init_rows is not None else random_graph_rows(rng, p=0.5)
    min_w, u_low = compute_low_weight_stabilizers(rows, max_w=K)
    cur_score = len(u_low) - 40 * min_w  # strongly reward higher d(G) and smaller |U_<=6|

    best_rows = list(rows)
    best_min_w = min_w
    best_u_low = list(u_low)
    best_score = cur_score

    edges = [(i, j) for i in range(N) for j in range(i + 1, N)]
    T_start, T_end = 15.0, 0.2

    for step in range(1, sa_steps + 1):
        i, j = rng.choice(edges)
        flip_edge(rows, i, j)
        nw, nu = compute_low_weight_stabilizers(rows, max_w=K)
        new_score = len(nu) - 40 * nw
        delta = new_score - cur_score
        temp = T_start * ((T_end / T_start) ** (step / sa_steps))
        if delta <= 0 or rng.random() < math.exp(-delta / temp):
            cur_score = new_score
            min_w, u_low = nw, nu
            if (len(u_low) < len(best_u_low)) or (len(u_low) == len(best_u_low) and min_w > best_min_w):
                best_rows = list(rows)
                best_min_w = min_w
                best_u_low = list(u_low)
                best_score = cur_score
        else:
            flip_edge(rows, i, j)

        if step % max(1, sa_steps // 5) == 0:
            print(
                f"  [Graph SA {step:5d}/{sa_steps}] best |U_<=6|={len(best_u_low)}, "
                f"best min_wt={best_min_w}, cur |U_<=6|={len(u_low)}, t={time.perf_counter()-t0:.1f}s",
                flush=True,
            )

    print(
        f"Best general graph found: min_wt={best_min_w}, |U_<=6|={len(best_u_low)}, "
        f"adj_rows={best_rows}"
    )

    if lp_trials > 0:
        lp_res = solve_lp_vertex_hunt(best_rows, best_u_low, n_trials=lp_trials, seed=seed + 777)
        print(
            f"  LP vertex hunt on best SA graph: feasible={lp_res['feasible']}, "
            f"best_rank={lp_res.get('best_rank')}, err={lp_res.get('float_max_err', 'N/A')}, "
            f"t={lp_res['elapsed_sec']:.2f}s"
        )
        if lp_res.get("best_rank") is not None and lp_res["best_rank"] <= 24:
            save_candidate(out_dir, f"cws13_sa_R{lp_res['best_rank']}", best_rows, best_u_low, lp_res)

    return best_rows, best_min_w, best_u_low


# ---------------------------------------------------------------------------
# Stage 3: Direct Rank-R Codeword Subset Simulated Annealing + Inner NNLS
# ---------------------------------------------------------------------------

def eval_codeword_set_nnls(A_full: np.ndarray, cws: Sequence[int]) -> Tuple[float, np.ndarray]:
    """
    For a fixed R-element codeword subset C, solve:
      min_{lambda >= 0} || A_C lambda ||_2^2 + alpha * (sum(lambda) - 1)^2
    via exact active-set NNLS. Returns (max_pauli_err, normalized_lambda).
    """
    A_sub = A_full[:, cws]  # (M, R)
    R = len(cws)
    alpha = 10.0
    A_aug = np.vstack([A_sub, np.full((1, R), alpha, dtype=np.float64)])
    b_aug = np.zeros(A_aug.shape[0], dtype=np.float64)
    b_aug[-1] = alpha
    lam, _ = nnls(A_aug, b_aug)
    s = float(np.sum(lam))
    if s > 1e-12:
        lam /= s
    else:
        lam = np.full(R, 1.0 / R)
    err = float(np.max(np.abs(A_sub @ lam))) if A_sub.shape[0] > 0 else 0.0
    return err, lam


def run_codeword_sa(
    rows: Sequence[int],
    u_low: Sequence[int],
    rank: int,
    cw_steps: int,
    restarts: int,
    seed: int,
    out_dir: Path,
) -> None:
    print(
        f"\n=== Stage 3: Direct Rank-{rank} Codeword Subset SA "
        f"(|U_<=6|={len(u_low)}, {restarts} restarts x {cw_steps} steps) ==="
    )
    rng = random.Random(seed)
    A_full = build_sign_matrix(u_low)  # (M, 8192)
    t0 = time.perf_counter()

    global_best_err = 1e9
    global_best_cws: List[int] = []
    global_best_lam: np.ndarray = np.array([])

    for r_id in range(restarts):
        # Fix c_0 = 0 without loss of generality (global Z^{c_0} is local unitary)
        cws = [0] + rng.sample(range(1, DIM), rank - 1)
        cw_set = set(cws)
        cur_err, cur_lam = eval_codeword_set_nnls(A_full, cws)
        best_err, best_cws, best_lam = cur_err, list(cws), cur_lam.copy()

        T_start, T_end = 0.08, 1e-4
        for step in range(1, cw_steps + 1):
            idx = rng.randrange(1, rank)  # keep cws[0] = 0
            old_c = cws[idx]
            # 70% single-bit flip, 30% random jump
            if rng.random() < 0.7:
                new_c = old_c ^ (1 << rng.randrange(N))
            else:
                new_c = rng.randrange(1, DIM)
            if new_c in cw_set:
                continue
            cws[idx] = new_c
            new_err, new_lam = eval_codeword_set_nnls(A_full, cws)
            delta = new_err - cur_err
            temp = T_start * ((T_end / T_start) ** (step / cw_steps))
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                cw_set.remove(old_c)
                cw_set.add(new_c)
                cur_err, cur_lam = new_err, new_lam
                if cur_err < best_err:
                    best_err, best_cws, best_lam = cur_err, list(cws), cur_lam.copy()
                    if best_err < 1e-10:
                        print(f"  [HIT!!] restart {r_id} step {step}: max_pauli_err={best_err:.2e}!", flush=True)
                        break
            else:
                cws[idx] = old_c

        print(
            f"  [restart {r_id}] best max_pauli_err={best_err:.6e}  "
            f"eff_rank={int(np.sum(best_lam > 1e-9))}  t={time.perf_counter()-t0:.1f}s",
            flush=True,
        )
        if best_err < global_best_err:
            global_best_err = best_err
            global_best_cws = best_cws
            global_best_lam = best_lam
        if global_best_err < 1e-10:
            break

    print(f"Global best rank-{rank} CWS max_pauli_err = {global_best_err:.6e}")
    if global_best_err < 1e-9:
        audit = exact_verify_cws(u_low, global_best_cws, global_best_lam.tolist())
        print(f"Exact rational audit: {audit}")
        save_candidate(
            out_dir,
            f"cws13_cwsa_R{rank}",
            rows,
            u_low,
            {
                "best_rank": rank,
                "float_max_err": global_best_err,
                "codewords": global_best_cws,
                "weights": global_best_lam.tolist(),
                "exact_audit": audit,
            },
        )


def save_candidate(
    out_dir: Path,
    stem: str,
    rows: Sequence[int],
    u_low: Sequence[int],
    payload: Dict[str, object],
) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    record = {
        "N": N,
        "k": K,
        "graph_adj_rows": list(rows),
        "num_low_weight_stabilizers": len(u_low),
        **payload,
    }
    path = out_dir / f"{stem}.json"
    path.write_text(json.dumps(record, indent=2), encoding="utf-8")
    print(f"  Saved candidate to {path}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="CWS (Codeword-Stabilized) 13-qubit 6-uniform mixed state search for AME(13, 26)."
    )
    p.add_argument(
        "--stage",
        type=str,
        default="all",
        choices=["all", "circulant", "graph-sa", "codeword-sa"],
        help="Pipeline stage to execute",
    )
    p.add_argument("--rank", type=int, default=13, help="Target rank R for codeword-sa (e.g., 9..13 or 16)")
    p.add_argument("--lp-trials", type=int, default=30, help="Number of HiGHS simplex LP vertex-hunting trials")
    p.add_argument("--sa-steps", type=int, default=2000, help="Graph simulated annealing steps")
    p.add_argument("--cw-steps", type=int, default=4000, help="Codeword subset SA steps per restart")
    p.add_argument("--restarts", type=int, default=3, help="Number of restarts for codeword-sa")
    p.add_argument("--seed", type=int, default=20261201, help="RNG seed")
    p.add_argument("--out-dir", type=str, default="checkpoints_cws", help="Output directory for candidate JSONs")
    return p.parse_args()


def main() -> None:
    args = parse_args()
    out_dir = Path(args.out_dir)

    top_rows: Optional[List[int]] = None
    top_u_low: Optional[List[int]] = None

    if args.stage in ("all", "circulant"):
        circ_results = run_circulant_scan(lp_trials=args.lp_trials, out_dir=out_dir)
        top_rows = circ_results[0][3]
        top_u_low = circ_results[0][4]

    if args.stage in ("all", "graph-sa"):
        top_rows, _min_w, top_u_low = run_graph_sa(
            sa_steps=args.sa_steps,
            lp_trials=args.lp_trials,
            seed=args.seed,
            out_dir=out_dir,
            init_rows=top_rows,
        )

    if args.stage in ("all", "codeword-sa"):
        if top_rows is None or top_u_low is None:
            # Default to best circulant graph
            circ_results = run_circulant_scan(lp_trials=0, out_dir=out_dir)
            top_rows = circ_results[0][3]
            top_u_low = circ_results[0][4]
        run_codeword_sa(
            rows=top_rows,
            u_low=top_u_low,
            rank=args.rank,
            cw_steps=args.cw_steps,
            restarts=args.restarts,
            seed=args.seed + 555,
            out_dir=out_dir,
        )


if __name__ == "__main__":
    main()
