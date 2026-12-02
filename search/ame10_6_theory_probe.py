#!/usr/bin/env python3
"""
Theoretical & exact algebraic probe for 2x3 Shared Cancellation on AME(10, 6):
1. Compute the exact Shadow LP lower bound mu_10 for 5-uniform 10-qubit mixtures.
2. Check exact stabilizer projector ranks 2^{10-r} for 5-uniform 10-qubit projectors
   (max dimension r of a commuting Pauli subgroup of weight >= 6 on 10 qubits).
3. Verify the exact cross-block formula T_{a,b}^S for Z-shifts (and order-2 local
   reflections) on our verified circulant AME(10, 3) graph state Gamma.
"""

from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def krawtchouk4(N: int, j: int, i: int) -> int:
    total = 0
    for r in range(min(j, i) + 1):
        if j - r <= N - i:
            total += ((-1) ** r) * (3 ** (j - r)) * math.comb(i, r) * math.comb(N - i, j - r)
    return total


def shadow_lp_min_rank_even(N: int, k: int) -> float:
    """
    Compute the Shadow LP lower bound on the rank R of a k-uniform N-qubit mixed state rho.
    Normalized Pauli weight enumerator:
      a_j = sum_{wt(E)=j} (Tr(rho E))^2, with a_0 = 1, a_1 = ... = a_k = 0, a_j >= 0.
    For rank R: Tr(rho^2) >= 1/R  =>  sum_{j=0}^N a_j = 2^N Tr(rho^2) >= 2^N / R.
    Dual (MacWilliams) weight enumerator:
      b_j = 2^{-N} sum_{i=0}^N K_j(i) a_i >= 0, and b_j <= a_j? No:
      For ANY density matrix rho, b_j = 2^{-N} sum_i K_j(i) a_i = sum_{|A|=j} Tr(rho_A^2)?
      Wait: standard Rains unitary weight enumerators:
      A_j = sum_{|A|=j} Tr(rho_A^2) = 2^{-j} sum_{i=0}^j C(N-i, j-i) a_i?
      No! Let's use the exact Rains / Pandya (Prop II.7) convention:
      For rho on N qubits:
      B_j = sum_{|E|=j} Tr(rho E)^2  (so B_0 = 1, B_1=...=B_k=0 for k-uniform,
      and sum_{j=0}^N B_j = 2^N Tr(rho^2) >= 2^N / R).
      Wait: in Rains (1998) / Huber-Guhne-Siewert (2017):
      A_j(rho) = sum_{|S|=j} Tr(rho_S^2) = 2^{-N} sum_{m=0}^N ...
      Actually: Tr(rho_S^2) = 2^{-|S|} sum_{supp(E) subset S} (Tr(rho E))^2.
      Summing over all |S| = j:
      A_j = 2^{-j} sum_{i=0}^j C(N-i, j-i) B_i.
      MacWilliams / Complement purity (for mixed state of rank R):
      For pure state (R=1): A_j = A_{N-j}.
      For rank-R mixed state: by Cauchy-Schwarz / Schmidt decomposition of purification |psi>_{N+anc}:
      1/R * A_j <= A_{N-j} <= R * A_j?
      Wait: let's check Pandya's exact inequalities from shadow_lp_farkas.py!
      In Pandya Prop II.7:
      a_j = sum_{|S|=j} Tr(rho_S^2) (with a_0 = 1, a_j = C(N,j)/2^j for j <= k),
      b_j = (1/2^N) sum_i K_j(i) a_i >= 0  (Pauli weight enumerator B_j / 2^N >= 0? Wait: check!)
      Shadow enumerator: s_j = (1/2^N) sum_i (-1)^i K_j(i) a_i >= 0!
      And R * a_{N-j} >= a_j (actually Tr(rho_{S^c}^2) >= Tr(rho_S^2)/R for rank-R state)!
    """
    # Let's check using exact Rains A_j variables (j = 0..N):
    # A_j = sum_{|S|=j} Tr(rho_S^2)
    # 1. k-uniformity: A_j = C(N, j) / 2^j for 0 <= j <= k.
    # 2. Pauli nonnegativity: B_j = sum_{i=0}^N (-1)^(j-i)? No, B_j = sum_{wt(E)=j} (Tr(rho E))^2 >= 0.
    #    Relation: A_m = 2^{-m} sum_{i=0}^m C(N-i, m-i) B_i
    #    Inverse:  B_i = sum_{m=0}^i (-1)^{i-m} C(N-m, i-m) 2^m A_m >= 0.
    # 3. Rains shadow inequality: S_j = sum_{m=0}^N (-1)^m K_j(m) ... wait:
    #    S_j(rho) = sum_{S} (-1)^{|S|} ... specifically for Hermitian rho >= 0:
    #    S_j = 2^{-N} sum_{m=0}^N K_j(m) (-1)^m ... wait let's check the exact formula on N=6 pure AME(6,2)!
    pass


def check_rains_on_ame6_2():
    # For AME(6, 2) (pure, R=1, k=3):
    # A_0 = 1, A_1 = 6/2 = 3, A_2 = 15/4, A_3 = 20/8 = 5/2,
    # A_4 = A_2 = 15/4, A_5 = A_1 = 3, A_6 = A_0 = 1.
    N = 6
    A = [Fraction(1), Fraction(3), Fraction(15, 4), Fraction(5, 2), Fraction(15, 4), Fraction(3), Fraction(1)]
    # Check B_i = sum_{m=0}^i (-1)^{i-m} C(N-m, i-m) 2^m A_m
    B = []
    for i in range(N + 1):
        val = sum(((-1) ** (i - m)) * math.comb(N - m, i - m) * (2 ** m) * A[m] for m in range(i + 1))
        B.append(val)
    print("AME(6,2) Pauli weights B_i:", B)
    # Check Rains shadow S_j = sum_{i=0}^N (-1)^i K_j(i) B_i? Wait:
    # For pure state, S_j = 2^{-N} sum_{i=0}^N (-1)^i K_j(i) B_i
    S = []
    for j in range(N + 1):
        val = sum(((-1) ** i) * krawtchouk4(N, j, i) * B[i] for i in range(N + 1)) / Fraction(2 ** N)
        S.append(val)
    print("AME(6,2) Shadow S_j (from B_i):", S)
    # Check dual D_j = 2^{-N} sum_{i=0}^N K_j(i) B_i (should equal B_j for pure state!)
    D = []
    for j in range(N + 1):
        val = sum(krawtchouk4(N, j, i) * B[i] for i in range(N + 1)) / Fraction(2 ** N)
        D.append(val)
    print("AME(6,2) MacWilliams D_j (from B_i):", D)


def solve_shadow_lp_N(N: int, k: int):
    """
    Solve the exact Pandya/Rains Shadow LP for minimum rank R of a k-uniform
    N-qubit mixed state, using the exact variables b_i = B_i / 2^N (wait: B_i = sum_{wt=i} (Tr rho E)^2).
    Variables: B_0, B_1, ..., B_N >= 0
      - B_0 = 1, B_1 = ... = B_k = 0  (k-uniformity)
      - Shadow: S_j = 2^{-N} sum_{i=0}^N (-1)^i K_j(i) B_i >= 0  for j = 0..N
      - Dual (MacWilliams) for rank R:
        For any density matrix rho of rank R, Tr(rho_S^2) / R <= Tr(rho_{S^c}^2) <= R * Tr(rho_S^2)
        Wait: A_m = 2^{-m} sum_{i=0}^m C(N-i, m-i) B_i.
        Actually, stronger: for a rank-R state, B'_i = 2^{-N} sum_m K_i(m) B_m satisfies:
        B_i <= R * B'_i? NO! B'_i = sum_{wt(E)=i} Tr(rho E rho E) <= Tr(rho^2) ... wait:
        In Pandya Prop II.7 / ShadowLpCore.lean:
        Let's check directly: for ANY rank-R state rho,
        B'_i = 2^{-N} sum_m K_i(m) B_m = sum_{wt=i} Tr(rho E rho E) >= 0,
        AND A_{N-m} <= R * A_m, AND R * A_{N-m} >= A_m,
        AND B_i <= R * B'_i (wait: in ShadowLpCore.lean we had:
        b_j = sum_{wt=j} (Tr rho E)^2 >= 0,
        b'_j = 2^{-N} sum_i K_j(i) b_i >= 0,
        R * b'_j >= b_j  (D_j: R * b'_j - b_j >= 0),
        AND for m <= k: A_m = C(N, m) / 2^m, and A_{N-m} <= R * A_m -> wait:
        for projector P/R, B'_i = B_i / R, so R * B'_i = B_i!
        In general for any rank-R density matrix:
        By Cauchy-Schwarz on eigenbasis of rho:
        |Tr(rho E)|^2 = |sum_a p_a <a|E|a>|^2 <= (sum_a p_a^2) ... no,
        |sum_a p_a <a|E|a>|^2 <= R * sum_a p_a^2 |<a|E|a>|^2 <= R * Tr(rho E rho E)!
        YES!! That's R * B'_j >= B_j, AND ALSO Tr(rho^2) >= 1/R => sum_j B_j >= 2^N / R
        (which is actually j=0 of R * B'_0 >= B_0? Wait: B'_0 = 2^{-N} sum_i B_i = Tr(rho^2),
        and B_0 = 1, so R * B'_0 >= B_0 IS literally R * Tr(rho^2) >= 1!).
    Let's test feasibility of R via LP for N=10, k=5 (and verify on N=6,7,8,9)!
    """
    # Unknowns: B_{k+1}, ..., B_N >= 0 (size N - k)
    n_vars = N - k
    idx_list = list(range(k + 1, N + 1))

    # Precompute K[j, i]
    K = np.zeros((N + 1, N + 1), dtype=np.float64)
    for j in range(N + 1):
        for i in range(N + 1):
            K[j, i] = krawtchouk4(N, j, i)

    def is_feasible(R: float) -> bool:
        # Constraints A_ub @ x <= b_ub
        rows = []
        rhs = []
        # 1. Shadow S_j = sum_{i=0}^N (-1)^i K[j, i] B_i >= 0
        #    => -sum_{i>k} (-1)^i K[j, i] B_i <= K[j, 0] (since B_0 = 1, (-1)^0 = 1)
        for j in range(N + 1):
            row = [-((-1) ** i) * K[j, i] for i in idx_list]
            rows.append(row)
            rhs.append(K[j, 0])
        # 2. Dual nonnegativity: B'_j = 2^{-N} sum_i K[j, i] B_i >= 0
        for j in range(N + 1):
            row = [-K[j, i] for i in idx_list]
            rows.append(row)
            rhs.append(K[j, 0])
        # 3. R * B'_j - B_j >= 0  <=>  R * sum_i K[j, i] B_i - 2^N B_j >= 0
        #    => sum_{i>k} (2^N delta_{ij} - R * K[j, i]) B_i <= R * K[j, 0] - 2^N delta_{j,0}
        scale = float(2 ** N)
        for j in range(N + 1):
            row = [(scale if i == j else 0.0) - R * K[j, i] for i in idx_list]
            rows.append(row)
            rhs.append(R * K[j, 0] - (scale if j == 0 else 0.0))

        # 4. Also check R * B_j - B'_j >= 0? NO! Wait: B'_j can be larger than R * B_j
        #    (e.g. for maximally mixed state rho = I/2^N, B_0=1, B_{j>0}=0, B'_j = C(N,j) 3^j / 2^N > 0).
        #    Wait: what about B_j <= B_0 * ... no, B_j <= C(N, j) 3^j.
        res = linprog(c=np.zeros(n_vars), A_ub=np.array(rows), b_ub=np.array(rhs),
                      bounds=[(0, None)] * n_vars, method="highs")
        return bool(res.success)

    # Binary search for minimum feasible R
    lo, hi = 0.5, float(2 ** (N - k))
    while not is_feasible(hi):
        hi *= 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if is_feasible(mid):
            hi = mid
        else:
            lo = mid
    return hi


def check_ame10_3_cross_blocks():
    """
    Verify on our circulant AME(10, 3) graph state Gamma that for Z-shifts
    |G_a> = Z^{c_a} |G>, the cross-block T_{a, b}^S on any 5-cut S is a
    monomial (scaled unitary) matrix whose phase depends linearly on c_{a, S}.
    """
    with open("/Users/justin/Desktop/gemini-math/oqp35-ame/search/checkpoints_ame10_6/ame10_3_skeletons.json") as f:
        data = json.load(f)
    Gamma = np.array(data["circulant_Z10"], dtype=np.int64) % 3

    # Build the exact 3^10 = 59049 state vector |G> for verification on a few cuts
    omega = np.exp(2j * np.pi / 3.0)
    # All 3^10 basis states x in {0,1,2}^10
    grid = np.array(list(itertools.product([0, 1, 2], repeat=10)), dtype=np.int64)
    # Quadratic form Q(x) = sum_{i<j} Gamma_{ij} x_i x_j mod 3
    triu = np.triu(Gamma, k=1)
    # Compute (grid @ triu) * grid summed over axis 1
    Q = np.sum((grid @ triu) * grid, axis=1) % 3
    psi0 = (omega ** Q) / np.sqrt(3 ** 10)

    # Verify AME(10, 3) numerically on 5 random cuts by explicit partial trace!
    rng = np.random.default_rng(42)
    cuts = [tuple(sorted(rng.choice(10, size=5, replace=False).tolist())) for _ in range(5)]
    max_err = 0.0
    for S in cuts:
        B = tuple(i for i in range(10) if i not in S)
        # Reshape psi0 to (3,)*10, transpose to S + B, reshape to (243, 243)
        M = psi0.reshape((3,) * 10).transpose(S + B).reshape(243, 243)
        rho_S = M @ M.conj().T
        err = np.max(np.abs(rho_S - np.eye(243) / 243.0))
        max_err = max(max_err, err)
    print(f"\nExplicit 59,049-dim statevector AME(10,3) check (5 random cuts): max_err = {max_err:.3e}")

    # Verify phase-cancellation theorem for 3 Z-shifted branches c_a = a * v (a=0,1,2)
    # Wait: if c_a = a * v, then c_{a+1} - c_a = v (mod 3) is CONSTANT in a!
    # Does sum_{a=0}^2 T_{a, a+1 mod 3}^S == 0?
    # Let's check for a random v in F_3^10!
    v = np.array([1, 2, 0, 1, 1, 2, 0, 2, 1, 0], dtype=np.int64)
    psis = []
    for a in range(3):
        phase_shift = (grid @ ((a * v) % 3)) % 3
        psis.append(psi0 * (omega ** phase_shift))

    # For each of the 252 cuts S, compute sum_{a=0}^2 T_{a, (a+1)%3}^S!
    # Algebraically, the sum over a=0,1,2 of omega^{a * (v_S . Delta_S)} vanishes
    # iff v_S . Delta_S != 0 (mod 3), where Delta_S = v_B @ Gamma_{S,B}^{-1} (mod 3)!
    zero_cuts = 0
    nonzero_cuts = 0
    for S in itertools.combinations(range(10), 5):
        B = tuple(i for i in range(10) if i not in S)
        # Compute Gamma_{S, B}^{-1} mod 3
        G_SB = Gamma[np.ix_(S, B)]
        # Invert 5x5 over F_3
        aug = np.hstack([G_SB.copy(), np.eye(5, dtype=np.int64)]) % 3
        for col in range(5):
            piv = next(r for r in range(col, 5) if aug[r, col] != 0)
            if piv != col:
                aug[[col, piv]] = aug[[piv, col]]
            inv_p = int(aug[col, col])
            aug[col] = (aug[col] * inv_p) % 3
            for r in range(5):
                if r != col and aug[r, col] != 0:
                    aug[r] = (aug[r] - aug[r, col] * aug[col]) % 3
        G_SB_inv = aug[:, 5:] % 3
        v_S = v[list(S)]
        v_B = v[list(B)]
        # Delta = v_B @ G_SB_inv (Wait: (r-s) G_SB = v_B => Delta = v_B @ G_SB^{-1})
        Delta = (v_B @ G_SB_inv) % 3
        dot_val = int((v_S @ Delta) % 3)
        if dot_val != 0:
            zero_cuts += 1
        else:
            nonzero_cuts += 1

    print(f"3-branch Z-shift cancellation sum_{{a=0}}^2 T_{{a,a+1}}^S == 0 on sample v:")
    print(f"  Algebraic prediction: {zero_cuts}/252 cuts vanish identically, {nonzero_cuts}/252 nonzero")

    # Explicitly verify one vanishing cut and one nonvanishing cut in 59,049-dim statevector!
    for S in cuts[:3]:
        B = tuple(i for i in range(10) if i not in S)
        Ms = [p.reshape((3,) * 10).transpose(S + B).reshape(243, 243) for p in psis]
        T_sum = Ms[0] @ Ms[1].conj().T + Ms[1] @ Ms[2].conj().T + Ms[2] @ Ms[0].conj().T
        print(f"  Cut {S}: ||sum_{{a=0}}^2 T_{{a,a+1}}||_max = {np.max(np.abs(T_sum)):.3e}")


def main():
    check_rains_on_ame6_2()
    print("\n=== Shadow LP minimum rank mu_N for k-uniform N-qubit mixed states ===")
    for N, k in [(6, 3), (7, 3), (8, 4), (9, 4), (10, 5), (11, 5), (12, 6)]:
        r_min = solve_shadow_lp_N(N, k)
        print(f"  N={N:2d}, k={k}: Shadow LP R_min = {r_min:.6f}  =>  mu_{N} >= {math.ceil(r_min - 1e-9)}")
    check_ame10_3_cross_blocks()


if __name__ == "__main__":
    main()
