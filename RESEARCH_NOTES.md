# Research Notes & Verified No-Go Barriers (OQP #35)

## 1. Positive Results (Ready for Publication / Lean 4 Formalization)
1. **R-Decoupling Theorem**: For $N = 2k+1$ and $s \ge N - k$, $\sum_{j=0}^s \binom{N-j}{s-j} \mathfrak{b}_j = 2^{2s-N}\binom{N}{s}$ identically for any $k$-uniform $N$-qubit density matrix, decoupling rank $R$ from the dual LP.
2. **Exact Rational Shadow LP Bounds ($N = 9..41$)**: Reproduces Pandya Prop. II.7 ($4, 9, 8, 23$) and establishes exact rational bounds up to $\mu_{33} \ge 859$ (full LP, formalized in `Oqp35Ame/RankBoundsCert.lean`) and $\mu_{41} \ge 5281$ (canonical basis).
3. **1-Copy Enumerator Tightness at $N = 13$**: Adding complement purity lower bounds, Pauli weight ceilings, and equal-spectrum projector constraints ($\mathfrak{b}_0 = 1/R$) still yields $\mu_{13} \ge 9$, confirming `9` is the exact barrier of 1-copy Shor–Laflamme / Rains linear constraints.
4. **Explicit Analytic MRRW-1 + $R$-Decoupling Bound**: Beats Pandya Prop. G.1 ($0.207519$) with an explicit Christoffel–Darboux kernel, reaching $\log_2(\mu_N)/N \ge 0.4444$ at $N = 401$ (verified in exact `fractions.Fraction` at $N = 25, 33$).

## 2. Documented Experimental No-Go Barriers
1. **AME(13, 26) — CWS Single-Orbit Exclusion**: Exhaustive scan of all 64 circulant graphs on 13 vertices $\times$ 630 $\mathbb{Z}_{13}$ orbits (40,320 equal-weight rank-13 CWS candidates) yields **0** exact 6-uniform states (`search/cws13_search.py`).
2. **AME(13, 26) — $d(G)=5$ Graph State & MILP (`pool=128`)**: Discovered exact $d(G)=5$ graph (`|U_<=6| = 195`) supporting an exact rank-16 linear CWS state (`max_frob_1716 = 1.55e-17`); HiGHS MILP recovers `R=16` in `0.07s` and proves `R <= 13` infeasible within `pool=128` in `0.08s` (`search/cws13_milp.py`).
3. **AME(13, 26) — Warm-Started Non-CWS Rank Compression**: Compressing exact `V_16` via Ky Fan spectral-tail homotopy + PyTorch batched L-BFGS-B (`417` evals) reaches a stationary nonzero local minimum at `R = 15` (`mean_sq_1716 = 1.187e-05`, `max_frob_1716 = 2.027e-02`) and `R = 13` (`mean_sq_1716 = 4.113e-05`, `max_frob_1716 = 4.386e-02`).
4. **AME(8, 4) — Continuous Sinkhorn + Spherical L-BFGS-B Plateaus**: Unconstrained (`131,072` params), $\mathbb{Z}_8 + \mathbb{Z}_4$ (`4,140` params, 7 cut orbits), and $D_8 + \mathbb{Z}_4$ (`2,262` params) all converge to a universal generic-state plateau at `mean_sq_35 ≈ 0.529–0.532`; random $16 \times 16$ block-sparse support (`k=4`) degrades to `0.857`.
