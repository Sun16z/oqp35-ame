# `oqp35-ame`: Lean 4 Pure-Kernel Rank Lower Bounds & Delsarte/MRRW-1 Asymptotics for OQP #35

[[https://zenodo.org/badge/DOI/10.5281/zenodo.24738986.svg]](https://doi.org/10.5281/zenodo.24738986)

Formalization and exact-arithmetic research repository targeting Google DeepMind's `formal-conjectures` **Open Quantum Problem #35** (Existence of Absolutely Maximally Entangled states $\mathrm{AME}(n, d)$, [Issue #3452](https://github.com/google-deepmind/formal-conjectures/issues/3452)) and extending [Pandya (arXiv:2611.17216v1)](https://arxiv.org/html/2611.17216v1).

## Key Contributions

1. **26 Pure-Kernel Lean 4.37.0-rc1 Theorems** (`zero sorry`, `zero native_decide`, `zero axiom`, standard axioms `[propext, Classical.choice, Quot.sound]`):
   - **End-to-End Complex Hilbert-Space Proof of Pandya's `AME(13, 26)` (`arXiv:2612.00509v1`, §IV.4)**:
     - `Oqp35Ame/Ame13_26Core.lean`: Defines the Paley graph `G13`, bipartite Cauchy matrix `C13`, mixed-phase coupling `B13`, and 13th root of unity `omega13`; proves exact $Q$-equivariance (`G13_q_equiv`, `C13_q_equiv`, `B13_q_equiv`, **0 axioms**) and `binary_phase_prod_eq_zero`.
     - `Oqp35Ame/Ame13_26Cert.lean`: Verifies all 292 $Q$-orbit certificates (`all_292_orbits_cert_ok`) and proves they cover all $\binom{13}{6} = 1,716$ 6-party cuts (`all_1716_cuts_covered`, **0 axioms**).
     - `Oqp35Ame/Ame13_26Bridge.lean`: Bridges the finite-field orbit certificates directly to the explicit $26^{13}$-dimensional complex pure statevector `pandyaState` in $(\mathbb{C}^{26})^{\otimes 13}$, proving `pandya_ame13_26_unit_norm` ($\sum_{x,y} \|\psi(x,y)\|^2 = 1$) and `pandya_ame13_26_is_ame` ($\rho_A = 26^{-6} I$ on EVERY 6-party cut $A \subset \mathrm{Fin}\, 13$).
   - **18 Unconditional Shadow LP & MRRW-1 Rank Lower Bound Theorems** (verified directly from the linear `UniformRankSystem` hypotheses of Pandya App. F.2):
     - `Oqp35Ame/ShadowLpCore.lean`: Defines quaternary Krawtchouk polynomials `krawtchouk4Int`, Quantum MacWilliams `macWilliams`, Rains Shadow `shadowTransform`, `UniformRankSystem`, and proves `false_of_farkas_cert` inside the kernel without external Farkas-identity assumptions.
     - `Oqp35Ame/RankBoundsCert.lean`: 13 finite rank lower bounds across all odd $N = 9, 11, \dots, 33$ ($\mu_9 \ge 4, \mu_{11} \ge 2, \mu_{13} \ge 9, \mu_{15} \ge 8, \mu_{17} \ge 23, \mu_{19} \ge 19, \mu_{21} \ge 56, \mu_{23} \ge 48, \mu_{25} \ge 140, \mu_{27} \ge 120, \mu_{29} \ge 399, \mu_{31} \ge 300, \mu_{33} \ge 859$).
     - `Oqp35Ame/MrrwBound.lean`: Proves the parametric Delsarte–Krawtchouk reduction `delsarte_rank_lower_bound` ($2^N d_0 \le R \cdot F(0)$, requiring only $b_j \ge 0$ and $R b_0 \ge 1$) plus two zero-shadow (`ws = []`) MRRW-1 + $R$-Decoupling certificates at $N = 25$ ($\mu_{25} \ge 14$) and $N = 33$ ($\mu_{33} \ge 168$).
2. **Direct Reduction to Classical Quaternary Delsarte LP & MRRW-1 Exponent**:
   - Establishes $\mu_N \ge 2^N / A_4^{\mathrm{LP}}(N, k+1)$: Pandya's Prop. G.1 has the same asymptotic exponent as the quaternary Hamming (sphere-packing) bound ($\frac{1}{2}\log_2 3 \approx 0.792481 \implies 0.207519$), while inserting the quaternary MRRW-1 bound of Aaltonen (1979) / MRRW (1977) ($\approx 0.460751$) raises the asymptotic exponent to $\alpha^* = 1 - H_2(\tau_0) - \tau_0 \log_2 3 \approx 0.539249$ ($\tau_0 = (2 - \sqrt{3})/4$).
3. **Paper & Documented Experimental Barriers**:
   - `paper/oqp35_rank_bounds.tex` & `paper/oqp35_rank_bounds.pdf`: Short paper with full proof sketch and Ashikhmin–Litsyn (1999) comparison.
   - `RESEARCH_NOTES.md` & `search/`: Verified exact `AME(10, 3)` and `AME(13, 5)` stabilizer graph state skeletons, 3-layer relaxation barriers for $\mu_{13}, \mu_{17}$ and `AME(8, 4)` (Shadow LP, Terwilliger/Symplectic SPO SDP, Rains 3-copy $S_3$ LP), plus $F_{78}$-invariant and $\mathbb{Z}_4^8$ cubic-phase probes.

## Quick Pure-Kernel Audit (Lean 4.37.0-rc1)

```bash
bash scripts/audit.sh
```

This checks zero `sorry`/`native_decide`/`axiom`/`admit`, builds `Oqp35Ame`, and runs `CheckAxioms.lean` to verify all 26 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
