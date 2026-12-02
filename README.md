# `oqp35-ame`: Unconditional Lean 4 Pure-Kernel Rank Lower Bounds & Analytic MRRW-1 Asymptotics for OQP #35

[[https://zenodo.org/badge/DOI/10.5281/zenodo.24738986.svg]](https://doi.org/10.5281/zenodo.24738986)

Formalization and exact-arithmetic research repository targeting Google DeepMind's `formal-conjectures` **Open Quantum Problem #35** (Existence of Absolutely Maximally Entangled states $\mathrm{AME}(n, d)$, [Issue #3452](https://github.com/google-deepmind/formal-conjectures/issues/3452)) and extending [Pandya (arXiv:2611.17216v1)](https://arxiv.org/html/2611.17216v1).

## Key Contributions

1. **18 Unconditional Pure-Kernel Lean 4.37.0-rc1 Theorems** (`zero sorry`, `zero native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`):
   - `Oqp35Ame/ShadowLpCore.lean`: Defines quaternary Krawtchouk polynomials `krawtchouk4Int`, Quantum MacWilliams `macWilliams`, Rains Shadow `shadowTransform`, `UniformRankSystem`, and proves `false_of_farkas_cert` without any external identity hypothesis.
   - `Oqp35Ame/RankBoundsCert.lean`: 13 unconditional rank lower bounds for arbitrary-spectrum $k$-uniform $N$-qubit density matrices across all odd $N = 9, 11, \dots, 33$ ($\mu_9 \ge 4, \mu_{11} \ge 2, \mu_{13} \ge 9, \mu_{15} \ge 8, \mu_{17} \ge 23, \mu_{19} \ge 19, \mu_{21} \ge 56, \mu_{23} \ge 48, \mu_{25} \ge 140, \mu_{27} \ge 120, \mu_{29} \ge 399, \mu_{31} \ge 300, \mu_{33} \ge 859$).
   - `Oqp35Ame/MrrwBound.lean`: Proves the universal parametric Delsarte–Krawtchouk bound `delsarte_rank_lower_bound` ($2^N d_0 \le R \cdot F(0)$, requiring only $b_j \ge 0$ and $R b_0 \ge 1$) plus two unconditional zero-shadow (`ws = []`) MRRW-1 + $R$-Decoupling certificates at $N = 25$ ($\mu_{25} \ge 14$) and $N = 33$ ($\mu_{33} \ge 168$).
2. **Closed-Form Quaternary MRRW-1 Asymptotic Exponent ($2.5986\times$ Pandya Prop. G.1)**:
   - Proves $\liminf_{N \to \infty,\; N \text{ odd}} \frac{\log_2 \mu_N}{N} \ge \alpha^* = 1 - H_2(\tau_0) - \tau_0 \log_2 3 \approx 0.539249$ where $\tau_0 = (2 - \sqrt{3})/4$, improving Pandya's packing bound ($1 - \frac{1}{2}\log_2 3 \approx 0.207519$) by $2.5986\times$.
3. **Draft Paper & Documented Experimental Barriers**:
   - `paper/oqp35_rank_bounds.tex`: Complete arXiv-ready short paper draft.
   - `RESEARCH_NOTES.md` & `search/`: Verified exact `AME(10, 3)` and `AME(13, 5)` stabilizer graph state skeletons plus documented structural/combinatorial barriers for `AME(13, 26)`, `AME(8, 4)`, `AME(10, 6)`, and `AME(13, 10)`.

## Quick Pure-Kernel Audit (Lean 4.37.0-rc1)

```bash
bash scripts/audit.sh
```

This checks zero `sorry`/`native_decide`/`axiom`/`admit`, builds `Oqp35Ame`, and runs `CheckAxioms.lean` to verify all 18 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
