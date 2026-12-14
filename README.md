# `oqp35-ame`: Pure-Kernel Lean 4 Formalization of `AME(13, 26)` & Physical Rank Bounds for OQP #35

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24738986.svg)](https://doi.org/10.5281/zenodo.24738986)

**TL;DR:** Pure-kernel Lean 4 formalization of AME(13, 26) and physical density-matrix rank bounds for Open Quantum Problem #35, with exact-arithmetic certificates.

Formalization and exact-arithmetic research repository targeting Google DeepMind's `formal-conjectures` **Open Quantum Problem #35** (Existence of Absolutely Maximally Entangled states $\mathrm{AME}(n, d)$, [Issue #3452](https://github.com/google-deepmind/formal-conjectures/issues/3452)) and Pandya ([arXiv:2611.17216](https://arxiv.org/abs/2611.17216), [arXiv:2612.00509](https://arxiv.org/abs/2612.00509)).

- **Concept DOI (all versions)**: `10.5281/zenodo.24738986`
- **Previous archived release (`v2.0.0`)**: `10.5281/zenodo.24888028`
- **Upstream `35.lean` pin**: [`a02411a24ac2`](https://github.com/google-deepmind/formal-conjectures/blob/a02411a24ac24b917c934f33e0f34837aa04e812/FormalConjectures/OpenQuantumProblems/35.lean)

## Key Contributions (`v2.3.0`)

1. **End-to-End Physical Density-Matrix Bridge for All 13 Odd-$N$ Bounds (`PauliAlgebra.lean` + `DensityMatrixBridge.lean`)**:
   - Closes the full Hilbert-space bridge from an arbitrary $N$-qubit physical density matrix $\rho = V V^\dagger$ of unit trace and rank $\le R$ (`PhysicalRankState N R`) satisfying `IsKUniform k ρ` directly to `UniformRankSystemReal N k R` inside the Lean 4.37.0-rc1 pure kernel.
   - Proves the exact combinatorial Krawtchouk identity (`sum_pauliSymp_eq_krawtchouk4Int`), quantum MacWilliams identity (`macWilliamsReal_eq_slB`), Cauchy–Schwarz rank bound (`diffDReal_nonneg`), Rains shadow nonnegativity (`shadowTransformReal_nonneg`), and complementary purification purity bound (`diffDcReal_nonneg`).
   - Delivers **all 13 odd-$N$ ($N = 9, 11, \dots, 33$) unconditional physical rank lower bounds** directly on complex density matrices: `mu9_ge_4_physical`, `mu11_ge_2_physical`, `mu13_ge_9_physical`, `mu15_ge_8_physical`, `mu17_ge_23_physical`, `mu19_ge_19_physical`, `mu21_ge_56_physical`, `mu23_ge_48_physical`, `mu25_ge_140_physical`, `mu27_ge_120_physical`, `mu29_ge_399_physical`, `mu31_ge_300_physical`, and `mu33_ge_859_physical`.
2. **Palomar-Ready Official Closure of `OpenQuantumProblem35.ExistsAME 13 26`**:
   - Root Palomar Registry layout: `Challenge.lean` (standalone Mathlib-only statement), `Solution.lean`, `comparator.json`, `formalization.yaml` (v0.4), `LICENSE` (Apache-2.0), and Lean 4 `module` headers across all 21 Lean files.
   - Verified with `lake comparator --config=comparator.json` (`Lean default kernel accepts the solution`).
   - `Oqp35Ame/Ame13_26Core.lean`, `Ame13_26CertBase.lean`, `Ame13_26Batch01..89.lean`, `Ame13_26Cert.lean`, `Ame13_26Bridge.lean`, `OpenQuantumProblem35Defs.lean`, and `Ame13_26Official.lean` verify all 292 $Q$-orbits covering all $\binom{13}{6} = 1{,}716$ 6-party cuts via an $O(\log 292)$ balanced BST inside the pure Lean 4.37.0-rc1 kernel (~20s full build + audit).
3. **62 Pure-Kernel Audited Declarations (`zero sorry`, `zero native_decide`, `zero axiom` in proof code)**:
   - Includes all 13 odd-$N$ ($N = 9, 11, \dots, 33$) rational Shadow LP Farkas certificates (`RankBoundsCert.lean`), all 13 real-valued `UniformRankSystemReal` certificates (`ShadowLpReal.lean`), all 13 end-to-end physical density-matrix rank bounds (`DensityMatrixBridge.lean`), parametric Delsarte / zero-shadow MRRW-1 certificates (`MrrwBound.lean`), and the official `AME(13, 26)` existence proof.
   - `scripts/audit.sh` enforces exact-set axiom whitelisting (`[propext, Classical.choice, Quot.sound]`), Palomar file-size caps, and 4 fault-injection parser self-tests.
4. **Paper & Exact Algebraic Rigidity**:
   - `paper/oqp35_rank_bounds.tex`: Fixed-$\varepsilon$ MRRW-1 asymptotic exponent $\alpha^* = 1 - H_2(\tau_0) - \tau_0 \log_2 3 \approx 0.539249$ ($\tau_0 = (2-\sqrt{3})/4$).
   - `search/mu13_v16_support_rigidity.py` & `RESEARCH_NOTES.md`: Exact integer algebra proof that the 16-dimensional $[[13, 4, 4]]_2$ support $V_{16}$ has `nullity = 0` over all 255 nontrivial logical Paulis (Parseval lower bound $\ge 1/15$).

## Quick Pure-Kernel Audit (Lean 4.37.0-rc1)

```bash
bash scripts/audit.sh
lake comparator --config=comparator.json --inadvisably-no-sandbox  # macOS (omit sandbox flag on Linux)
```

## How to cite

Chi Hsien Hsieh. *Pure-Kernel Lean 4 Formalization of AME(13, 26) & Physical Rank Bounds for OQP #35*. Zenodo. [doi:10.5281/zenodo.24738986](https://doi.org/10.5281/zenodo.24738986)

## License

See `LICENSE` in this repository.
