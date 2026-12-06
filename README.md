# `oqp35-ame`: Pure-Kernel Lean 4 Formalization of `AME(13, 26)` & Rank Bounds for OQP #35

[[https://zenodo.org/badge/DOI/10.5281/zenodo.24738986.svg]](https://doi.org/10.5281/zenodo.24738986)

Formalization and exact-arithmetic research repository targeting Google DeepMind's `formal-conjectures` **Open Quantum Problem #35** (Existence of Absolutely Maximally Entangled states $\mathrm{AME}(n, d)$, [Issue #3452](https://github.com/google-deepmind/formal-conjectures/issues/3452)) and Pandya ([arXiv:2611.17216](https://arxiv.org/abs/2611.17216), [arXiv:2612.00509](https://arxiv.org/abs/2612.00509)).

- **Concept DOI (all versions)**: `10.5281/zenodo.24738986`
- **Previous archived release (`v2.0.0`)**: `10.5281/zenodo.24888028`
- **Upstream `35.lean` pin**: [`a02411a24ac2`](https://github.com/google-deepmind/formal-conjectures/blob/a02411a24ac24b917c934f33e0f34837aa04e812/FormalConjectures/OpenQuantumProblems/35.lean)

## Key Contributions (`v2.1.0`)

1. **Palomar-Ready Official Closure of `OpenQuantumProblem35.ExistsAME 13 26`**:
   - Root Palomar Registry layout: `Challenge.lean` (standalone Mathlib-only statement), `Solution.lean`, `comparator.json`, `formalization.yaml` (v0.4), `LICENSE` (Apache-2.0), and Lean 4 `module` headers across all 19 Lean files.
   - Verified with `lake comparator --config=comparator.json` (`Lean default kernel accepts the solution`).
   - `Oqp35Ame/Ame13_26Core.lean`, `Ame13_26CertBase.lean`, `Ame13_26Batch01..89.lean`, `Ame13_26Cert.lean`, `Ame13_26Bridge.lean`, `OpenQuantumProblem35Defs.lean`, and `Ame13_26Official.lean` verify all 292 $Q$-orbits covering all $\binom{13}{6} = 1{,}716$ 6-party cuts via an $O(\log 292)$ balanced BST inside the pure Lean 4.37.0-rc1 kernel (~20s full build + audit).
2. **33 Pure-Kernel Audited Declarations (`zero sorry`, `zero native_decide`, `zero axiom` in proof code)**:
   - Includes the 13 odd-$N$ ($N = 9, 11, \dots, 33$) rational Shadow LP Farkas certificates (`RankBoundsCert.lean`), real-valued `UniformRankSystemReal` lift (`ShadowLpReal.lean`), and parametric Delsarte / zero-shadow MRRW-1 certificates (`MrrwBound.lean`).
   - `scripts/audit.sh` enforces exact-set axiom whitelisting (`[propext, Classical.choice, Quot.sound]`), Palomar file-size caps, and 4 fault-injection parser self-tests.
3. **Paper & Exact Algebraic Rigidity**:
   - `paper/oqp35_rank_bounds.tex`: Fixed-$\varepsilon$ MRRW-1 asymptotic exponent $\alpha^* = 1 - H_2(\tau_0) - \tau_0 \log_2 3 \approx 0.539249$ ($\tau_0 = (2-\sqrt{3})/4$).
   - `search/mu13_v16_support_rigidity.py` & `RESEARCH_NOTES.md`: Exact integer algebra proof that the 16-dimensional $[[13, 4, 4]]_2$ support $V_{16}$ has `nullity = 0` over all 255 nontrivial logical Paulis (Parseval lower bound $\ge 1/15$).

## Quick Pure-Kernel Audit (Lean 4.37.0-rc1)

```bash
bash scripts/audit.sh
lake comparator --config=comparator.json --inadvisably-no-sandbox  # macOS (omit sandbox flag on Linux)
```
