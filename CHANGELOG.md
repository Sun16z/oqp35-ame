# Changelog

All notable changes to `oqp35-ame` are documented in this file.

## [v2.3.0] - 2026-12-07

### Added
- **`Oqp35Ame/ShadowLpReal.lean`**: Completed all 13 odd-$N$ ($N = 9, 11, \dots, 33$) real-valued pure-kernel Farkas refutation theorems (`rank_lower_bound_N9_excludes_R3_real` through `rank_lower_bound_N33_excludes_R858_real`).
- **`Oqp35Ame/DensityMatrixBridge.lean`**: Lifted all remaining 11 odd-$N$ bounds to unconditional end-to-end physical density-matrix theorems (`mu9_ge_4_physical`, `mu11_ge_2_physical`, `mu15_ge_8_physical`, `mu19_ge_19_physical`, `mu21_ge_56_physical`, `mu23_ge_48_physical`, `mu25_ge_140_physical`, `mu27_ge_120_physical`, `mu29_ge_399_physical`, `mu31_ge_300_physical`, `mu33_ge_859_physical`), completing all 13 odd-$N$ physical bounds directly from `PhysicalRankState N R` ($\rho = V V^\dagger$, $\operatorname{Tr}\rho = 1$).
- **`Oqp35Ame/CheckAxioms.lean`**: Extended pure-kernel axiom audit from 40 to **62 unique audited declarations** strictly within `[propext, Classical.choice, Quot.sound]`.

### Changed
- Synced `README.md`, `.zenodo.json`, and `formalization.yaml` to `v2.3.0`.

## [v2.2.0] - 2026-12-07

### Added
- **`Oqp35Ame/PauliAlgebra.lean`**: Complete finite-dimensional $N$-qubit Pauli algebra (`{I, X, Y, Z}^{⊗ N}`) on `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ`, including Hermiticity, involution, trace orthogonality, Pauli basis expansion (`pauliN_expansion`), conjugation signs (`pauliN_conj_pauliN`, `pauliN_Y_transpose_Y`), and the exact combinatorial Krawtchouk identity (`sum_pauliSymp_eq_krawtchouk4Int`).
- **`Oqp35Ame/DensityMatrixBridge.lean`**: End-to-end physical density-matrix bridge (Route B) from any `PhysicalRankState N R` ($\rho = V V^\dagger$, $\operatorname{Tr}\rho = 1$) satisfying `IsKUniform k ρ` directly to `UniformRankSystemReal N k R`:
  - `slA_zero`, `slA_nonneg`, `slA_k_uniform` (normalization, nonnegativity, and $k$-uniform vanishing)
  - `macWilliamsReal_eq_slB`, `diffDReal_nonneg` (quantum MacWilliams identity and Cauchy–Schwarz rank bound)
  - `shadowTransformReal_nonneg` (Rains shadow nonnegativity)
  - `diffDcReal_nonneg` (complementary purification purity inequality)
  - `toUniformRankSystemReal`, `mu13_ge_9_physical` ($\mu_{13} \ge 9$), and `mu17_ge_23_physical` ($\mu_{17} \ge 23$)
- **`Oqp35Ame/CheckAxioms.lean`**: Extended pure-kernel axiom audit from 33 to **40 unique audited declarations** strictly within `[propext, Classical.choice, Quot.sound]`.

### Changed
- Updated `Oqp35Ame.lean`, `README.md`, and `formalization.yaml` to reflect 21 `module` Lean files and the completed physical density-matrix bridge.

## [v2.1.0] - 2026-12-06

### Added
- Palomar Registry layout (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` v0.4) verified by `lake comparator --config=comparator.json`.
- Lean 4 `module` header migration across all project Lean files and $O(\log 292)$ balanced BST orbit lookup accelerating `AME(13, 26)` verification to ~20s.
- Real-valued `Oqp35Ame/ShadowLpReal.lean` lift (`UniformRankSystemReal`) and 33 pure-kernel audited declarations.

## [v2.0.0] - 2026-12-02

### Added
- Initial pure-kernel Lean 4.37.0-rc1 formalization of 13 odd-$N$ ($N = 9, 11, \dots, 33$) Shadow LP rank lower bounds, parametric Delsarte bound, zero-shadow MRRW-1 certificates at $N = 25, 33$, and `AME(13, 26)` verification (`10.5281/zenodo.24888028`).
