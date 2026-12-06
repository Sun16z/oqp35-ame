/-
Copyright 2026 The Formal Conjectures Authors (for verbatim `OpenQuantumProblem35` definitions).
Copyright 2026 Chi-Hsien Hsieh (for the `AME(13, 26)` challenge packaging).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Palomar Challenge: Existence of an `AME(13, 26)` Pure State (OQP #35)

Standalone Mathlib-only statement of record for the Palomar Registry.
Reproduces verbatim the core `OpenQuantumProblem35` definitions from
`google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/35.lean`,
commit `a02411a24ac24b917c934f33e0f34837aa04e812`, Apache-2.0) and states the target existence theorem for Pandya's mixed-phase
`AME(13, 26)` construction (`arXiv:2612.00509`, Sec. IV.4):

  `theorem OpenQuantumProblem35.pandya_ame13_26_exists : OpenQuantumProblem35.ExistsAME 13 26`

The `sorry` below is the deliberate Palomar challenge hole discharged in `Solution.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace OpenQuantumProblem35

/-- A computational-basis configuration of `n` parties with local dimension `d`. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- A state vector in the computational basis, viewed as a finite-dimensional Hilbert space. -/
abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

/-- Build a state vector from its computational-basis amplitudes. -/
abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

/-- A state vector can be evaluated on a computational-basis configuration to read its amplitude. -/
instance {n d : ℕ} : CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

/-- A state vector is normalized if it has `L²` norm `1`. -/
def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

/-- Permute the parties of a configuration. -/
def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

/-- Permute the parties of a state vector. -/
def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

set_option linter.unusedVariables false in
/-- Merge a configuration on the first `m` parties and a configuration on the remaining `n - m`
parties into a configuration on all `n` parties.
(The `Fin` index proof term uses `Nat.sub_lt_sub_right` instead of `omega` so it is
definitionally equal to upstream `35.lean` without generating module-private `_proof_*`
constants under Lean's `module` system.) -/
def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, Nat.sub_lt_sub_right (Nat.le_of_not_gt hi) i.2⟩

/-- The reduced density matrix obtained by tracing out the last `n - m` parties. -/
noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

/-- The maximally mixed state on `m` parties. -/
noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

/-- A state has maximally mixed reduction on the first `m` parties. -/
def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

/-- A state `ψ` is absolutely maximally entangled. -/
def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

/-- Existence of an `AME(n, d)` state. -/
def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

/-- Target theorem: an absolutely maximally entangled pure state `AME(13, 26)` exists. -/
theorem pandya_ame13_26_exists : ExistsAME 13 26 := by
  sorry

end OpenQuantumProblem35
