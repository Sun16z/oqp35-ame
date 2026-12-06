/-
Copyright 2026 The Formal Conjectures Authors (for verbatim `OpenQuantumProblem35` definitions).
Copyright 2026 Chi-Hsien Hsieh (for the `AME(13, 26)` proof bridge).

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

public import Oqp35Ame.OpenQuantumProblem35Defs
public import Oqp35Ame.Ame13_26Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FormalConjectures Official Interface Closure for `AME(13, 26)`

Imports the verbatim Mathlib-only `OpenQuantumProblem35` definitions from
`Oqp35Ame.OpenQuantumProblem35Defs` (matching `Challenge.lean` and
`google-deepmind/formal-conjectures`'s `FormalConjectures/OpenQuantumProblems/35.lean`
at commit `a02411a24ac24b917c934f33e0f34837aa04e812`)
and proves:
  `theorem pandya_ame13_26_exists : OpenQuantumProblem35.ExistsAME 13 26`
directly from `Oqp35Ame.Ame13_26Bridge.pandya_ame13_26_unit_norm` and
`Oqp35Ame.Ame13_26Bridge.pandya_ame13_26_is_ame` using only Lean's standard axioms.
-/

@[expose] public section

open scoped BigOperators

namespace Oqp35Ame.Ame13_26Official

open OpenQuantumProblem35 Oqp35Ame.Ame13_26Bridge

/-- Per-party local basis bijection `Fin 26 ≃ Fin 2 × Fin 13` (`j ↦ (j / 13, j % 13)`). -/
def localBasis26 : Fin 26 ≃ Fin 2 × Fin 13 where
  toFun j := (⟨j.val / 13, by omega⟩, ⟨j.val % 13, by omega⟩)
  invFun p := ⟨13 * p.1.val + p.2.val, by omega⟩
  left_inv j := Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- Full 13-party configuration equivalence `Config 13 26 ≃ (Fin 13 → Fin 2) × (Fin 13 → Fin 13)`. -/
def splitConfig13 : Config 13 26 ≃ (Fin 13 → Fin 2) × (Fin 13 → Fin 13) where
  toFun cfg := (fun i => (localBasis26 (cfg i)).1, fun i => (localBasis26 (cfg i)).2)
  invFun p := fun i => localBasis26.symm (p.1 i, p.2 i)
  left_inv cfg := by
    funext i
    simp
  right_inv p := by
    ext i <;> simp

/-- Pandya's explicit `AME(13, 26)` state vector in `OpenQuantumProblem35.StateVector 13 26`. -/
noncomputable def pandyaOfficialState : StateVector 13 26 :=
  mkStateVector fun cfg => pandyaState (splitConfig13 cfg).1 (splitConfig13 cfg).2

/-- `pandyaOfficialState` has exact `L²` norm `1` in `EuclideanSpace ℂ (Config 13 26)`. -/
theorem pandyaOfficialState_isNormalized : IsNormalized pandyaOfficialState := by
  have hsq : ‖pandyaOfficialState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ cfg : Config 13 26, ‖pandyaOfficialState cfg‖ ^ 2) =
        ∑ p : (Fin 13 → Fin 2) × (Fin 13 → Fin 13), ‖pandyaState p.1 p.2‖ ^ 2 := by
      rw [← Equiv.sum_comp splitConfig13]
      refine Finset.sum_congr rfl fun cfg _ => rfl
    rw [hsum, Fintype.sum_prod_type]
    exact pandya_ame13_26_unit_norm
  have hsq' : ‖pandyaOfficialState‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
  · exact h
  · have hnonneg : 0 ≤ ‖pandyaOfficialState‖ := norm_nonneg _
    linarith

/-- For any party permutation `π`, the first 6 parties of `permuteState π pandyaOfficialState`
have maximally mixed reduced density matrix `(26^6)⁻¹ • I`. -/
theorem pandyaOfficialState_hasMaximallyMixedFirstReduction (π : Equiv.Perm (Fin 13)) :
    HasMaximallyMixedFirstReduction (n := 13) (d := 26) 6 (by decide)
      (permuteState π pandyaOfficialState) := by
  let A : Finset (Fin 13) := Finset.univ.filter fun i : Fin 13 => (π i).val < 6
  have hA_card : A.card = 6 := by
    have himg : A = (Finset.univ : Finset (Fin 6)).image (fun r => π.symm ⟨r.val, by omega⟩) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨(π i).val, hi⟩, ?_⟩
        apply π.injective
        simp
      · rintro ⟨r, rfl⟩
        simp [r.isLt]
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro r1 r2 h
      have h' := congrArg π h
      simp only [Equiv.apply_symm_apply] at h'
      exact Fin.ext (congrArg (fun x : Fin 13 => x.val) h')
  let xAOf : Config 6 26 → ({i : Fin 13 // i ∈ A} → Fin 2) := fun u i =>
    (localBasis26 (u ⟨(π i.val).val, (Finset.mem_filter.mp i.property).2⟩)).1
  let yAOf : Config 6 26 → ({i : Fin 13 // i ∈ A} → Fin 13) := fun u i =>
    (localBasis26 (u ⟨(π i.val).val, (Finset.mem_filter.mp i.property).2⟩)).2
  let splitTail :
      Config 7 26 ≃ ({j : Fin 13 // j ∈ Aᶜ} → Fin 2) × ({j : Fin 13 // j ∈ Aᶜ} → Fin 13) :=
    { toFun := fun z =>
        (fun j =>
          have hj : ¬ (π j.val).val < 6 := by
            intro hlt
            exact Finset.mem_compl.mp j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          (localBasis26 (z ⟨(π j.val).val - 6, by omega⟩)).1,
         fun j =>
          have hj : ¬ (π j.val).val < 6 := by
            intro hlt
            exact Finset.mem_compl.mp j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          (localBasis26 (z ⟨(π j.val).val - 6, by omega⟩)).2)
      invFun := fun p r =>
        have hmem : π.symm ⟨6 + r.val, by omega⟩ ∈ Aᶜ := by
          rw [Finset.mem_compl]
          intro hA
          have hlt := (Finset.mem_filter.mp hA).2
          simp only [Equiv.apply_symm_apply] at hlt
          omega
        localBasis26.symm (p.1 ⟨π.symm ⟨6 + r.val, by omega⟩, hmem⟩,
          p.2 ⟨π.symm ⟨6 + r.val, by omega⟩, hmem⟩)
      left_inv := fun z => by
        funext r
        have hval : (π (π.symm ⟨6 + r.val, by omega⟩)).val - 6 = r.val := by simp
        dsimp only
        have heq : (⟨(π (π.symm ⟨6 + r.val, by omega⟩)).val - 6, by omega⟩ : Fin 7) = r :=
          Fin.ext hval
        rw [heq]
        simp
      right_inv := fun p => by
        ext j
        · have hj : ¬ (π j.val).val < 6 := by
            intro hlt
            exact Finset.mem_compl.mp j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hsub : (⟨π.symm ⟨6 + ((π j.val).val - 6), by omega⟩, by
              rw [Finset.mem_compl]; intro hA; have hlt := (Finset.mem_filter.mp hA).2
              simp only [Equiv.apply_symm_apply] at hlt; omega⟩ :
              {j : Fin 13 // j ∈ Aᶜ}) = j := by
            apply Subtype.ext
            apply π.injective
            apply Fin.ext
            simp only [Equiv.apply_symm_apply]
            omega
          dsimp only
          rw [Equiv.apply_symm_apply, hsub]
        · have hj : ¬ (π j.val).val < 6 := by
            intro hlt
            exact Finset.mem_compl.mp j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hsub : (⟨π.symm ⟨6 + ((π j.val).val - 6), by omega⟩, by
              rw [Finset.mem_compl]; intro hA; have hlt := (Finset.mem_filter.mp hA).2
              simp only [Equiv.apply_symm_apply] at hlt; omega⟩ :
              {j : Fin 13 // j ∈ Aᶜ}) = j := by
            apply Subtype.ext
            apply π.injective
            apply Fin.ext
            simp only [Equiv.apply_symm_apply]
            omega
          dsimp only
          rw [Equiv.apply_symm_apply, hsub] }
  have hmerge_x : ∀ (u : Config 6 26) (z : Config 7 26),
      (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) u z))).1 =
        mergeCfg A (xAOf u) (splitTail z).1 := by
    intro u z
    funext i
    by_cases hi : i ∈ A
    · have hlt : (π i).val < 6 := (Finset.mem_filter.mp hi).2
      simp only [splitConfig13, Equiv.coe_fn_mk, permuteConfig, combineFirst, mergeCfg, xAOf,
        hi, hlt, ↓reduceDIte]
    · have hnot : ¬ (π i).val < 6 := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [splitConfig13, Equiv.coe_fn_mk, permuteConfig, combineFirst, mergeCfg,
        splitTail, hi, hnot, ↓reduceDIte]
  have hmerge_y : ∀ (u : Config 6 26) (z : Config 7 26),
      (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) u z))).2 =
        mergeCfg A (yAOf u) (splitTail z).2 := by
    intro u z
    funext i
    by_cases hi : i ∈ A
    · have hlt : (π i).val < 6 := (Finset.mem_filter.mp hi).2
      simp only [splitConfig13, Equiv.coe_fn_mk, permuteConfig, combineFirst, mergeCfg, yAOf,
        hi, hlt, ↓reduceDIte]
    · have hnot : ¬ (π i).val < 6 := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [splitConfig13, Equiv.coe_fn_mk, permuteConfig, combineFirst, mergeCfg,
        splitTail, hi, hnot, ↓reduceDIte]
  have hiff_eq : ∀ u v : Config 6 26, (xAOf u = xAOf v ∧ yAOf u = yAOf v) ↔ u = v := by
    intro u v
    constructor
    · rintro ⟨hx, hy⟩
      funext r
      have hmem : π.symm ⟨r.val, by omega⟩ ∈ A := by
        simp [A, r.isLt]
      have hx' := congrFun hx ⟨π.symm ⟨r.val, by omega⟩, hmem⟩
      have hy' := congrFun hy ⟨π.symm ⟨r.val, by omega⟩, hmem⟩
      have hidx : (⟨(π (π.symm ⟨r.val, by omega⟩)).val, (Finset.mem_filter.mp hmem).2⟩ : Fin 6) = r := by
        apply Fin.ext; simp
      dsimp only [xAOf, yAOf] at hx' hy'
      rw [hidx] at hx' hy'
      exact localBasis26.injective (Prod.ext hx' hy')
    · rintro rfl; exact ⟨rfl, rfl⟩
  unfold HasMaximallyMixedFirstReduction
  ext u v
  have hred :
      reducedDensityFirst (n := 13) (d := 26) 6 (by decide) (permuteState π pandyaOfficialState) u v =
        rhoA A (xAOf u) (xAOf v) (yAOf u) (yAOf v) := by
    unfold reducedDensityFirst permuteState pandyaOfficialState rhoA
    have hterm : ∀ z : Config 7 26,
        pandyaState (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) u z))).1
          (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) u z))).2 *
        star (pandyaState (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) v z))).1
          (splitConfig13 (permuteConfig π (combineFirst (n := 13) (d := 26) 6 (by decide) v z))).2) =
        pandyaState (mergeCfg A (xAOf u) (splitTail z).1) (mergeCfg A (yAOf u) (splitTail z).2) *
        starRingEnd ℂ (pandyaState (mergeCfg A (xAOf v) (splitTail z).1) (mergeCfg A (yAOf v) (splitTail z).2)) := by
      intro z
      rw [hmerge_x u z, hmerge_y u z, hmerge_x v z, hmerge_y v z]
      rfl
    simp only [hterm]
    trans (∑ p : ({j : Fin 13 // j ∈ Aᶜ} → Fin 2) × ({j : Fin 13 // j ∈ Aᶜ} → Fin 13),
      pandyaState (mergeCfg A (xAOf u) p.1) (mergeCfg A (yAOf u) p.2) *
      starRingEnd ℂ (pandyaState (mergeCfg A (xAOf v) p.1) (mergeCfg A (yAOf v) p.2)))
    · exact Equiv.sum_comp splitTail (fun p =>
        pandyaState (mergeCfg A (xAOf u) p.1) (mergeCfg A (yAOf u) p.2) *
        starRingEnd ℂ (pandyaState (mergeCfg A (xAOf v) p.1) (mergeCfg A (yAOf v) p.2)))
    · exact Fintype.sum_prod_type _
  rw [hred, pandya_ame13_26_is_ame A hA_card]
  by_cases huv : u = v
  · subst huv
    simp [maximallyMixed, Config]
    norm_num
  · have hxy : ¬ (xAOf u = xAOf v ∧ yAOf u = yAOf v) := fun h => huv ((hiff_eq u v).mp h)
    simp [maximallyMixed, huv, hxy]

/-- **Official FormalConjectures Target Theorem**:
Pandya's explicit state `pandyaOfficialState` satisfies `OpenQuantumProblem35.IsAME` for `(13, 26)`. -/
theorem pandyaOfficialState_isAME : IsAME (n := 13) (d := 26) pandyaOfficialState :=
  ⟨pandyaOfficialState_isNormalized, fun π => pandyaOfficialState_hasMaximallyMixedFirstReduction π⟩

/-- **Official FormalConjectures Existence Theorem (`AME(13, 26)`)**:
Discharges `OpenQuantumProblem35.ExistsAME 13 26` directly in the pure Lean 4 kernel. -/
theorem pandya_ame13_26_exists : ExistsAME 13 26 :=
  ⟨pandyaOfficialState, pandyaOfficialState_isAME⟩

end Oqp35Ame.Ame13_26Official
