module

public import Oqp35Ame.PauliAlgebra
public import Oqp35Ame.ShadowLpReal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# End-to-End Physical Density-Matrix Bridge (Route B, v2.2.0)

Closes the physical bridge from an arbitrary `N`-qubit quantum density matrix
`ρ = V * Vᴴ` of trace `1` and rank at most `R` satisfying `IsKUniform k ρ`
directly to `Oqp35Ame.ShadowLpReal.UniformRankSystemReal N k R`:

  - **B1** (`slA_zero`, `slA_nonneg`): `a_0(ρ) = 1` and `a_j(ρ) ≥ 0`.
  - **B2** (`slA_k_uniform`): `IsKUniform k ρ → a_j(ρ) = 0` for `1 ≤ j ≤ k`.
  - **B3** (`macWilliamsReal_eq_slB`, `diffDReal_nonneg`):
      Quantum MacWilliams identity `b_m = ∑_{wt(P)=m} Tr(P ρ P ρ)` and
      Cauchy–Schwarz rank bound `R * b_j - a_j ≥ 0`.
  - **B4** (`shadowTransformReal_nonneg`):
      Rains shadow identity `s_m = ∑_{wt(P)=m} Tr(P ρ P (Y^{⊗N} ρᵀ Y^{⊗N})) ≥ 0`.
  - **B5** (`diffDcReal_nonneg`):
      Subset-purity identity `D_t^c = 2^t ∑_{|T|=t} (R Tr(ρ_T^2) - Tr(ρ_{Tᶜ}^2)) ≥ 0`.
  - **B6** (`toUniformRankSystemReal`, `mu9_ge_4_physical` .. `mu33_ge_859_physical`):
      All 13 odd-N unconditional end-to-end physical rank lower bounds (N = 9..33)
      directly in the Lean 4 kernel.
-/

@[expose] public section

namespace Oqp35Ame.DensityMatrixBridge

open scoped BigOperators Matrix
open Oqp35Ame Oqp35Ame.PauliAlgebra Oqp35Ame.ShadowLpReal

/-- An `N`-qubit physical density matrix `ρ = V * Vᴴ` of trace `1` and rank at most `R`
(positive semidefinite and Hermitian by construction). -/
structure PhysicalRankState (N R : ℕ) where
  /-- Purification / Cholesky factor `V : Matrix (Fin N → Fin 2) (Fin R) ℂ`. -/
  V : Matrix (QubitCfg N) (Fin R) ℂ
  /-- Unit trace `Tr(V * Vᴴ) = 1`. -/
  htrace : (V * Vᴴ).trace = 1

/-- Density matrix `ρ = V * Vᴴ` associated to a `PhysicalRankState`. -/
def PhysicalRankState.rho {N R : ℕ} (s : PhysicalRankState N R) :
    Matrix (QubitCfg N) (QubitCfg N) ℂ :=
  s.V * s.Vᴴ

/-- Merge a computational-basis configuration on `A` and on `Aᶜ` into `QubitCfg N`. -/
def mergeQubitCfg {N : ℕ} (A : Finset (Fin N))
    (u : {i : Fin N // i ∈ A} → Fin 2)
    (w : {i : Fin N // i ∈ Aᶜ} → Fin 2) : QubitCfg N :=
  fun i => if hi : i ∈ A then u ⟨i, hi⟩ else w ⟨i, Finset.mem_compl.mpr hi⟩

/-- Bijection `QubitCfg N ≃ ({i // i ∈ A} → Fin 2) × ({i // i ∈ Aᶜ} → Fin 2)`. -/
def splitQubitCfg {N : ℕ} (A : Finset (Fin N)) :
    QubitCfg N ≃ ({i : Fin N // i ∈ A} → Fin 2) × ({i : Fin N // i ∈ Aᶜ} → Fin 2) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun p := mergeQubitCfg A p.1 p.2
  left_inv x := by
    funext i
    dsimp only [mergeQubitCfg]
    split_ifs <;> rfl
  right_inv p := by
    ext i
    · simp [mergeQubitCfg, i.2]
    · have hnot : i.1 ∉ A := Finset.mem_compl.mp i.2
      simp [mergeQubitCfg, hnot]

@[simp] lemma splitQubitCfg_symm_apply {N : ℕ} (A : Finset (Fin N))
    (p : ({i : Fin N // i ∈ A} → Fin 2) × ({i : Fin N // i ∈ Aᶜ} → Fin 2)) :
    (splitQubitCfg A).symm p = mergeQubitCfg A p.1 p.2 := rfl

/-- Reduced density matrix `ρ_A = Tr_{Aᶜ}(ρ)` obtained by tracing out `Aᶜ`. -/
def reducedDensity {N : ℕ} (A : Finset (Fin N)) (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) :
    Matrix ({i : Fin N // i ∈ A} → Fin 2) ({i : Fin N // i ∈ A} → Fin 2) ℂ :=
  fun u v => ∑ w : {i : Fin N // i ∈ Aᶜ} → Fin 2, ρ (mergeQubitCfg A u w) (mergeQubitCfg A v w)

/-- An `N`-qubit density matrix `ρ` is `k`-uniform if every subsystem `A` of size `≤ k`
has maximally mixed reduced density matrix `2^{-|A|} I_A`. -/
def IsKUniform {N : ℕ} (k : ℕ) (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) : Prop :=
  ∀ A : Finset (Fin N), A.card ≤ k →
    reducedDensity A ρ =
      (((2 : ℂ) ^ A.card)⁻¹) •
        (1 : Matrix ({i : Fin N // i ∈ A} → Fin 2) ({i : Fin N // i ∈ A} → Fin 2) ℂ)

/-- Real-valued Shor–Laflamme enumerator `a_j(ρ) = ∑_{wt(P)=j} (Re Tr(P ρ))^2`. -/
noncomputable def slA {N : ℕ} (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) (j : Fin (N + 1)) : ℝ :=
  ∑ P : PauliOp N, if pauliWeight P = j.val then ((pauliN P * ρ).trace.re) ^ 2 else 0

/-- Real-valued dual Shor–Laflamme enumerator `b_m(ρ) = ∑_{wt(P)=m} Re Tr(P ρ P ρ)`. -/
noncomputable def slB {N : ℕ} (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) (m : ℕ) : ℝ :=
  ∑ P : PauliOp N, if pauliWeight P = m then (pauliN P * ρ * pauliN P * ρ).trace.re else 0

-- ---------------------------------------------------------------------------
-- Basic Hermitian & Frobenius trace helpers
-- ---------------------------------------------------------------------------

lemma rho_conjTranspose {N R : ℕ} (s : PhysicalRankState N R) : s.rhoᴴ = s.rho := by
  simp [PhysicalRankState.rho, Matrix.conjTranspose_mul]

/-- For any Hermitian `ρ` and Pauli `P`, `Tr(P ρ)` is real (`im = 0`). -/
lemma trace_pauliN_mul_real {N : ℕ} {ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ}
    (hρ : ρᴴ = ρ) (P : PauliOp N) :
    (pauliN P * ρ).trace = (((pauliN P * ρ).trace.re : ℝ) : ℂ) := by
  have hstar : star (pauliN P * ρ).trace = (pauliN P * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, pauliN_conjTranspose,
      Matrix.trace_mul_comm]
  have him : (pauliN P * ρ).trace.im = 0 := by
    have h1 := congrArg Complex.im hstar
    simp at h1
    linarith
  exact Complex.ext rfl (by simp [him])

/-- Frobenius identity: `(M * Mᴴ).trace.re = ∑ i j, Complex.normSq (M i j)`. -/
lemma trace_mul_conjTranspose_re {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    (M * Mᴴ).trace.re = ∑ i : α, ∑ j : β, Complex.normSq (M i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply]

lemma trace_mul_conjTranspose_re_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    0 ≤ (M * Mᴴ).trace.re := by
  rw [trace_mul_conjTranspose_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- Real Cauchy–Schwarz on `Fin R`: `(∑ r, f r)^2 ≤ R * ∑ r, (f r)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq_fin {R : ℕ} (f : Fin R → ℝ) :
    (∑ r : Fin R, f r) ^ 2 ≤ (R : ℝ) * ∑ r : Fin R, f r ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : Fin R, ∑ j : Fin R, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i : Fin R, ∑ j : Fin R, (f i - f j) ^ 2) =
      2 * ((R : ℝ) * ∑ r : Fin R, f r ^ 2 - (∑ r : Fin R, f r) ^ 2) := by
    have h1 : ∀ i : Fin R, (∑ j : Fin R, (f i - f j) ^ 2) =
        (R : ℝ) * f i ^ 2 - (2 * f i) * (∑ j : Fin R, f j) + ∑ j : Fin R, f j ^ 2 := by
      intro i
      have hsq : ∀ j : Fin R, (f i - f j) ^ 2 = f i ^ 2 - (2 * f i) * f j + f j ^ 2 := fun j => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-- Complex Cauchy–Schwarz on `Fin R`: `normSq (∑ r, z r) ≤ R * ∑ r, normSq (z r)`. -/
lemma normSq_sum_le_card_mul_sum_normSq {R : ℕ} (z : Fin R → ℂ) :
    Complex.normSq (∑ r : Fin R, z r) ≤ (R : ℝ) * ∑ r : Fin R, Complex.normSq (z r) := by
  have hre : (∑ r : Fin R, (z r).re) ^ 2 ≤ (R : ℝ) * ∑ r : Fin R, (z r).re ^ 2 :=
    sq_sum_le_card_mul_sum_sq_fin (fun r => (z r).re)
  have him : (∑ r : Fin R, (z r).im) ^ 2 ≤ (R : ℝ) * ∑ r : Fin R, (z r).im ^ 2 :=
    sq_sum_le_card_mul_sum_sq_fin (fun r => (z r).im)
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have hsum : (∑ r : Fin R, ((z r).re * (z r).re + (z r).im * (z r).im)) =
      (∑ r : Fin R, (z r).re ^ 2) + (∑ r : Fin R, (z r).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  nlinarith

-- ---------------------------------------------------------------------------
-- B1: Normalization a_0 = 1 and nonnegativity a_j ≥ 0
-- ---------------------------------------------------------------------------

lemma pauliWeight_eq_zero_iff {N : ℕ} (P : PauliOp N) :
    pauliWeight P = 0 ↔ P = fun _ => 0 := by
  unfold pauliWeight pauliSupp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; exact not_not.mp (h (Finset.mem_univ i))
  · intro h i _; simp [h]

private lemma pauli1_zero_apply (a b : Fin 2) :
    pauli1 0 a b = if a = b then (1 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1]

lemma pauliN_zero {N : ℕ} : pauliN (fun _ : Fin N => (0 : Fin 4)) = 1 := by
  ext x y
  simp only [pauliN, pauli1_zero_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **B1a**: Normalization `slA s.rho 0 = 1`. -/
theorem slA_zero {N R : ℕ} (s : PhysicalRankState N R) :
    slA s.rho ⟨0, Nat.zero_lt_succ N⟩ = 1 := by
  unfold slA
  rw [Finset.sum_eq_single (fun _ : Fin N => (0 : Fin 4))]
  · have hw : pauliWeight (fun _ : Fin N => (0 : Fin 4)) = 0 :=
      (pauliWeight_eq_zero_iff _).mpr rfl
    simp only [hw, ↓reduceIte, pauliN_zero, one_mul]
    have ht : s.rho.trace = 1 := s.htrace
    rw [ht]; norm_num
  · intro P _ hne
    have hw : pauliWeight P ≠ 0 := fun h => hne ((pauliWeight_eq_zero_iff P).mp h)
    simp [hw]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **B1b**: Nonnegativity `0 ≤ slA ρ j`. -/
theorem slA_nonneg {N : ℕ} (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) (j : Fin (N + 1)) :
    0 ≤ slA ρ j := by
  unfold slA
  exact Finset.sum_nonneg fun P _ => by split_ifs <;> positivity

-- ---------------------------------------------------------------------------
-- B2: k-uniformity implies a_j = 0 for 1 ≤ j ≤ k
-- ---------------------------------------------------------------------------

/-- Trace of `pauliN P * ρ` depends only on `reducedDensity (pauliSupp P) ρ`. -/
lemma trace_pauliN_eq_reduced {N : ℕ} (P : PauliOp N) (ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ) :
    (pauliN P * ρ).trace =
      ∑ u : {i : Fin N // i ∈ pauliSupp P} → Fin 2,
      ∑ v : {i : Fin N // i ∈ pauliSupp P} → Fin 2,
        (∏ i : {i : Fin N // i ∈ pauliSupp P}, pauli1 (P i.1) (u i) (v i)) *
          reducedDensity (pauliSupp P) ρ v u := by
  let A := pauliSupp P
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Equiv.sum_comp (splitQubitCfg A).symm]
  simp_rw [← Equiv.sum_comp (splitQubitCfg A).symm]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hfactor : ∀ (u v : {i : Fin N // i ∈ A} → Fin 2)
      (wu wv : {i : Fin N // i ∈ Aᶜ} → Fin 2),
      pauliN P (mergeQubitCfg A u wu) (mergeQubitCfg A v wv) =
        (if wu = wv then 1 else 0) *
          (∏ i : {i : Fin N // i ∈ A}, pauli1 (P i.1) (u i) (v i)) := by
    intro u v wu wv
    unfold pauliN
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ A)]
    have hA_eq : Finset.univ.filter (fun i : Fin N => i ∈ A) = A := by ext i; simp
    have hAc_eq : Finset.univ.filter (fun i : Fin N => ¬ i ∈ A) = Aᶜ := by ext i; simp
    rw [hA_eq, hAc_eq]
    have hpartA : (∏ i ∈ A, pauli1 (P i) (mergeQubitCfg A u wu i) (mergeQubitCfg A v wv i)) =
        ∏ i : {i : Fin N // i ∈ A}, pauli1 (P i.1) (u i) (v i) := by
      rw [← Finset.prod_attach A]
      refine Finset.prod_bij (fun x _ => x) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun b _ => ⟨b, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
      simp [mergeQubitCfg, x.2]
    have hpartAc : (∏ i ∈ Aᶜ, pauli1 (P i) (mergeQubitCfg A u wu i) (mergeQubitCfg A v wv i)) =
        if wu = wv then 1 else 0 := by
      have hterm : ∀ (i : Fin N) (hi : i ∈ Aᶜ),
          pauli1 (P i) (mergeQubitCfg A u wu i) (mergeQubitCfg A v wv i) =
          if wu ⟨i, hi⟩ = wv ⟨i, hi⟩ then (1 : ℂ) else 0 := by
        intro i hi
        have hnot : i ∉ A := Finset.mem_compl.mp hi
        have hP0 : P i = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp only [mergeQubitCfg, hnot, ↓reduceDIte, hP0, pauli1_zero_apply]
      rw [← Finset.prod_attach Aᶜ]
      have hterm' : ∀ i ∈ Aᶜ.attach,
          pauli1 (P i.1) (mergeQubitCfg A u wu i.1) (mergeQubitCfg A v wv i.1) =
          if wu i = wv i then (1 : ℂ) else 0 := fun i _ => hterm i.1 i.2
      rw [Finset.prod_congr rfl hterm']
      by_cases hw : wu = wv
      · subst hw; simp
      · simp only [hw, ↓reduceIte]
        have hex : ∃ i : {i : Fin N // i ∈ Aᶜ}, wu i ≠ wv i := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_attach _ i₀) (by simp [hi₀])
    rw [hpartA, hpartAc, mul_comm]
  simp only [splitQubitCfg_symm_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold reducedDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wu _ => ?_
  rw [Finset.sum_eq_single wu]
  · rw [hfactor u v wu wu]; simp only [↓reduceIte, one_mul]; rfl
  · intro wv _ hne
    rw [hfactor u v wu wv]; simp [Ne.symm hne]
  · intro hwu; exact absurd (Finset.mem_univ wu) hwu

/-- **B2**: If `ρ` is `k`-uniform, then `slA ρ j = 0` for all `1 ≤ j ≤ k`. -/
theorem slA_k_uniform {N k : ℕ} {ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ}
    (hunif : IsKUniform k ρ) (j : Fin (N + 1)) (h1 : 1 ≤ j.val) (hk : j.val ≤ k) :
    slA ρ j = 0 := by
  unfold slA
  refine Finset.sum_eq_zero fun P _ => ?_
  split_ifs with hw
  · have hcard : (pauliSupp P).card ≤ k := by
      unfold pauliWeight at hw; omega
    have hpos : 0 < (pauliSupp P).card := by
      unfold pauliWeight at hw; omega
    rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
    have hP0 : P i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have htr : (pauliN P * ρ).trace = 0 := by
      rw [trace_pauliN_eq_reduced P ρ, hunif (pauliSupp P) hcard]
      have hdiag : ∀ u : {i : Fin N // i ∈ pauliSupp P} → Fin 2,
          (∑ v : {i : Fin N // i ∈ pauliSupp P} → Fin 2,
            (∏ i : {i : Fin N // i ∈ pauliSupp P}, pauli1 (P i.1) (u i) (v i)) *
              ((((2 : ℂ) ^ (pauliSupp P).card)⁻¹ •
                (1 : Matrix ({i : Fin N // i ∈ pauliSupp P} → Fin 2)
                  ({i : Fin N // i ∈ pauliSupp P} → Fin 2) ℂ)) v u)) =
          ((2 : ℂ) ^ (pauliSupp P).card)⁻¹ *
            (∏ i : {i : Fin N // i ∈ pauliSupp P}, pauli1 (P i.1) (u i) (u i)) := by
        intro u
        rw [Finset.sum_eq_single u]
        · simp [Matrix.smul_apply]; ring
        · intro v _ hvu; simp [Matrix.smul_apply, hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      simp_rw [hdiag]
      rw [← Finset.mul_sum]
      have hps : (∑ u : {i : Fin N // i ∈ pauliSupp P} → Fin 2,
          ∏ i : {i : Fin N // i ∈ pauliSupp P}, pauli1 (P i.1) (u i) (u i)) =
          ∏ i : {i : Fin N // i ∈ pauliSupp P}, ∑ b : Fin 2, pauli1 (P i.1) b b :=
        (Fintype.prod_sum (fun (i : {i : Fin N // i ∈ pauliSupp P}) (b : Fin 2) =>
          pauli1 (P i.1) b b)).symm
      rw [hps]
      have hzero : (∑ b : Fin 2, pauli1 (P i₀) b b) = 0 := by
        generalize hpi : P i₀ = q at hP0 ⊢
        fin_cases q
        · exact absurd rfl hP0
        · simp [pauli1, Fin.sum_univ_two]
        · simp [pauli1, Fin.sum_univ_two]
        · simp [pauli1, Fin.sum_univ_two]
      have hprod0 : (∏ i : {i : Fin N // i ∈ pauliSupp P}, ∑ b : Fin 2, pauli1 (P i.1) b b) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀⟩) hzero
      rw [hprod0, mul_zero]
    rw [htr]; simp
  · rfl

-- ---------------------------------------------------------------------------
-- B3: Quantum MacWilliams identity & Cauchy–Schwarz rank bound (diffDReal ≥ 0)
-- ---------------------------------------------------------------------------

/-- Exact Quantum MacWilliams identity: `macWilliamsReal N (slA ρ) m = slB ρ m`. -/
theorem macWilliamsReal_eq_slB {N : ℕ} {ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ}
    (hρ : ρᴴ = ρ) (m : ℕ) :
    macWilliamsReal N (slA ρ) m = slB ρ m := by
  -- Prove the complex-valued identity `slB_C = 2^{-N} ∑_r K_m(r) a_r`, then take `.re`.
  have hsingle : ∀ P : PauliOp N,
      (pauliN P * ρ * pauliN P * ρ).trace =
        ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
          (pauliSymp P Q : ℂ) * (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2 := by
    intro P
    conv_lhs => arg 1; lhs; lhs; rhs; rw [pauliN_expansion ρ]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [pauliN_conj_pauliN P Q, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [trace_pauliN_mul_real hρ Q]
    simp only [Complex.ofReal_re]
    ring
  have hcomplex :
      (∑ P : PauliOp N, if pauliWeight P = m then (pauliN P * ρ * pauliN P * ρ).trace else 0) =
      (((macWilliamsReal N (slA ρ) m : ℝ) : ℂ)) := by
    have h1 : (∑ P : PauliOp N, if pauliWeight P = m then (pauliN P * ρ * pauliN P * ρ).trace else 0) =
        ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
          (∑ P : PauliOp N, if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) *
            (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2 := by
      have hstep : ∀ P : PauliOp N,
          (if pauliWeight P = m then (pauliN P * ρ * pauliN P * ρ).trace else 0) =
          ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
            (if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) *
              (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2 := by
        intro P
        split_ifs with hw
        · exact hsingle P
        · simp
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => (Finset.sum_mul ..).symm
    rw [h1]
    have hK : ∀ Q : PauliOp N,
        (∑ P : PauliOp N, if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) =
        (krawtchouk4Int N m (pauliWeight Q) : ℂ) := by
      intro Q
      have hZ := sum_pauliSymp_eq_krawtchouk4Int m Q
      have hcast := congrArg (fun z : ℤ => (z : ℂ)) hZ
      simpa [apply_ite] using hcast
    simp_rw [hK]
    -- Group Q by r = pauliWeight Q ∈ Fin (N + 1)
    have hgroup :
        (∑ Q : PauliOp N, (krawtchouk4Int N m (pauliWeight Q) : ℂ) *
          (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2) =
        ∑ r : Fin (N + 1), (krawtchouk4Int N m r.val : ℂ) * ((slA ρ r : ℝ) : ℂ) := by
      have hpart : ∀ Q : PauliOp N,
          (krawtchouk4Int N m (pauliWeight Q) : ℂ) * (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2 =
          ∑ r : Fin (N + 1), if pauliWeight Q = r.val then
            (krawtchouk4Int N m r.val : ℂ) * (((pauliN Q * ρ).trace.re : ℝ) : ℂ) ^ 2 else 0 := by
        intro Q
        have hlt : pauliWeight Q < N + 1 := by
          have hle : (pauliSupp Q).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
          rw [Fintype.card_fin] at hle
          unfold pauliWeight; omega
        rw [Finset.sum_eq_single ⟨pauliWeight Q, hlt⟩]
        · simp
        · intro r _ hr
          have hne : pauliWeight Q ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold slA
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
    rw [hgroup]
    unfold macWilliamsReal
    push_cast
    rfl
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  unfold slB
  rw [← hre]
  refine Finset.sum_congr rfl fun P _ => by split_ifs <;> simp

/-- **B3**: Cauchy–Schwarz rank bound `0 ≤ diffDReal N R (slA s.rho) j`. -/
theorem diffDReal_nonneg {N R : ℕ} (s : PhysicalRankState N R) (j : Fin (N + 1)) :
    0 ≤ diffDReal N R (slA s.rho) j := by
  unfold diffDReal
  rw [macWilliamsReal_eq_slB (rho_conjTranspose s) j.val]
  unfold slB slA
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun P _ => ?_
  split_ifs with hw
  · -- Prove: (Re Tr(P ρ))^2 ≤ R * Re Tr(P ρ P ρ) via M = Vᴴ P V
    let M : Matrix (Fin R) (Fin R) ℂ := s.Vᴴ * pauliN P * s.V
    have hM_tr : (pauliN P * s.rho).trace = M.trace := by
      simp only [M, PhysicalRankState.rho]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hM_sq : (pauliN P * s.rho * pauliN P * s.rho).trace = (M * Mᴴ).trace := by
      have hMh : Mᴴ = M := by
        simp [M, Matrix.conjTranspose_mul, pauliN_conjTranspose, Matrix.mul_assoc]
      rw [hMh]
      simp only [M, PhysicalRankState.rho]
      calc (pauliN P * (s.V * s.Vᴴ) * pauliN P * (s.V * s.Vᴴ)).trace
          = ((pauliN P * s.V * s.Vᴴ * pauliN P * s.V) * s.Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (s.Vᴴ * (pauliN P * s.V * s.Vᴴ * pauliN P * s.V)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (s.Vᴴ * pauliN P * s.V * (s.Vᴴ * pauliN P * s.V)).trace := by
            simp only [Matrix.mul_assoc]
    rw [hM_tr, hM_sq, trace_mul_conjTranspose_re]
    have hdiag_le : ∑ r : Fin R, (M r r).re ^ 2 ≤ ∑ r : Fin R, ∑ c : Fin R, Complex.normSq (M r c) := by
      refine Finset.sum_le_sum fun r _ => ?_
      calc (M r r).re ^ 2 ≤ Complex.normSq (M r r) := by
            simp [Complex.normSq_apply]; nlinarith
        _ ≤ ∑ c : Fin R, Complex.normSq (M r c) :=
            Finset.single_le_sum (f := fun c => Complex.normSq (M r c))
              (fun c _ => Complex.normSq_nonneg _) (Finset.mem_univ r)
    have hcs : (M.trace.re) ^ 2 ≤ (R : ℝ) * ∑ r : Fin R, (M r r).re ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      exact sq_sum_le_card_mul_sum_sq_fin (fun r => (M r r).re)
    have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  · simp

-- ---------------------------------------------------------------------------
-- B4: Rains shadow nonnegativity (hs_nonneg)
-- ---------------------------------------------------------------------------

/-- **B4**: Nonnegativity of the Rains shadow enumerator `0 ≤ shadowTransformReal N (slA s.rho) m`. -/
theorem shadowTransformReal_nonneg {N R : ℕ} (s : PhysicalRankState N R) (m : ℕ) :
    0 ≤ shadowTransformReal N (slA s.rho) m := by
  let Y : Matrix (QubitCfg N) (QubitCfg N) ℂ := pauliN (fun _ => 2)
  let Vtilde : Matrix (QubitCfg N) (Fin R) ℂ := Y * s.V.map star
  let rhotilde : Matrix (QubitCfg N) (QubitCfg N) ℂ := Vtilde * Vtildeᴴ
  have hrhotilde_eq : rhotilde = Y * s.rhoᵀ * Y := by
    have hYh : Yᴴ = Y := pauliN_conjTranspose _
    have hT : s.rhoᵀ = s.V.map star * (s.V.map star)ᴴ := by
      ext x y
      simp only [PhysicalRankState.rho, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.map_apply]
      refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
    simp [rhotilde, Vtilde, Matrix.conjTranspose_mul, hYh, hT, Matrix.mul_assoc]
  have hsingle : ∀ P : PauliOp N,
      (pauliN P * s.rho * pauliN P * rhotilde).trace =
        ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
          (pauliSymp P Q : ℂ) * (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) *
            (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2 := by
    intro P
    rw [hrhotilde_eq]
    -- Expand `s.rhoᵀ` via `pauliN_expansion`
    have hT_exp : Y * s.rhoᵀ * Y =
        ((2 : ℂ) ^ N)⁻¹ • ∑ Q : PauliOp N,
          (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) •
            ((((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) • pauliN Q) := by
      conv_lhs => rw [pauliN_expansion s.rho]
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, pauliN_Y_transpose_Y Q,
        trace_pauliN_mul_real (rho_conjTranspose s) Q]
      simp only [Complex.ofReal_re]
    rw [hT_exp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hcyc : (pauliN P * s.rho * pauliN P * pauliN Q).trace =
        (pauliN P * pauliN Q * pauliN P * s.rho).trace := by
      calc (pauliN P * s.rho * pauliN P * pauliN Q).trace
          = ((pauliN P * s.rho) * (pauliN P * pauliN Q)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((pauliN P * pauliN Q) * (pauliN P * s.rho)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (pauliN P * pauliN Q * pauliN P * s.rho).trace := by
            simp only [Matrix.mul_assoc]
    rw [hcyc, pauliN_conj_pauliN P Q, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_pauliN_mul_real (rho_conjTranspose s) Q]
    simp only [Complex.ofReal_re]
    ring
  have hcomplex :
      (∑ P : PauliOp N, if pauliWeight P = m then (pauliN P * s.rho * pauliN P * rhotilde).trace else 0) =
      ((shadowTransformReal N (slA s.rho) m : ℝ) : ℂ) := by
    have h1 : (∑ P : PauliOp N, if pauliWeight P = m then (pauliN P * s.rho * pauliN P * rhotilde).trace else 0) =
        ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
          (∑ P : PauliOp N, if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) *
            (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) *
            (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2 := by
      have hstep : ∀ P : PauliOp N,
          (if pauliWeight P = m then (pauliN P * s.rho * pauliN P * rhotilde).trace else 0) =
          ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliOp N,
            (if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) *
              (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) *
              (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2 := by
        intro P
        split_ifs with hw
        · exact hsingle P
        · simp
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => by
        rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1]
    have hK : ∀ Q : PauliOp N,
        (∑ P : PauliOp N, if pauliWeight P = m then (pauliSymp P Q : ℂ) else 0) =
        (krawtchouk4Int N m (pauliWeight Q) : ℂ) := by
      intro Q
      have hZ := sum_pauliSymp_eq_krawtchouk4Int m Q
      have hcast := congrArg (fun z : ℤ => (z : ℂ)) hZ
      simpa [apply_ite] using hcast
    simp_rw [hK]
    have hgroup :
        (∑ Q : PauliOp N, (krawtchouk4Int N m (pauliWeight Q) : ℂ) *
          (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) *
          (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2) =
        ∑ r : Fin (N + 1), (((-1 : ℤ) ^ r.val * krawtchouk4Int N m r.val : ℤ) : ℂ) *
          ((slA s.rho r : ℝ) : ℂ) := by
      have hpart : ∀ Q : PauliOp N,
          (krawtchouk4Int N m (pauliWeight Q) : ℂ) *
            (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) *
            (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2 =
          ∑ r : Fin (N + 1), if pauliWeight Q = r.val then
            (((-1 : ℤ) ^ r.val * krawtchouk4Int N m r.val : ℤ) : ℂ) *
              (((pauliN Q * s.rho).trace.re : ℝ) : ℂ) ^ 2 else 0 := by
        intro Q
        have hlt : pauliWeight Q < N + 1 := by
          have hle : (pauliSupp Q).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
          rw [Fintype.card_fin] at hle
          unfold pauliWeight; omega
        rw [Finset.sum_eq_single ⟨pauliWeight Q, hlt⟩]
        · simp only [↓reduceIte]; push_cast; ring
        · intro r _ hr
          have hne : pauliWeight Q ≠ r.val := fun h => hr (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold slA
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
    rw [hgroup]
    unfold shadowTransformReal
    push_cast
    rfl
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_nonneg fun P _ => ?_
  split_ifs with hw
  · let M : Matrix (Fin R) (Fin R) ℂ := (pauliN P * s.V)ᴴ * Vtilde
    have htr : (pauliN P * s.rho * pauliN P * rhotilde).trace = (M * Mᴴ).trace := by
      simp only [M, PhysicalRankState.rho, rhotilde, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, pauliN_conjTranspose]
      calc (pauliN P * (s.V * s.Vᴴ) * pauliN P * (Vtilde * Vtildeᴴ)).trace
          = ((pauliN P * s.V) * (s.Vᴴ * pauliN P * Vtilde * Vtildeᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((s.Vᴴ * pauliN P * Vtilde * Vtildeᴴ) * (pauliN P * s.V)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (s.Vᴴ * pauliN P * Vtilde * (Vtildeᴴ * (pauliN P * s.V))).trace := by
            simp only [Matrix.mul_assoc]
    rw [htr]
    exact trace_mul_conjTranspose_re_nonneg M
  · simp

-- ---------------------------------------------------------------------------
-- B5: Complementary purification purity bound (diffDcReal ≥ 0)
-- ---------------------------------------------------------------------------

/-- Parseval identity on any subsystem `T`:
`∑_{supp(P) ⊆ T} (Re Tr(P ρ))^2 = 2^|T| * ∑_{u, v} normSq (ρ_T u v)`. -/
lemma sum_supp_subset_slA {N : ℕ} (T : Finset (Fin N))
    {ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ} (hρ : ρᴴ = ρ) :
    (∑ P : PauliOp N, if pauliSupp P ⊆ T then ((pauliN P * ρ).trace.re) ^ 2 else 0) =
      (2 : ℝ) ^ T.card *
        ∑ u : {i : Fin N // i ∈ T} → Fin 2,
        ∑ v : {i : Fin N // i ∈ T} → Fin 2,
          Complex.normSq (reducedDensity T ρ u v) := by
  -- Bijection between `{P : PauliOp N | pauliSupp P ⊆ T}` and `({i // i ∈ T} → Fin 4)`
  let embed : ({i : Fin N // i ∈ T} → Fin 4) → PauliOp N := fun p i =>
    if hi : i ∈ T then p ⟨i, hi⟩ else 0
  have hsum_bij :
      (∑ P : PauliOp N, if pauliSupp P ⊆ T then ((pauliN P * ρ).trace.re) ^ 2 else 0) =
      ∑ p : {i : Fin N // i ∈ T} → Fin 4, ((pauliN (embed p) * ρ).trace.re) ^ 2 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ => embed p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hne : embed p i ≠ 0 := (Finset.mem_filter.mp hi).2
      by_contra hnot
      exact hne (by simp [embed, hnot])
    · intro p₁ _ p₂ _ heq
      funext i
      have hi := congrFun heq i.1
      simpa [embed, i.2] using hi
    · intro P hP
      have hsub : pauliSupp P ⊆ T := (Finset.mem_filter.mp hP).2
      refine ⟨fun i => P i.1, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ T
      · simp [embed, hi]
      · simp only [embed, hi, ↓reduceDIte]
        symm
        by_contra hne
        exact hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    · intro _ _; rfl
  rw [hsum_bij]
  -- Compute in ℂ and take `.re`
  have hC :
      (∑ p : {i : Fin N // i ∈ T} → Fin 4,
        (((pauliN (embed p) * ρ).trace.re : ℝ) : ℂ) ^ 2) =
      ((2 : ℂ) ^ T.card) *
        ∑ u : {i : Fin N // i ∈ T} → Fin 2,
        ∑ v : {i : Fin N // i ∈ T} → Fin 2,
          reducedDensity T ρ u v * star (reducedDensity T ρ u v) := by
    have htr_p : ∀ p : {i : Fin N // i ∈ T} → Fin 4,
        (((pauliN (embed p) * ρ).trace.re : ℝ) : ℂ) =
        ∑ u : {i : Fin N // i ∈ T} → Fin 2,
        ∑ v : {i : Fin N // i ∈ T} → Fin 2,
          (∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i)) * reducedDensity T ρ v u := by
      intro p
      rw [← trace_pauliN_mul_real hρ (embed p)]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [← Equiv.sum_comp (splitQubitCfg T).symm]
      simp_rw [← Equiv.sum_comp (splitQubitCfg T).symm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [splitQubitCfg_symm_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold reducedDensity
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wu _ => ?_
      have hfac : ∀ wv : {i : Fin N // i ∈ Tᶜ} → Fin 2,
          pauliN (embed p) (mergeQubitCfg T u wu) (mergeQubitCfg T v wv) =
            (if wu = wv then 1 else 0) *
              (∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i)) := by
        intro wv
        unfold pauliN
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ T)]
        have hT_eq : Finset.univ.filter (fun i : Fin N => i ∈ T) = T := by ext i; simp
        have hTc_eq : Finset.univ.filter (fun i : Fin N => ¬ i ∈ T) = Tᶜ := by ext i; simp
        rw [hT_eq, hTc_eq]
        have hpartT : (∏ i ∈ T, pauli1 (embed p i) (mergeQubitCfg T u wu i) (mergeQubitCfg T v wv i)) =
            ∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i) := by
          rw [← Finset.prod_attach T]
          refine Finset.prod_bij (fun x _ => x) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => h) (fun b _ => ⟨b, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
          simp [embed, mergeQubitCfg, x.2]
        have hpartTc : (∏ i ∈ Tᶜ, pauli1 (embed p i) (mergeQubitCfg T u wu i) (mergeQubitCfg T v wv i)) =
            if wu = wv then 1 else 0 := by
          rw [← Finset.prod_attach Tᶜ]
          have hterm' : ∀ i ∈ Tᶜ.attach,
              pauli1 (embed p i.1) (mergeQubitCfg T u wu i.1) (mergeQubitCfg T v wv i.1) =
              if wu i = wv i then (1 : ℂ) else 0 := by
            intro i _
            have hnot : i.1 ∉ T := Finset.mem_compl.mp i.2
            simp only [embed, mergeQubitCfg, hnot, ↓reduceDIte, pauli1_zero_apply]
          rw [Finset.prod_congr rfl hterm']
          by_cases hw : wu = wv
          · subst hw; simp
          · simp only [hw, ↓reduceIte]
            have hex : ∃ i : {i : Fin N // i ∈ Tᶜ}, wu i ≠ wv i := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            rcases hex with ⟨i₀, hi₀⟩
            exact Finset.prod_eq_zero (Finset.mem_attach _ i₀) (by simp [hi₀])
        rw [hpartT, hpartTc, mul_comm]
      rw [Finset.sum_eq_single wu]
      · rw [hfac wu]; simp
      · intro wv _ hne; rw [hfac wv]; simp [Ne.symm hne]
      · intro hwu; exact absurd (Finset.mem_univ wu) hwu
    -- Now expand square and use 1-qubit completeness on T
    simp_rw [sq, htr_p]
    have hswap :
        (∑ p : {i : Fin N // i ∈ T} → Fin 4,
          (∑ u, ∑ v, (∏ i, pauli1 (p i) (u i) (v i)) * reducedDensity T ρ v u) *
          (∑ u', ∑ v', (∏ i, pauli1 (p i) (u' i) (v' i)) * reducedDensity T ρ v' u')) =
        ∑ u, ∑ v, ∑ u', ∑ v',
          reducedDensity T ρ v u * reducedDensity T ρ v' u' *
            (∏ i : {i : Fin N // i ∈ T}, ∑ q : Fin 4, pauli1 q (u i) (v i) * pauli1 q (u' i) (v' i)) := by
      have h1 : ∀ p : {i : Fin N // i ∈ T} → Fin 4,
          (∑ u, ∑ v, (∏ i, pauli1 (p i) (u i) (v i)) * reducedDensity T ρ v u) *
          (∑ u', ∑ v', (∏ i, pauli1 (p i) (u' i) (v' i)) * reducedDensity T ρ v' u') =
          ∑ u, ∑ v, ∑ u', ∑ v',
            reducedDensity T ρ v u * reducedDensity T ρ v' u' *
              (∏ i, (pauli1 (p i) (u i) (v i) * pauli1 (p i) (u' i) (v' i))) := by
        intro p
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum (fun (i : {i : Fin N // i ∈ T}) (q : Fin 4) =>
        pauli1 q (u i) (v i) * pauli1 q (u' i) (v' i))).symm
    rw [hswap]
    simp_rw [pauli1_completeness]
    have hprod_id : ∀ u v u' v' : {i : Fin N // i ∈ T} → Fin 2,
        (∏ i : {i : Fin N // i ∈ T}, if u i = v' i ∧ v i = u' i then (2 : ℂ) else 0) =
        if u = v' ∧ v = u' then (2 : ℂ) ^ T.card else 0 := by
      intro u v u' v'
      by_cases h : u = v' ∧ v = u'
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ i, ¬ (u i = v' i ∧ v i = u' i) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hprod_id]
    have hred_herm : ∀ u v, reducedDensity T ρ u v = star (reducedDensity T ρ v u) := by
      intro u v
      unfold reducedDensity
      rw [star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h := congrFun (congrFun hρ (mergeQubitCfg T u w)) (mergeQubitCfg T v w)
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp [hred_herm u v]; ring
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp [Ne.symm hu']
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re] at hre
  have hpow_re : ((2 : ℂ) ^ T.card).re = (2 : ℝ) ^ T.card := by
    have h : (2 : ℂ) ^ T.card = (((2 : ℝ) ^ T.card : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hpow_im : ((2 : ℂ) ^ T.card).im = 0 := by
    have h : (2 : ℂ) ^ T.card = (((2 : ℝ) ^ T.card : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_im]
  rw [hpow_re, hpow_im, zero_mul, sub_zero] at hre
  have hlhs : (∑ p : {i : Fin N // i ∈ T} → Fin 4,
      ((((pauliN (embed p) * ρ).trace.re : ℝ) : ℂ) ^ 2).re) =
      ∑ p : {i : Fin N // i ∈ T} → Fin 4, ((pauliN (embed p) * ρ).trace.re) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => by
      have h : (((pauliN (embed p) * ρ).trace.re : ℝ) : ℂ) ^ 2 =
          ((((pauliN (embed p) * ρ).trace.re) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h, Complex.ofReal_re]
  rw [hlhs] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp [Complex.normSq_apply]

/-- Dual Parseval identity on any subsystem `T`:
`∑_{supp(P) ⊆ T} Re Tr(P ρ P ρ) = 2^|T| * ∑_{w, w'} normSq (ρ_{Tᶜ} w w')`. -/
lemma sum_supp_subset_slB {N : ℕ} (T : Finset (Fin N))
    {ρ : Matrix (QubitCfg N) (QubitCfg N) ℂ} (hρ : ρᴴ = ρ) :
    (∑ P : PauliOp N, if pauliSupp P ⊆ T then (pauliN P * ρ * pauliN P * ρ).trace.re else 0) =
      (2 : ℝ) ^ T.card *
        ∑ w : {i : Fin N // i ∈ Tᶜ} → Fin 2,
        ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
          Complex.normSq (reducedDensity Tᶜ ρ w w') := by
  let embed : ({i : Fin N // i ∈ T} → Fin 4) → PauliOp N := fun p i =>
    if hi : i ∈ T then p ⟨i, hi⟩ else 0
  have hsum_bij :
      (∑ P : PauliOp N, if pauliSupp P ⊆ T then (pauliN P * ρ * pauliN P * ρ).trace.re else 0) =
      ∑ p : {i : Fin N // i ∈ T} → Fin 4, (pauliN (embed p) * ρ * pauliN (embed p) * ρ).trace.re := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ => embed p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hne : embed p i ≠ 0 := (Finset.mem_filter.mp hi).2
      by_contra hnot
      exact hne (by simp [embed, hnot])
    · intro p₁ _ p₂ _ heq
      funext i
      have hi := congrFun heq i.1
      simpa [embed, i.2] using hi
    · intro P hP
      have hsub : pauliSupp P ⊆ T := (Finset.mem_filter.mp hP).2
      refine ⟨fun i => P i.1, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ T
      · simp [embed, hi]
      · simp only [embed, hi, ↓reduceDIte]
        symm
        by_contra hne
        exact hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    · intro _ _; rfl
  rw [hsum_bij]
  -- Evaluate in ℂ using completeness on T: ∑_{p} (P_p ρ P_p)_{(u,w),(u',w')} = 2^|T| δ_{u,u'} ρ_{Tᶜ}(w,w')
  have hC :
      (∑ p : {i : Fin N // i ∈ T} → Fin 4, (pauliN (embed p) * ρ * pauliN (embed p) * ρ).trace) =
      ((2 : ℂ) ^ T.card) *
        ∑ w : {i : Fin N // i ∈ Tᶜ} → Fin 2,
        ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
          reducedDensity Tᶜ ρ w w' * star (reducedDensity Tᶜ ρ w w') := by
    -- Twirl identity: ∑_p (pauliN (embed p) * ρ * pauliN (embed p)) (merge u w) (merge u' w')
    --   = (if u = u' then 2^|T| else 0) * reducedDensity Tᶜ ρ w w'
    have htwirl : ∀ (u u' : {i : Fin N // i ∈ T} → Fin 2)
        (w w' : {i : Fin N // i ∈ Tᶜ} → Fin 2),
        (∑ p : {i : Fin N // i ∈ T} → Fin 4,
          (pauliN (embed p) * ρ * pauliN (embed p)) (mergeQubitCfg T u w) (mergeQubitCfg T u' w')) =
        (if u = u' then (2 : ℂ) ^ T.card else 0) *
          (∑ v : {i : Fin N // i ∈ T} → Fin 2,
            ρ (mergeQubitCfg T v w) (mergeQubitCfg T v w')) := by
      intro u u' w w'
      have hfactor : ∀ (p : {i : Fin N // i ∈ T} → Fin 4)
          (a b : {i : Fin N // i ∈ T} → Fin 2) (wa wb : {i : Fin N // i ∈ Tᶜ} → Fin 2),
          pauliN (embed p) (mergeQubitCfg T a wa) (mergeQubitCfg T b wb) =
            (if wa = wb then 1 else 0) * (∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (a i) (b i)) := by
        intro p a b wa wb
        unfold pauliN
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ T)]
        have hT_eq : Finset.univ.filter (fun i : Fin N => i ∈ T) = T := by ext i; simp
        have hTc_eq : Finset.univ.filter (fun i : Fin N => ¬ i ∈ T) = Tᶜ := by ext i; simp
        rw [hT_eq, hTc_eq]
        have hpartT : (∏ i ∈ T, pauli1 (embed p i) (mergeQubitCfg T a wa i) (mergeQubitCfg T b wb i)) =
            ∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (a i) (b i) := by
          rw [← Finset.prod_attach T]
          refine Finset.prod_bij (fun x _ => x) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => h) (fun b _ => ⟨b, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
          simp [embed, mergeQubitCfg, x.2]
        have hpartTc : (∏ i ∈ Tᶜ, pauli1 (embed p i) (mergeQubitCfg T a wa i) (mergeQubitCfg T b wb i)) =
            if wa = wb then 1 else 0 := by
          rw [← Finset.prod_attach Tᶜ]
          have hterm' : ∀ i ∈ Tᶜ.attach,
              pauli1 (embed p i.1) (mergeQubitCfg T a wa i.1) (mergeQubitCfg T b wb i.1) =
              if wa i = wb i then (1 : ℂ) else 0 := by
            intro i _
            have hnot : i.1 ∉ T := Finset.mem_compl.mp i.2
            simp only [embed, mergeQubitCfg, hnot, ↓reduceDIte, pauli1_zero_apply]
          rw [Finset.prod_congr rfl hterm']
          by_cases hw : wa = wb
          · subst hw; simp
          · simp only [hw, ↓reduceIte]
            have hex : ∃ i : {i : Fin N // i ∈ Tᶜ}, wa i ≠ wb i := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            rcases hex with ⟨i₀, hi₀⟩
            exact Finset.prod_eq_zero (Finset.mem_attach _ i₀) (by simp [hi₀])
        rw [hpartT, hpartTc, mul_comm]
      have hterm_p : ∀ p : {i : Fin N // i ∈ T} → Fin 4,
          (pauliN (embed p) * ρ * pauliN (embed p)) (mergeQubitCfg T u w) (mergeQubitCfg T u' w') =
          ∑ v : {i : Fin N // i ∈ T} → Fin 2,
          ∑ v' : {i : Fin N // i ∈ T} → Fin 2,
            ρ (mergeQubitCfg T v w) (mergeQubitCfg T v' w') *
              (∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i) * pauli1 (p i) (v' i) (u' i)) := by
        intro p
        simp only [Matrix.mul_apply]
        rw [← Equiv.sum_comp (splitQubitCfg T).symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp (splitQubitCfg T).symm, Fintype.sum_prod_type]
        simp only [splitQubitCfg_symm_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_eq_single w']
        · rw [hfactor p v' u' w' w']; simp only [↓reduceIte, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single w]
          · rw [hfactor p u v w w]; simp only [↓reduceIte, one_mul, Finset.prod_mul_distrib]; ring
          · intro wa _ hne; rw [hfactor p u v w wa]; simp [Ne.symm hne]
          · intro hw; exact absurd (Finset.mem_univ w) hw
        · intro wb _ hne
          rw [hfactor p v' u' wb w']; simp [hne]
        · intro hw'; exact absurd (Finset.mem_univ w') hw'
      simp_rw [hterm_p]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      -- Swap p inside v'
      have hinner :
          (∑ v' : {i : Fin N // i ∈ T} → Fin 2,
            ∑ p : {i : Fin N // i ∈ T} → Fin 4,
              ρ (mergeQubitCfg T v w) (mergeQubitCfg T v' w') *
                ∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i) * pauli1 (p i) (v' i) (u' i)) =
          (if u = u' then (2 : ℂ) ^ T.card else 0) *
            ρ (mergeQubitCfg T v w) (mergeQubitCfg T v w') := by
        have hcomp : ∀ v' : {i : Fin N // i ∈ T} → Fin 2,
            (∑ p : {i : Fin N // i ∈ T} → Fin 4,
              ρ (mergeQubitCfg T v w) (mergeQubitCfg T v' w') *
                ∏ i : {i : Fin N // i ∈ T}, pauli1 (p i) (u i) (v i) * pauli1 (p i) (v' i) (u' i)) =
            ρ (mergeQubitCfg T v w) (mergeQubitCfg T v' w') *
              (if u = u' ∧ v = v' then (2 : ℂ) ^ T.card else 0) := by
          intro v'
          rw [← Finset.mul_sum]
          congr 1
          rw [(Fintype.prod_sum (fun (i : {i : Fin N // i ∈ T}) (q : Fin 4) =>
            pauli1 q (u i) (v i) * pauli1 q (v' i) (u' i))).symm]
          simp_rw [pauli1_completeness]
          by_cases h : u = u' ∧ v = v'
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp only [h, ↓reduceIte]
            have hex : ∃ i, ¬ (u i = u' i ∧ v i = v' i) := by
              by_contra hall; push Not at hall
              exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
            rcases hex with ⟨i₀, hi₀⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        simp_rw [hcomp]
        rw [Finset.sum_eq_single v]
        · by_cases hu : u = u' <;> simp [hu, mul_comm]
        · intro v' _ hv'; simp [Ne.symm hv']
        · intro hv; exact absurd (Finset.mem_univ v) hv
      rw [hinner]
    -- Now compute trace of ∑_p (P_p ρ P_p) * ρ
    rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    simp only [Matrix.trace, Matrix.diag]
    have hmul_sum : ∀ x : QubitCfg N,
        ((∑ p : {i : Fin N // i ∈ T} → Fin 4, pauliN (embed p) * ρ * pauliN (embed p)) * ρ) x x =
        ∑ y : QubitCfg N,
          (∑ p : {i : Fin N // i ∈ T} → Fin 4,
            (pauliN (embed p) * ρ * pauliN (embed p)) x y) * ρ y x := fun x => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.sum_apply]
    simp_rw [hmul_sum]
    rw [← Equiv.sum_comp (splitQubitCfg T).symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp (splitQubitCfg T).symm, Fintype.sum_prod_type]
    simp only [splitQubitCfg_symm_apply]
    simp_rw [htwirl]
    -- Collapse u' = u directly on the goal (avoids 4-deep `rw` unification)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : ∀ u : {i : Fin N // i ∈ T} → Fin 2,
        (∑ u' : {i : Fin N // i ∈ T} → Fin 2,
         ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
           (if u = u' then (2 : ℂ) ^ T.card else 0) *
             (∑ v, ρ (mergeQubitCfg T v w) (mergeQubitCfg T v w')) *
             ρ (mergeQubitCfg T u' w') (mergeQubitCfg T u w)) =
        ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
          (2 : ℂ) ^ T.card *
            (∑ v, ρ (mergeQubitCfg T v w) (mergeQubitCfg T v w')) *
            ρ (mergeQubitCfg T u w') (mergeQubitCfg T u w) := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [Ne.symm hu']
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [Finset.sum_congr rfl fun u _ => h1 u]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    -- Identify `∑ v, ρ (merge T v w) (merge T v w') = reducedDensity Tᶜ ρ w w'`
    have hredTc : ∀ (a b : {i : Fin N // i ∈ Tᶜ} → Fin 2),
        (∑ v : {i : Fin N // i ∈ T} → Fin 2, ρ (mergeQubitCfg T v a) (mergeQubitCfg T v b)) =
        reducedDensity Tᶜ ρ a b := by
      intro a b
      unfold reducedDensity
      have hmem : ∀ {i : Fin N}, i ∈ Tᶜᶜ ↔ i ∈ T := fun {i} => by rw [compl_compl]
      refine Finset.sum_bij (fun v _ i => v ⟨i.1, hmem.mp i.2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro v₁ _ v₂ _ heq
        funext i
        exact congrFun heq ⟨i.1, hmem.mpr i.2⟩
      · intro u _
        refine ⟨fun i => u ⟨i.1, hmem.mpr i.2⟩, Finset.mem_univ _, ?_⟩
        funext i; rfl
      · intro v _
        congr 1
        · funext i
          unfold mergeQubitCfg
          by_cases hi : i ∈ T
          · have hnot : i ∉ Tᶜ := fun hc => (Finset.mem_compl.mp hc) hi
            simp [hi, hnot]
          · have hc : i ∈ Tᶜ := Finset.mem_compl.mpr hi
            simp [hi, hc]
        · funext i
          unfold mergeQubitCfg
          by_cases hi : i ∈ T
          · have hnot : i ∉ Tᶜ := fun hc => (Finset.mem_compl.mp hc) hi
            simp [hi, hnot]
          · have hc : i ∈ Tᶜ := Finset.mem_compl.mpr hi
            simp [hi, hc]
    rw [hredTc w w', hredTc w' w]
    congr 1
    unfold reducedDensity
    rw [star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := congrFun (congrFun hρ (mergeQubitCfg Tᶜ w' v)) (mergeQubitCfg Tᶜ w v)
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re] at hre
  have hpow_re : ((2 : ℂ) ^ T.card).re = (2 : ℝ) ^ T.card := by
    have h : (2 : ℂ) ^ T.card = (((2 : ℝ) ^ T.card : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hpow_im : ((2 : ℂ) ^ T.card).im = 0 := by
    have h : (2 : ℂ) ^ T.card = (((2 : ℝ) ^ T.card : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_im]
  rw [hpow_re, hpow_im, zero_mul, sub_zero] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  simp [Complex.normSq_apply]

/-- Core 4-line purification purity inequality for any subset `T`:
`Tr(ρ_{Tᶜ}^2) ≤ R * Tr(ρ_T^2)` for any rank-`≤ R` state `ρ = V * Vᴴ`. -/
lemma purity_compl_le_rank_mul_purity {N R : ℕ} (s : PhysicalRankState N R) (T : Finset (Fin N)) :
    (∑ w : {i : Fin N // i ∈ Tᶜ} → Fin 2,
     ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
       Complex.normSq (reducedDensity Tᶜ s.rho w w')) ≤
    (R : ℝ) *
      (∑ u : {i : Fin N // i ∈ T} → Fin 2,
       ∑ u' : {i : Fin N // i ∈ T} → Fin 2,
         Complex.normSq (reducedDensity T s.rho u u')) := by
  let G : ({i : Fin N // i ∈ Tᶜ} → Fin 2) → ({i : Fin N // i ∈ Tᶜ} → Fin 2) → Fin R → Fin R → ℂ :=
    fun w w' r r' =>
      ∑ u : {i : Fin N // i ∈ T} → Fin 2,
        s.V (mergeQubitCfg T u w) r * star (s.V (mergeQubitCfg T u w') r')
  -- 1. `reducedDensity Tᶜ s.rho w w' = ∑ r, G w w' r r`
  have hTc : ∀ w w', reducedDensity Tᶜ s.rho w w' = ∑ r : Fin R, G w w' r r := by
    intro w w'
    unfold reducedDensity PhysicalRankState.rho G
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmem : ∀ {i : Fin N}, i ∈ Tᶜᶜ ↔ i ∈ T := fun {i} => by rw [compl_compl]
    refine Finset.sum_bij (fun v _ i => v ⟨i.1, hmem.mpr i.2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro v₁ _ v₂ _ heq
      funext i; exact congrFun heq ⟨i.1, hmem.mp i.2⟩
    · intro u _
      exact ⟨fun i => u ⟨i.1, hmem.mp i.2⟩, Finset.mem_univ _, rfl⟩
    · intro v _
      have hmerge : ∀ a : {i : Fin N // i ∈ Tᶜ} → Fin 2,
          mergeQubitCfg Tᶜ a v = mergeQubitCfg T (fun i => v ⟨i.1, hmem.mpr i.2⟩) a := by
        intro a
        funext i; unfold mergeQubitCfg
        by_cases hi : i ∈ T
        · have hnot : i ∉ Tᶜ := fun hc => (Finset.mem_compl.mp hc) hi
          simp [hi, hnot]
        · have hc : i ∈ Tᶜ := Finset.mem_compl.mpr hi
          simp [hi, hc]
      rw [hmerge w, hmerge w']
  -- 2. `∑ u u', normSq (reducedDensity T s.rho u u') = ∑ w w' r r', normSq (G w w' r r')`
  have hT_eq :
      (∑ u : {i : Fin N // i ∈ T} → Fin 2,
       ∑ u' : {i : Fin N // i ∈ T} → Fin 2,
         Complex.normSq (reducedDensity T s.rho u u')) =
      ∑ w : {i : Fin N // i ∈ Tᶜ} → Fin 2,
      ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
      ∑ r : Fin R, ∑ r' : Fin R, Complex.normSq (G w w' r r') := by
    have hC :
        (∑ u : {i : Fin N // i ∈ T} → Fin 2,
         ∑ u' : {i : Fin N // i ∈ T} → Fin 2,
           reducedDensity T s.rho u u' * star (reducedDensity T s.rho u u')) =
        ∑ w : {i : Fin N // i ∈ Tᶜ} → Fin 2,
        ∑ w' : {i : Fin N // i ∈ Tᶜ} → Fin 2,
        ∑ r : Fin R, ∑ r' : Fin R, G w w' r r' * star (G w w' r r') := by
      simp only [reducedDensity, PhysicalRankState.rho, G, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
      let F : ({i : Fin N // i ∈ T} → Fin 2) → ({i : Fin N // i ∈ T} → Fin 2) →
          ({i : Fin N // i ∈ Tᶜ} → Fin 2) → ({i : Fin N // i ∈ Tᶜ} → Fin 2) →
          Fin R → Fin R → ℂ := fun u u' w w' r r' =>
        (s.V (mergeQubitCfg T u w) r * star (s.V (mergeQubitCfg T u w') r')) *
        (star (s.V (mergeQubitCfg T u' w) r) * s.V (mergeQubitCfg T u' w') r')
      trans (∑ u, ∑ u', ∑ w, ∑ w', ∑ r, ∑ r', F u u' w w' r r')
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        trans (∑ r, ∑ w', ∑ r', F u u' w w' r r')
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => by dsimp [F]; ring
        · exact Finset.sum_comm
      · symm
        trans (∑ w, ∑ w', ∑ r, ∑ r', ∑ u, ∑ u', F u u' w w' r r')
        · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => by dsimp [F]; ring
        · have h1 : ∀ w w' r, (∑ r', ∑ u, ∑ u', F u u' w w' r r') = ∑ u, ∑ r', ∑ u', F u u' w w' r r' :=
            fun _ _ _ => Finset.sum_comm
          simp_rw [h1]
          have h2 : ∀ w w', (∑ r, ∑ u, ∑ r', ∑ u', F u u' w w' r r') = ∑ u, ∑ r, ∑ r', ∑ u', F u u' w w' r r' :=
            fun _ _ => Finset.sum_comm
          simp_rw [h2]
          have h3 : ∀ w, (∑ w', ∑ u, ∑ r, ∑ r', ∑ u', F u u' w w' r r') = ∑ u, ∑ w', ∑ r, ∑ r', ∑ u', F u u' w w' r r' :=
            fun _ => Finset.sum_comm
          simp_rw [h3]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h4 : ∀ w w' r, (∑ r', ∑ u', F u u' w w' r r') = ∑ u', ∑ r', F u u' w w' r r' :=
            fun _ _ _ => Finset.sum_comm
          simp_rw [h4]
          have h5 : ∀ w w', (∑ r, ∑ u', ∑ r', F u u' w w' r r') = ∑ u', ∑ r, ∑ r', F u u' w w' r r' :=
            fun _ _ => Finset.sum_comm
          simp_rw [h5]
          have h6 : ∀ w, (∑ w', ∑ u', ∑ r, ∑ r', F u u' w w' r r') = ∑ u', ∑ w', ∑ r, ∑ r', F u u' w w' r r' :=
            fun _ => Finset.sum_comm
          simp_rw [h6]
          exact Finset.sum_comm
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum] at hre
    have hns : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      simp [Complex.normSq_apply]
    simp_rw [hns] at hre
    exact hre
  -- 3. Apply Cauchy–Schwarz on `Fin R` for each `(w, w')`
  rw [hT_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w' _ => ?_
  rw [hTc w w']
  calc Complex.normSq (∑ r : Fin R, G w w' r r)
      ≤ (R : ℝ) * ∑ r : Fin R, Complex.normSq (G w w' r r) :=
        normSq_sum_le_card_mul_sum_normSq (fun r => G w w' r r)
    _ ≤ (R : ℝ) * ∑ r : Fin R, ∑ r' : Fin R, Complex.normSq (G w w' r r') := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
        refine Finset.sum_le_sum fun r _ =>
          Finset.single_le_sum (f := fun r' => Complex.normSq (G w w' r r'))
            (fun r' _ => Complex.normSq_nonneg _) (Finset.mem_univ r)

/-- **B5**: Complementary purification purity bound `0 ≤ diffDcReal N R (slA s.rho) t`. -/
theorem diffDcReal_nonneg {N R : ℕ} (s : PhysicalRankState N R) (t : ℕ) (_ht : t ≤ N) :
    0 ≤ diffDcReal N R (slA s.rho) t := by
  -- Step 1: Double-count `∑_{|T|=t} ∑_{supp(P) ⊆ T} f(P) = ∑_{j ≤ t} C(N-j, t-j) ∑_{wt(P)=j} f(P)`
  have hcount : ∀ f : PauliOp N → ℝ,
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        ∑ P : PauliOp N, if pauliSupp P ⊆ T then f P else 0) =
      ∑ j : Fin (N + 1),
        if j.val ≤ t then
          (fastChoose (N - j.val) (t - j.val) : ℝ) *
            (∑ P : PauliOp N, if pauliWeight P = j.val then f P else 0)
        else 0 := by
    intro f
    rw [Finset.sum_comm]
    -- For each P, count `{T ∈ powersetCard t univ | pauliSupp P ⊆ T}`
    have hP : ∀ P : PauliOp N,
        (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
          if pauliSupp P ⊆ T then f P else 0) =
        (if pauliWeight P ≤ t then (fastChoose (N - pauliWeight P) (t - pauliWeight P) : ℝ) * f P else 0) := by
      intro P
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hle : pauliWeight P ≤ t
      · simp only [hle, ↓reduceIte, fastChoose_eq_choose]
        congr 1
        norm_cast
        let A := pauliSupp P
        have hbij :
            (((Finset.univ : Finset (Fin N)).powersetCard t).filter (fun T => A ⊆ T)).card =
            (Aᶜ.powersetCard (t - A.card)).card := by
          refine Finset.card_bij (fun T _ => T \ A) ?_ ?_ ?_
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hTp, hsub⟩
            have hcard : T.card = t := (Finset.mem_powersetCard.mp hTp).2
            rw [Finset.mem_powersetCard]
            refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 := (Finset.mem_filter.mp hT₁).2
            have h2 := (Finset.mem_filter.mp hT₂).2
            calc T₁ = (T₁ \ A) ∪ A := (Finset.sdiff_union_of_subset h1).symm
              _ = (T₂ \ A) ∪ A := by rw [heq]
              _ = T₂ := Finset.sdiff_union_of_subset h2
          · intro S hS
            rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
            have hdisj : Disjoint S A := by
              rw [Finset.disjoint_left]
              intro x hxS hxA
              exact (Finset.mem_compl.mp (hSsub hxS)) hxA
            refine ⟨S ∪ A, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
              rw [Finset.card_union_of_disjoint hdisj, hScard]
              dsimp only [A]; unfold pauliWeight at hle; omega
            · exact Finset.union_sdiff_cancel_right hdisj
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
        rfl
      · simp only [hle, ↓reduceIte]
        have hempty : ((Finset.univ : Finset (Fin N)).powersetCard t).filter (fun T => pauliSupp P ⊆ T) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro T hT hsub
          have hcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
          have hle' : (pauliSupp P).card ≤ T.card := Finset.card_le_card hsub
          unfold pauliWeight at hle; omega
        rw [hempty]; simp
    simp_rw [hP]
    -- Group P by j = pauliWeight P ∈ Fin (N + 1)
    have hgroup : ∀ P : PauliOp N,
        (if pauliWeight P ≤ t then (fastChoose (N - pauliWeight P) (t - pauliWeight P) : ℝ) * f P else 0) =
        ∑ j : Fin (N + 1), if pauliWeight P = j.val then
          (if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) * f P else 0) else 0 := by
      intro P
      have hlt : pauliWeight P < N + 1 := by
        have hle : (pauliSupp P).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        unfold pauliWeight; omega
      rw [Finset.sum_eq_single ⟨pauliWeight P, hlt⟩]
      · simp
      · intro j _ hj
        have hne : pauliWeight P ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hgroup]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hle
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
    · simp
  -- Step 2: Apply `hcount` to `R * slA - slB`
  have hdiff :
      diffDcReal N R (slA s.rho) t =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        ((R : ℝ) * (∑ P : PauliOp N, if pauliSupp P ⊆ T then ((pauliN P * s.rho).trace.re) ^ 2 else 0) -
         (∑ P : PauliOp N, if pauliSupp P ⊆ T then (pauliN P * s.rho * pauliN P * s.rho).trace.re else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcount, hcount, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold diffDcReal
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [macWilliamsReal_eq_slB (rho_conjTranspose s) j.val]
    unfold slA slB
    split_ifs <;> ring
  rw [hdiff]
  refine Finset.sum_nonneg fun T _ => ?_
  rw [sum_supp_subset_slA T (rho_conjTranspose s), sum_supp_subset_slB T (rho_conjTranspose s)]
  have hpur := purity_compl_le_rank_mul_purity s T
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ T.card := by positivity
  nlinarith

-- ---------------------------------------------------------------------------
-- B6: End-to-End Physical Bridge & Unconditional Physical Rank Lower Bounds
-- ---------------------------------------------------------------------------

/-- **B6 (Main Bridge Theorem)**: Every `k`-uniform `N`-qubit physical density matrix
of rank at most `R` satisfies `UniformRankSystemReal N k R`. -/
noncomputable def toUniformRankSystemReal {N k R : ℕ}
    (s : PhysicalRankState N R) (hunif : IsKUniform k s.rho) :
    UniformRankSystemReal N k R where
  a := slA s.rho
  ha0 := slA_zero s
  ha_unif := slA_k_uniform hunif
  ha_nonneg := slA_nonneg s.rho
  hs_nonneg := fun m _ => shadowTransformReal_nonneg s m
  hD_nonneg := diffDReal_nonneg s
  hDc_nonneg := fun t ht => diffDcReal_nonneg s t ht

/-- **End-to-End Physical Theorem (`μ_9 ≥ 4`)**:
No 9-qubit 4-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 3` exists. -/
theorem mu9_ge_4_physical (s : PhysicalRankState 9 3) (hunif : IsKUniform 4 s.rho) : False :=
  rank_lower_bound_N9_excludes_R3_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_11 ≥ 2`)**:
No 11-qubit 5-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 1` exists. -/
theorem mu11_ge_2_physical (s : PhysicalRankState 11 1) (hunif : IsKUniform 5 s.rho) : False :=
  rank_lower_bound_N11_excludes_R1_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_13 ≥ 9`)**:
No 13-qubit 6-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 8` exists. -/
theorem mu13_ge_9_physical (s : PhysicalRankState 13 8) (hunif : IsKUniform 6 s.rho) : False :=
  rank_lower_bound_N13_excludes_R8_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_15 ≥ 8`)**:
No 15-qubit 7-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 7` exists. -/
theorem mu15_ge_8_physical (s : PhysicalRankState 15 7) (hunif : IsKUniform 7 s.rho) : False :=
  rank_lower_bound_N15_excludes_R7_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_17 ≥ 23`)**:
No 17-qubit 8-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 22` exists. -/
theorem mu17_ge_23_physical (s : PhysicalRankState 17 22) (hunif : IsKUniform 8 s.rho) : False :=
  rank_lower_bound_N17_excludes_R22_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_19 ≥ 19`)**:
No 19-qubit 9-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 18` exists. -/
theorem mu19_ge_19_physical (s : PhysicalRankState 19 18) (hunif : IsKUniform 9 s.rho) : False :=
  rank_lower_bound_N19_excludes_R18_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_21 ≥ 56`)**:
No 21-qubit 10-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 55` exists. -/
theorem mu21_ge_56_physical (s : PhysicalRankState 21 55) (hunif : IsKUniform 10 s.rho) : False :=
  rank_lower_bound_N21_excludes_R55_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_23 ≥ 48`)**:
No 23-qubit 11-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 47` exists. -/
theorem mu23_ge_48_physical (s : PhysicalRankState 23 47) (hunif : IsKUniform 11 s.rho) : False :=
  rank_lower_bound_N23_excludes_R47_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_25 ≥ 140`)**:
No 25-qubit 12-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 139` exists. -/
theorem mu25_ge_140_physical (s : PhysicalRankState 25 139) (hunif : IsKUniform 12 s.rho) : False :=
  rank_lower_bound_N25_excludes_R139_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_27 ≥ 120`)**:
No 27-qubit 13-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 119` exists. -/
theorem mu27_ge_120_physical (s : PhysicalRankState 27 119) (hunif : IsKUniform 13 s.rho) : False :=
  rank_lower_bound_N27_excludes_R119_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_29 ≥ 399`)**:
No 29-qubit 14-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 398` exists. -/
theorem mu29_ge_399_physical (s : PhysicalRankState 29 398) (hunif : IsKUniform 14 s.rho) : False :=
  rank_lower_bound_N29_excludes_R398_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_31 ≥ 300`)**:
No 31-qubit 15-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 299` exists. -/
theorem mu31_ge_300_physical (s : PhysicalRankState 31 299) (hunif : IsKUniform 15 s.rho) : False :=
  rank_lower_bound_N31_excludes_R299_real (toUniformRankSystemReal s hunif)

/-- **End-to-End Physical Theorem (`μ_33 ≥ 859`)**:
No 33-qubit 16-uniform physical density matrix `ρ = V * Vᴴ` of trace `1` and rank `≤ 858` exists. -/
theorem mu33_ge_859_physical (s : PhysicalRankState 33 858) (hunif : IsKUniform 16 s.rho) : False :=
  rank_lower_bound_N33_excludes_R858_real (toUniformRankSystemReal s hunif)

end Oqp35Ame.DensityMatrixBridge
