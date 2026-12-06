module

public import Oqp35Ame.Ame13_26Core
public import Oqp35Ame.Ame13_26Cert
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# End-to-End Complex Hilbert-Space Proof of Pandya's `AME(13, 26)`
(arXiv:2612.00509v1, Sec. IV.4)

Bridges the pure-kernel `𝔽_13` orbit certificates in `Oqp35Ame.Ame13_26Cert` directly to
the `26^13`-dimensional complex pure state
  `ψ(x, y) = (26^13)^(-1/2) * (-1)^{f_G(x)} * ω^{x^T B y + f_C(y)}`
on `Fin 13 → Fin 2 × Fin 13`, proving:
  1. `pandya_ame13_26_unit_norm`: `∑ x y, ‖ψ(x, y)‖² = 1`.
  2. `pandya_ame13_26_is_ame`: For EVERY 6-subset `A : Finset (Fin 13)` with `A.card = 6`,
     the 6-party reduced density matrix `ρ_A` equals `(26^6)⁻¹ * I`.
-/

@[expose] public section

namespace Oqp35Ame.Ame13_26Bridge

open scoped BigOperators
open Oqp35Ame.Ame13_26 Oqp35Ame.Ame13_26Cert

-- ---------------------------------------------------------------------------
-- 1. Complex Root-of-Unity & Exponential Sum Lemmas
-- ---------------------------------------------------------------------------

private lemma star_omega13 : starRingEnd ℂ omega13 = omega13⁻¹ := by
  unfold omega13
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma omega13_ne_zero : omega13 ≠ 0 := by
  unfold omega13
  exact Complex.exp_ne_zero _

private lemma norm_omega13 : ‖omega13‖ = 1 := by
  unfold omega13
  have h : (2 * Real.pi * Complex.I / 13 : ℂ) = ((2 * Real.pi / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_omega13_pow (n : ℕ) : starRingEnd ℂ (omega13 ^ n) = omega13 ^ (-(n : ℤ)) := by
  rw [map_pow, star_omega13, zpow_neg, zpow_natCast, inv_pow]

private lemma omega13_zpow_eq_one_iff (r : ℤ) :
    omega13 ^ r = 1 ↔ (13 : ℤ) ∣ r := by
  unfold omega13
  rw [← Complex.exp_intCast_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero
    have hmul : ((r : ℂ) / 13) * (2 * Real.pi * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((r : ℂ) / 13) * (2 * Real.pi * Complex.I)
          = (r : ℂ) * (2 * Real.pi * Complex.I / 13) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have hdiv : (r : ℂ) / 13 = (k : ℂ) := mul_right_cancel₀ hpi hmul
    have hr : (r : ℂ) = (13 * k : ℤ) := by
      push_cast
      calc (r : ℂ) = ((r : ℂ) / 13) * 13 := by field_simp
        _ = (k : ℂ) * 13 := by rw [hdiv]
        _ = 13 * (k : ℂ) := by ring
    exact ⟨k, Int.cast_injective hr⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma omega13_zpow_congr {a b : ℤ} (h : (a : ZMod 13) = (b : ZMod 13)) :
    omega13 ^ a = omega13 ^ b := by
  have hdvd : ((13 : ℕ) : ℤ) ∣ (a - b) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 13).mp (by push_cast; exact sub_eq_zero.mpr h)
  have h1 : omega13 ^ (a - b) = 1 := (omega13_zpow_eq_one_iff (a - b)).mpr (by simpa using hdvd)
  calc omega13 ^ a = omega13 ^ ((a - b) + b) := by ring_nf
    _ = omega13 ^ (a - b) * omega13 ^ b := zpow_add₀ omega13_ne_zero (a - b) b
    _ = omega13 ^ b := by rw [h1, one_mul]

/-- Character orthogonality over `𝔽_13`: if `r ≠ 0` in `ZMod 13`, then `∑ y : Fin 13, ω^(r*y) = 0`. -/
theorem sum_omega13_eq_zero (r : ℤ) (hr : (r : ZMod 13) ≠ 0) :
    (∑ y : Fin 13, omega13 ^ (r * (y.val : ℤ))) = 0 := by
  have hne : omega13 ^ r ≠ 1 := by
    intro h1
    have hdvd : ((13 : ℕ) : ℤ) ∣ r := by simpa using (omega13_zpow_eq_one_iff r).mp h1
    exact hr ((ZMod.intCast_zmod_eq_zero_iff_dvd r 13).mpr hdvd)
  have hgeom : (∑ y ∈ Finset.range 13, (omega13 ^ r) ^ y) = 0 := by
    have hmul := geom_sum_mul (omega13 ^ r) 13
    have hpow : (omega13 ^ r) ^ 13 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, omega13_pow_thirteen, one_zpow]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  have hfin : (∑ y : Fin 13, omega13 ^ (r * (y.val : ℤ))) =
      ∑ y ∈ Finset.range 13, (omega13 ^ r) ^ y := by
    rw [Fin.sum_univ_eq_sum_range (fun y => omega13 ^ (r * (y : ℤ))) 13]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [zpow_mul, zpow_natCast]
  rw [hfin, hgeom]

private lemma neg_one_zpow_congr {a b : ℤ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hdvd : ((2 : ℕ) : ℤ) ∣ (a - b) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).mp (by push_cast; exact sub_eq_zero.mpr h)
  rcases hdvd with ⟨k, hk⟩
  have h1 : (-1 : ℂ) ^ (a - b) = 1 := by
    rw [hk, zpow_mul]
    norm_num
  calc (-1 : ℂ) ^ a = (-1 : ℂ) ^ ((a - b) + b) := by ring_nf
    _ = (-1 : ℂ) ^ (a - b) * (-1 : ℂ) ^ b := zpow_add₀ (by norm_num) (a - b) b
    _ = (-1 : ℂ) ^ b := by rw [h1, one_mul]

private lemma sum_fin2_phase (σ c : ℤ) :
    (∑ x : Fin 2, (-1 : ℂ) ^ (σ * (x.val : ℤ)) * omega13 ^ (c * (x.val : ℤ))) =
      1 + (-1 : ℂ) ^ σ * omega13 ^ c := by
  rw [Fin.sum_univ_two]
  simp

private lemma binary_phase_zpow_vanish (σ c : ℤ)
    (hσ : (σ : ZMod 2) = 1) (hc : (c : ZMod 13) = 0) :
    (1 : ℂ) + (-1 : ℂ) ^ σ * omega13 ^ c = 0 := by
  have h1 : (-1 : ℂ) ^ σ = (-1 : ℂ) ^ (1 : ℤ) := neg_one_zpow_congr (by simpa using hσ)
  have h2 : omega13 ^ c = omega13 ^ (0 : ℤ) := omega13_zpow_congr (by simpa using hc)
  rw [h1, h2]
  norm_num

-- ---------------------------------------------------------------------------
-- 2. Definition of Pandya's 26^13-Dimensional Pure State `ψ` and Marginals `ρ_A`
-- ---------------------------------------------------------------------------

/-- Binary quadratic form `f_G(x) = ∑_{i < j} G13(i, j) * x_i * x_j`. -/
def fG (x : Fin 13 → Fin 2) : ℕ :=
  ∑ i : Fin 13, ∑ j : Fin 13, if i < j then G13 i.val j.val * (x i).val * (x j).val else 0

/-- 13-ary quadratic form `f_C(y) = ∑_{i < j} C13(i, j) * y_i * y_j`. -/
def fC (y : Fin 13 → Fin 13) : ℕ :=
  ∑ i : Fin 13, ∑ j : Fin 13, if i < j then C13 i.val j.val * (y i).val * (y j).val else 0

/-- Mixed bilinear phase `x^T B y = ∑_{i, j} B13(i, j) * x_i * y_j`. -/
def fB (x : Fin 13 → Fin 2) (y : Fin 13 → Fin 13) : ℕ :=
  ∑ i : Fin 13, ∑ j : Fin 13, B13 i.val j.val * (x i).val * (y j).val

/-- Unnormalized unit-modulus amplitude `Φ(x, y) = (-1)^{f_G(x)} * ω^{x^T B y + f_C(y)}`. -/
noncomputable def pandyaAmp (x : Fin 13 → Fin 2) (y : Fin 13 → Fin 13) : ℂ :=
  (-1 : ℂ) ^ (fG x) * omega13 ^ (fB x y + fC y)

/-- Normalization scalar `(26^13)^(-1/2)` in `ℂ`. -/
noncomputable def normScale13 : ℂ :=
  ((Real.sqrt ((26 : ℝ) ^ 13))⁻¹ : ℝ)

/-- Normalized `AME(13, 26)` pure statevector `ψ(x, y) = (26^13)^(-1/2) * Φ(x, y)`. -/
noncomputable def pandyaState (x : Fin 13 → Fin 2) (y : Fin 13 → Fin 13) : ℂ :=
  normScale13 * pandyaAmp x y

private lemma norm_pandyaAmp (x : Fin 13 → Fin 2) (y : Fin 13 → Fin 13) :
    ‖pandyaAmp x y‖ = 1 := by
  unfold pandyaAmp
  rw [norm_mul, norm_pow, norm_pow, norm_omega13]
  norm_num

private lemma norm_normScale13_sq : ‖normScale13‖ ^ 2 = ((26 : ℝ) ^ 13)⁻¹ := by
  unfold normScale13
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (by positivity)]

private lemma normScale13_mul_conj :
    normScale13 * starRingEnd ℂ normScale13 = (((26 : ℝ) ^ 13)⁻¹ : ℂ) := by
  unfold normScale13
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

/-- `pandyaState` has exact unit `ℓ²` norm in `(ℂ^26)^{⊗ 13}`. -/
theorem pandya_ame13_26_unit_norm :
    (∑ x : Fin 13 → Fin 2, ∑ y : Fin 13 → Fin 13, ‖pandyaState x y‖ ^ 2) = 1 := by
  have hterm : ∀ x y, ‖pandyaState x y‖ ^ 2 = ((26 : ℝ) ^ 13)⁻¹ := by
    intro x y
    unfold pandyaState
    rw [norm_mul, norm_pandyaAmp, mul_one, norm_normScale13_sq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Merge a configuration on `A` and a configuration on `Aᶜ` into a full 13-party configuration. -/
def mergeCfg {α : Type*} (A : Finset (Fin 13))
    (fA : {i : Fin 13 // i ∈ A} → α) (fT : {j : Fin 13 // j ∈ Aᶜ} → α) : Fin 13 → α :=
  fun i => if hi : i ∈ A then fA ⟨i, hi⟩ else fT ⟨i, Finset.mem_compl.mpr hi⟩

/-- Exact entry `ρ_A((xA, yA), (xA', yA'))` of the 6-party reduced density matrix on cut `A`. -/
noncomputable def rhoA (A : Finset (Fin 13))
    (xA xA' : {i : Fin 13 // i ∈ A} → Fin 2)
    (yA yA' : {i : Fin 13 // i ∈ A} → Fin 13) : ℂ :=
  ∑ xT : {j : Fin 13 // j ∈ Aᶜ} → Fin 2,
    ∑ yT : {j : Fin 13 // j ∈ Aᶜ} → Fin 13,
      pandyaState (mergeCfg A xA xT) (mergeCfg A yA yT) *
      starRingEnd ℂ (pandyaState (mergeCfg A xA' xT) (mergeCfg A yA' yT))

-- ---------------------------------------------------------------------------
-- 3. Exact Quadratic-Form Difference & Partial-Trace Factorization
-- ---------------------------------------------------------------------------

private lemma quad_symm_diff_factor {M : Fin 13 → Fin 13 → ℕ}
    (hsymm : ∀ i j, M i j = M j i) (A : Finset (Fin 13))
    (fA fA' : {i : Fin 13 // i ∈ A} → ℕ) (fT : {j : Fin 13 // j ∈ Aᶜ} → ℕ) :
    ((∑ i : Fin 13, ∑ j : Fin 13, if i < j then M i j * mergeCfg A fA fT i * mergeCfg A fA fT j else 0 : ℕ) : ℤ) -
    ((∑ i : Fin 13, ∑ j : Fin 13, if i < j then M i j * mergeCfg A fA' fT i * mergeCfg A fA' fT j else 0 : ℕ) : ℤ) =
    (∑ a ∈ A, ∑ a' ∈ A, if a < a' then (M a a' : ℤ) * (((mergeCfg A fA fT a : ℕ) : ℤ) * ((mergeCfg A fA fT a' : ℕ) : ℤ) -
      ((mergeCfg A fA' fT a : ℕ) : ℤ) * ((mergeCfg A fA' fT a' : ℕ) : ℤ)) else 0) +
    ∑ j : {j : Fin 13 // j ∈ Aᶜ},
      (∑ a : {a : Fin 13 // a ∈ A}, (M j.val a.val : ℤ) * ((fA a : ℤ) - (fA' a : ℤ))) * (fT j : ℤ) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i : Fin 13,
      (∑ j : Fin 13, if i < j then (M i j : ℤ) * ((mergeCfg A fA fT i : ℕ) : ℤ) * ((mergeCfg A fA fT j : ℕ) : ℤ) else 0) -
      (∑ j : Fin 13, if i < j then (M i j : ℤ) * ((mergeCfg A fA' fT i : ℕ) : ℤ) * ((mergeCfg A fA' fT j : ℕ) : ℤ) else 0) =
      ∑ j : Fin 13, if i < j then (M i j : ℤ) *
        (((mergeCfg A fA fT i : ℕ) : ℤ) * ((mergeCfg A fA fT j : ℕ) : ℤ) -
         ((mergeCfg A fA' fT i : ℕ) : ℤ) * ((mergeCfg A fA' fT j : ℕ) : ℤ)) else 0 := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [hinner]
  have hsplit_i : ∀ F : Fin 13 → ℤ, (∑ i : Fin 13, F i) = (∑ i ∈ A, F i) + (∑ i ∈ Aᶜ, F i) := by
    intro F
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit_i]
  simp_rw [hsplit_i (fun j => _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hTT : (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, if i < j then (M i j : ℤ) *
      (((mergeCfg A fA fT i : ℕ) : ℤ) * ((mergeCfg A fA fT j : ℕ) : ℤ) -
       ((mergeCfg A fA' fT i : ℕ) : ℤ) * ((mergeCfg A fA' fT j : ℕ) : ℤ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi' : i ∉ A := Finset.mem_compl.mp hi
    have hj' : j ∉ A := Finset.mem_compl.mp hj
    simp [mergeCfg, hi', hj']
  rw [hTT, add_zero, add_assoc]
  congr 1
  rw [Finset.sum_comm (s := A) (t := Aᶜ), ← Finset.sum_add_distrib]
  rw [← Finset.sum_coe_sort Aᶜ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hjA : j.val ∉ A := Finset.mem_compl.mp j.property
  have hne : a.val ≠ j.val := fun h => hjA (h ▸ a.property)
  simp only [mergeCfg, a.property, hjA, ↓reduceDIte]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ j.val < a.val := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hnot, ↓reduceIte, add_zero, hsymm j.val a.val]
    ring
  · have hnot : ¬ a.val < j.val := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hnot, ↓reduceIte, zero_add]
    ring

private lemma bilinear_diff_factor (A : Finset (Fin 13))
    (xA xA' : {i : Fin 13 // i ∈ A} → ℕ) (xT : {j : Fin 13 // j ∈ Aᶜ} → ℕ)
    (yA yA' : {i : Fin 13 // i ∈ A} → ℕ) (yT : {j : Fin 13 // j ∈ Aᶜ} → ℕ) :
    ((∑ i : Fin 13, ∑ j : Fin 13, B13 i.val j.val * mergeCfg A xA xT i * mergeCfg A yA yT j : ℕ) : ℤ) -
    ((∑ i : Fin 13, ∑ j : Fin 13, B13 i.val j.val * mergeCfg A xA' xT i * mergeCfg A yA' yT j : ℕ) : ℤ) =
    (∑ a ∈ A, ∑ a' ∈ A, (B13 a.val a'.val : ℤ) *
      (((mergeCfg A xA xT a : ℕ) : ℤ) * ((mergeCfg A yA yT a' : ℕ) : ℤ) -
       ((mergeCfg A xA' xT a : ℕ) : ℤ) * ((mergeCfg A yA' yT a' : ℕ) : ℤ))) +
    (∑ j : {j : Fin 13 // j ∈ Aᶜ},
      (∑ a : {a : Fin 13 // a ∈ A}, (B13 a.val j.val : ℤ) * ((xA a : ℤ) - (xA' a : ℤ))) * (yT j : ℤ)) +
    (∑ j : {j : Fin 13 // j ∈ Aᶜ},
      (∑ a : {a : Fin 13 // a ∈ A}, (B13 j.val a.val : ℤ) * ((yA a : ℤ) - (yA' a : ℤ))) * (xT j : ℤ)) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i : Fin 13,
      (∑ j : Fin 13, (B13 i.val j.val : ℤ) * ((mergeCfg A xA xT i : ℕ) : ℤ) * ((mergeCfg A yA yT j : ℕ) : ℤ)) -
      (∑ j : Fin 13, (B13 i.val j.val : ℤ) * ((mergeCfg A xA' xT i : ℕ) : ℤ) * ((mergeCfg A yA' yT j : ℕ) : ℤ)) =
      ∑ j : Fin 13, (B13 i.val j.val : ℤ) *
        (((mergeCfg A xA xT i : ℕ) : ℤ) * ((mergeCfg A yA yT j : ℕ) : ℤ) -
         ((mergeCfg A xA' xT i : ℕ) : ℤ) * ((mergeCfg A yA' yT j : ℕ) : ℤ)) := by
    intro i; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hinner]
  have hsplit_i : ∀ F : Fin 13 → ℤ, (∑ i : Fin 13, F i) = (∑ i ∈ A, F i) + (∑ i ∈ Aᶜ, F i) := by
    intro F; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit_i]
  simp_rw [hsplit_i (fun j => _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hTT : (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, (B13 i.val j.val : ℤ) *
      (((mergeCfg A xA xT i : ℕ) : ℤ) * ((mergeCfg A yA yT j : ℕ) : ℤ) -
       ((mergeCfg A xA' xT i : ℕ) : ℤ) * ((mergeCfg A yA' yT j : ℕ) : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    simp [mergeCfg, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj]
  rw [hTT, add_zero]
  have hAT : (∑ a ∈ A, ∑ j ∈ Aᶜ, (B13 a.val j.val : ℤ) *
      (((mergeCfg A xA xT a : ℕ) : ℤ) * ((mergeCfg A yA yT j : ℕ) : ℤ) -
       ((mergeCfg A xA' xT a : ℕ) : ℤ) * ((mergeCfg A yA' yT j : ℕ) : ℤ))) =
      ∑ j : {j : Fin 13 // j ∈ Aᶜ},
        (∑ a : {a : Fin 13 // a ∈ A}, (B13 a.val j.val : ℤ) * ((xA a : ℤ) - (xA' a : ℤ))) * (yT j : ℤ) := by
    rw [Finset.sum_comm (s := A) (t := Aᶜ), ← Finset.sum_coe_sort Aᶜ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mergeCfg, a.property, Finset.mem_compl.mp j.property, ↓reduceDIte]
    ring
  have hTA : (∑ j ∈ Aᶜ, ∑ a ∈ A, (B13 j.val a.val : ℤ) *
      (((mergeCfg A xA xT j : ℕ) : ℤ) * ((mergeCfg A yA yT a : ℕ) : ℤ) -
       ((mergeCfg A xA' xT j : ℕ) : ℤ) * ((mergeCfg A yA' yT a : ℕ) : ℤ))) =
      ∑ j : {j : Fin 13 // j ∈ Aᶜ},
        (∑ a : {a : Fin 13 // a ∈ A}, (B13 j.val a.val : ℤ) * ((yA a : ℤ) - (yA' a : ℤ))) * (xT j : ℤ) := by
    rw [← Finset.sum_coe_sort Aᶜ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mergeCfg, a.property, Finset.mem_compl.mp j.property, ↓reduceDIte]
    ring
  rw [hAT, hTA]

/-- Abstract algebraic rearrangement for `pandyaState * conj pandyaState` (fast, zero unfolding). -/
private lemma amp_mul_conj_rearr (g1 g2 b1 b2 c1 c2 : ℕ) :
    (normScale13 * ((-1 : ℂ) ^ g1 * omega13 ^ (b1 + c1))) *
    starRingEnd ℂ (normScale13 * ((-1 : ℂ) ^ g2 * omega13 ^ (b2 + c2))) =
    (((26 : ℝ) ^ 13)⁻¹ : ℂ) *
    ((-1 : ℂ) ^ ((g1 : ℤ) - (g2 : ℤ)) *
     omega13 ^ (((b1 : ℤ) - (b2 : ℤ)) + ((c1 : ℤ) - (c2 : ℤ)))) := by
  have hstar_neg1 : starRingEnd ℂ ((-1 : ℂ) ^ g2) = (-1 : ℂ) ^ (-(g2 : ℤ)) := by
    rw [map_pow, map_neg, map_one, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [map_mul, map_mul, hstar_neg1, star_omega13_pow]
  have h1 : (-1 : ℂ) ^ g1 * (-1 : ℂ) ^ (-(g2 : ℤ)) = (-1 : ℂ) ^ ((g1 : ℤ) - (g2 : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
  have h2 : omega13 ^ (b1 + c1) * omega13 ^ (-((b2 + c2 : ℕ) : ℤ)) =
      omega13 ^ (((b1 : ℤ) - (b2 : ℤ)) + ((c1 : ℤ) - (c2 : ℤ))) := by
    rw [← zpow_natCast, ← zpow_add₀ omega13_ne_zero]
    congr 1; push_cast; ring
  calc _ = (normScale13 * starRingEnd ℂ normScale13) *
        ((-1 : ℂ) ^ g1 * (-1 : ℂ) ^ (-(g2 : ℤ))) *
        (omega13 ^ (b1 + c1) * omega13 ^ (-((b2 + c2 : ℕ) : ℤ))) := by ring
    _ = _ := by rw [normScale13_mul_conj, h1, h2]; ring

/-- Algebraic AME condition on a cut `A : Finset (Fin 13)`. -/
def CutSatisfiesAme (A : Finset (Fin 13)) : Prop :=
  ∀ (β δ : {a : Fin 13 // a ∈ A} → ℤ),
    (∀ a, β a = -1 ∨ β a = 0 ∨ β a = 1) →
    (∃ a, β a ≠ 0 ∨ (δ a : ZMod 13) ≠ 0) →
    (∀ j : {j : Fin 13 // j ∈ Aᶜ},
      ((∑ a : {a : Fin 13 // a ∈ A}, ((C13 j.val.val a.val.val : ℤ) * δ a +
        (B13 a.val.val j.val.val : ℤ) * β a) : ℤ) : ZMod 13) = 0) →
    ∃ j : {j : Fin 13 // j ∈ Aᶜ},
      ((∑ a : {a : Fin 13 // a ∈ A}, (G13 j.val.val a.val.val : ℤ) * β a : ℤ) : ZMod 2) = 1 ∧
      ((∑ a : {a : Fin 13 // a ∈ A}, (B13 j.val.val a.val.val : ℤ) * δ a : ℤ) : ZMod 13) = 0

private lemma zpow_sum_finset {ι : Type*} {s : Finset ι} {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

set_option maxHeartbeats 800000 in
/-- Hilbert-space reduction theorem: if `A.card = 6` and `CutSatisfiesAme A`, then
`ρ_A((xA, yA), (xA', yA')) = (26^6)⁻¹` on the diagonal and `0` off-diagonal! -/
theorem rhoA_eq_maximally_mixed (A : Finset (Fin 13)) (hcard : A.card = 6)
    (hame : CutSatisfiesAme A)
    (xA xA' : {i : Fin 13 // i ∈ A} → Fin 2)
    (yA yA' : {i : Fin 13 // i ∈ A} → Fin 13) :
    rhoA A xA xA' yA yA' = if xA = xA' ∧ yA = yA' then ((26 : ℂ) ^ 6)⁻¹ else 0 := by
  by_cases hdiag : xA = xA' ∧ yA = yA'
  · rcases hdiag with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, rhoA]
    have hnorm : ∀ xT yT,
        pandyaState (mergeCfg A xA xT) (mergeCfg A yA yT) *
        starRingEnd ℂ (pandyaState (mergeCfg A xA xT) (mergeCfg A yA yT)) =
        (((26 : ℝ) ^ 13)⁻¹ : ℂ) := by
      intro xT yT
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      unfold pandyaState
      rw [norm_mul, norm_pandyaAmp, mul_one, norm_normScale13_sq]
      push_cast; rfl
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hTcard : Aᶜ.card = 7 := by
      have := Finset.card_compl A
      simp [Fintype.card_fin, hcard] at this ⊢
      omega
    rw [hTcard]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · simp only [hdiag, ↓reduceIte, rhoA]
    let β : {a : Fin 13 // a ∈ A} → ℤ := fun a => ((xA a).val : ℤ) - ((xA' a).val : ℤ)
    let δ : {a : Fin 13 // a ∈ A} → ℤ := fun a => ((yA a).val : ℤ) - ((yA' a).val : ℤ)
    let r : {j : Fin 13 // j ∈ Aᶜ} → ℤ := fun j =>
      ∑ a : {a : Fin 13 // a ∈ A}, ((C13 j.val.val a.val.val : ℤ) * δ a +
        (B13 a.val.val j.val.val : ℤ) * β a)
    let σ : {j : Fin 13 // j ∈ Aᶜ} → ℤ := fun j =>
      ∑ a : {a : Fin 13 // a ∈ A}, (G13 j.val.val a.val.val : ℤ) * β a
    let c : {j : Fin 13 // j ∈ Aᶜ} → ℤ := fun j =>
      ∑ a : {a : Fin 13 // a ∈ A}, (B13 j.val.val a.val.val : ℤ) * δ a
    let phaseG : ℤ := ∑ a ∈ A, ∑ a' ∈ A, if a < a' then (G13 a.val a'.val : ℤ) *
      (((if ha : a ∈ A then (xA ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (xA ⟨a', ha'⟩).val else 0 : ℕ) : ℤ) -
       ((if ha : a ∈ A then (xA' ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (xA' ⟨a', ha'⟩).val else 0 : ℕ) : ℤ)) else 0
    let phaseC : ℤ := ∑ a ∈ A, ∑ a' ∈ A, if a < a' then (C13 a.val a'.val : ℤ) *
      (((if ha : a ∈ A then (yA ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (yA ⟨a', ha'⟩).val else 0 : ℕ) : ℤ) -
       ((if ha : a ∈ A then (yA' ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (yA' ⟨a', ha'⟩).val else 0 : ℕ) : ℤ)) else 0
    let phaseB : ℤ := ∑ a ∈ A, ∑ a' ∈ A, (B13 a.val a'.val : ℤ) *
      (((if ha : a ∈ A then (xA ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (yA ⟨a', ha'⟩).val else 0 : ℕ) : ℤ) -
       ((if ha : a ∈ A then (xA' ⟨a, ha⟩).val else 0 : ℕ) : ℤ) *
       ((if ha' : a' ∈ A then (yA' ⟨a', ha'⟩).val else 0 : ℕ) : ℤ))
    let K_const : ℂ :=
      (((26 : ℝ) ^ 13)⁻¹ : ℂ) * ((-1 : ℂ) ^ phaseG * omega13 ^ (phaseB + phaseC))
    have hfac : ∀ xT yT,
        pandyaState (mergeCfg A xA xT) (mergeCfg A yA yT) *
        starRingEnd ℂ (pandyaState (mergeCfg A xA' xT) (mergeCfg A yA' yT)) =
        K_const *
        (∏ j : {j : Fin 13 // j ∈ Aᶜ}, (-1 : ℂ) ^ (σ j * ((xT j).val : ℤ)) *
          omega13 ^ (c j * ((xT j).val : ℤ))) *
        (∏ j : {j : Fin 13 // j ∈ Aᶜ}, omega13 ^ (r j * ((yT j).val : ℤ))) := by
      intro xT yT
      unfold pandyaState pandyaAmp
      rw [amp_mul_conj_rearr]
      have hG := quad_symm_diff_factor (M := fun i j => G13 i.val j.val)
        (fun i j => G13_symm i j) A (fun a => (xA a).val) (fun a => (xA' a).val) (fun j => (xT j).val)
      have hC := quad_symm_diff_factor (M := fun i j => C13 i.val j.val)
        (fun i j => C13_symm i j) A (fun a => (yA a).val) (fun a => (yA' a).val) (fun j => (yT j).val)
      have hB := bilinear_diff_factor A (fun a => (xA a).val) (fun a => (xA' a).val) (fun j => (xT j).val)
        (fun a => (yA a).val) (fun a => (yA' a).val) (fun j => (yT j).val)
      have hmerge_x : ∀ a ∈ A, mergeCfg A (fun a => (xA a).val) (fun j => (xT j).val) a =
          (if ha : a ∈ A then (xA ⟨a, ha⟩).val else 0) := fun a ha => by simp [mergeCfg, ha]
      have hmerge_x' : ∀ a ∈ A, mergeCfg A (fun a => (xA' a).val) (fun j => (xT j).val) a =
          (if ha : a ∈ A then (xA' ⟨a, ha⟩).val else 0) := fun a ha => by simp [mergeCfg, ha]
      have hmerge_y : ∀ a ∈ A, mergeCfg A (fun a => (yA a).val) (fun j => (yT j).val) a =
          (if ha : a ∈ A then (yA ⟨a, ha⟩).val else 0) := fun a ha => by simp [mergeCfg, ha]
      have hmerge_y' : ∀ a ∈ A, mergeCfg A (fun a => (yA' a).val) (fun j => (yT j).val) a =
          (if ha : a ∈ A then (yA' ⟨a, ha⟩).val else 0) := fun a ha => by simp [mergeCfg, ha]
      have hG' : (fG (mergeCfg A xA xT) : ℤ) - (fG (mergeCfg A xA' xT) : ℤ) =
          phaseG + ∑ j : {j : Fin 13 // j ∈ Aᶜ}, σ j * ((xT j).val : ℤ) := by
        have hm1 : ∀ i, (mergeCfg A xA xT i).val = mergeCfg A (fun a => (xA a).val) (fun j => (xT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        have hm2 : ∀ i, (mergeCfg A xA' xT i).val = mergeCfg A (fun a => (xA' a).val) (fun j => (xT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        unfold fG; simp_rw [hm1, hm2]; rw [hG]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_) rfl
        simp only [hmerge_x a ha, hmerge_x a' ha', hmerge_x' a ha, hmerge_x' a' ha']
      have hC' : (fC (mergeCfg A yA yT) : ℤ) - (fC (mergeCfg A yA' yT) : ℤ) =
          phaseC + ∑ j : {j : Fin 13 // j ∈ Aᶜ},
            (∑ a : {a : Fin 13 // a ∈ A}, (C13 j.val.val a.val.val : ℤ) * δ a) * ((yT j).val : ℤ) := by
        have hm1 : ∀ i, (mergeCfg A yA yT i).val = mergeCfg A (fun a => (yA a).val) (fun j => (yT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        have hm2 : ∀ i, (mergeCfg A yA' yT i).val = mergeCfg A (fun a => (yA' a).val) (fun j => (yT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        unfold fC; simp_rw [hm1, hm2]; rw [hC]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_) rfl
        simp only [hmerge_y a ha, hmerge_y a' ha', hmerge_y' a ha, hmerge_y' a' ha']
      have hB' : (fB (mergeCfg A xA xT) (mergeCfg A yA yT) : ℤ) -
          (fB (mergeCfg A xA' xT) (mergeCfg A yA' yT) : ℤ) =
          phaseB +
          (∑ j : {j : Fin 13 // j ∈ Aᶜ},
            (∑ a : {a : Fin 13 // a ∈ A}, (B13 a.val.val j.val.val : ℤ) * β a) * ((yT j).val : ℤ)) +
          ∑ j : {j : Fin 13 // j ∈ Aᶜ}, c j * ((xT j).val : ℤ) := by
        have hm1 : ∀ i, (mergeCfg A xA xT i).val = mergeCfg A (fun a => (xA a).val) (fun j => (xT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        have hm2 : ∀ i, (mergeCfg A xA' xT i).val = mergeCfg A (fun a => (xA' a).val) (fun j => (xT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        have hm3 : ∀ i, (mergeCfg A yA yT i).val = mergeCfg A (fun a => (yA a).val) (fun j => (yT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        have hm4 : ∀ i, (mergeCfg A yA' yT i).val = mergeCfg A (fun a => (yA' a).val) (fun j => (yT j).val) i :=
          fun i => by unfold mergeCfg; split_ifs <;> rfl
        unfold fB; simp_rw [hm1, hm2, hm3, hm4]; rw [hB]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_) rfl) rfl
        simp only [hmerge_x a ha, hmerge_x' a ha, hmerge_y a' ha', hmerge_y' a' ha']
      have hBC : ((fB (mergeCfg A xA xT) (mergeCfg A yA yT) : ℤ) -
            (fB (mergeCfg A xA' xT) (mergeCfg A yA' yT) : ℤ)) +
            ((fC (mergeCfg A yA yT) : ℤ) - (fC (mergeCfg A yA' yT) : ℤ)) =
          (phaseB + phaseC) +
          (∑ j : {j : Fin 13 // j ∈ Aᶜ}, c j * ((xT j).val : ℤ)) +
          (∑ j : {j : Fin 13 // j ∈ Aᶜ}, r j * ((yT j).val : ℤ)) := by
        rw [hB', hC']
        have hsum_r :
            (∑ j : {j : Fin 13 // j ∈ Aᶜ},
              (∑ a : {a : Fin 13 // a ∈ A}, (C13 j.val.val a.val.val : ℤ) * δ a) * ((yT j).val : ℤ)) +
            (∑ j : {j : Fin 13 // j ∈ Aᶜ},
              (∑ a : {a : Fin 13 // a ∈ A}, (B13 a.val.val j.val.val : ℤ) * β a) * ((yT j).val : ℤ)) =
            ∑ j : {j : Fin 13 // j ∈ Aᶜ}, r j * ((yT j).val : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [r]; rw [Finset.sum_add_distrib, add_mul]
        linarith
      rw [hG', hBC]
      rw [zpow_add₀ (by norm_num), zpow_add₀ omega13_ne_zero, zpow_add₀ omega13_ne_zero]
      rw [zpow_sum_finset (by norm_num) (fun j => σ j * ((xT j).val : ℤ)),
          zpow_sum_finset omega13_ne_zero (fun j => c j * ((xT j).val : ℤ)),
          zpow_sum_finset omega13_ne_zero (fun j => r j * ((yT j).val : ℤ))]
      rw [Finset.prod_mul_distrib]
      change (((26 : ℝ) ^ 13)⁻¹ : ℂ) * _ = K_const * _ * _
      dsimp only [K_const]
      ring
    simp_rw [hfac]
    have hsum_sep :
        (∑ xT : {j : Fin 13 // j ∈ Aᶜ} → Fin 2,
          ∑ yT : {j : Fin 13 // j ∈ Aᶜ} → Fin 13,
            K_const *
            (∏ j : {j : Fin 13 // j ∈ Aᶜ}, (-1 : ℂ) ^ (σ j * ((xT j).val : ℤ)) *
              omega13 ^ (c j * ((xT j).val : ℤ))) *
            (∏ j : {j : Fin 13 // j ∈ Aᶜ}, omega13 ^ (r j * ((yT j).val : ℤ)))) =
        K_const *
        (∏ j : {j : Fin 13 // j ∈ Aᶜ},
          ∑ x : Fin 2, (-1 : ℂ) ^ (σ j * (x.val : ℤ)) * omega13 ^ (c j * (x.val : ℤ))) *
        (∏ j : {j : Fin 13 // j ∈ Aᶜ},
          ∑ y : Fin 13, omega13 ^ (r j * (y.val : ℤ))) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [Fintype.prod_sum, Fintype.prod_sum]
    rw [hsum_sep]
    by_cases hr : ∃ j : {j : Fin 13 // j ∈ Aᶜ}, (r j : ZMod 13) ≠ 0
    · rcases hr with ⟨j0, hj0⟩
      have hprod_y : (∏ j : {j : Fin 13 // j ∈ Aᶜ}, ∑ y : Fin 13, omega13 ^ (r j * (y.val : ℤ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j0) (sum_omega13_eq_zero (r j0) hj0)
      rw [hprod_y, mul_zero]
    · push Not at hr
      have hβ_trit : ∀ a, β a = -1 ∨ β a = 0 ∨ β a = 1 := by
        intro a; dsimp [β]
        have h1 := (xA a).isLt; have h2 := (xA' a).isLt
        omega
      have hne_pair : ∃ a, β a ≠ 0 ∨ (δ a : ZMod 13) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hdiag
        constructor
        · funext a
          have hb := (hall a).1
          dsimp [β] at hb
          exact Fin.ext (by omega)
        · funext a
          have hd := (hall a).2
          dsimp [δ] at hd
          have hdvd : ((13 : ℕ) : ℤ) ∣ ((yA a).val : ℤ) - ((yA' a).val : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hd
          have h1 := (yA a).isLt; have h2 := (yA' a).isLt
          rcases hdvd with ⟨k, hk⟩
          have hk0 : k = 0 := by omega
          exact Fin.ext (by omega)
      rcases hame β δ hβ_trit hne_pair hr with ⟨j0, hσ0, hc0⟩
      have hprod_x : (∏ j : {j : Fin 13 // j ∈ Aᶜ},
          ∑ x : Fin 2, (-1 : ℂ) ^ (σ j * (x.val : ℤ)) * omega13 ^ (c j * (x.val : ℤ))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
        rw [sum_fin2_phase]
        exact binary_phase_zpow_vanish (σ j0) (c j0) hσ0 hc0
      rw [hprod_x, mul_zero, zero_mul]

-- ---------------------------------------------------------------------------
-- 4. Q-Equivariance Transfer & Soundness of `checkOrbitCert`
-- ---------------------------------------------------------------------------

private lemma mod13_mul_cancel (u v a : ℕ) (huv : (u * v) % 13 = 1) (ha : a < 13) :
    (u * (v * a % 13)) % 13 = a := by
  calc (u * (v * a % 13)) % 13 = (u * (v * a)) % 13 := Nat.mul_mod_mod u (v * a) 13
    _ = ((u * v) * a) % 13 := by rw [Nat.mul_assoc]
    _ = ((u * v % 13) * a) % 13 := (Nat.mod_mul_mod (u * v) a 13).symm
    _ = (1 * a) % 13 := by rw [huv]
    _ = a := by rw [one_mul, Nat.mod_eq_of_lt ha]

/-- `Q`-equivariance transfer: if `A` satisfies `CutSatisfiesAme`, then so does `q · A`
for every quadratic residue `q ∈ Q13`. -/
theorem cutSatisfiesAme_q_mul {A : Finset (Fin 13)} {q : Fin 13}
    (hq : isQR13 q.val = true) (hame : CutSatisfiesAme A) :
    CutSatisfiesAme (A.image (fun a : Fin 13 => ⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩)) := by
  have hq_ne : q.val ≠ 0 := by revert q hq; decide
  have hq_inv : (inv13 q.val * q.val) % 13 = 1 := inv13_mul q hq_ne
  let mulFn : Fin 13 → Fin 13 := fun a => ⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩
  let mulQ : Fin 13 ≃ Fin 13 :=
    { toFun := mulFn
      invFun := fun a => ⟨(inv13 q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩
      left_inv := fun a => Fin.ext (mod13_mul_cancel (inv13 q.val) q.val a.val hq_inv a.isLt)
      right_inv := fun a => Fin.ext (mod13_mul_cancel q.val (inv13 q.val) a.val
        (by rw [Nat.mul_comm]; exact hq_inv) a.isLt) }
  have hinv_zmod_ne : ((inv13 q.val : ℕ) : ZMod 13) ≠ 0 := by
    intro h0
    have h1 : (((inv13 q.val * q.val) % 13 : ℕ) : ZMod 13) = 1 := by rw [hq_inv]; simp
    rw [ZMod.natCast_mod, Nat.cast_mul, h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 13) ≠ 1) h1
  intro β δ hβ hne hr
  let β0 : {a : Fin 13 // a ∈ A} → ℤ := fun a => β ⟨mulFn a.val, Finset.mem_image_of_mem mulFn a.property⟩
  let δ0 : {a : Fin 13 // a ∈ A} → ℤ := fun a => δ ⟨mulFn a.val, Finset.mem_image_of_mem mulFn a.property⟩
  have hmem_compl : ∀ j : {j : Fin 13 // j ∈ Aᶜ}, mulFn j.val ∈ (A.image mulFn)ᶜ := by
    intro j
    rw [Finset.mem_compl]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, haA, hja⟩
    have heq : a = j.val := mulQ.injective hja
    exact Finset.mem_compl.mp j.property (heq ▸ haA)
  have hβ0 : ∀ a, β0 a = -1 ∨ β0 a = 0 ∨ β0 a = 1 := fun a => hβ _
  have hne0 : ∃ a, β0 a ≠ 0 ∨ (δ0 a : ZMod 13) ≠ 0 := by
    rcases hne with ⟨a', ha'⟩
    rcases Finset.mem_image.mp a'.property with ⟨a, haA, haeq⟩
    refine ⟨⟨a, haA⟩, ?_⟩
    have hsub : (⟨mulFn a, Finset.mem_image_of_mem mulFn haA⟩ : {x // x ∈ A.image mulFn}) = a' :=
      Subtype.ext haeq
    simpa [β0, δ0, hsub] using ha'
  have hr0 : ∀ j : {j : Fin 13 // j ∈ Aᶜ},
      ((∑ a : {a : Fin 13 // a ∈ A}, ((C13 j.val.val a.val.val : ℤ) * δ0 a +
        (B13 a.val.val j.val.val : ℤ) * β0 a) : ℤ) : ZMod 13) = 0 := by
    intro j
    have hj' := hr ⟨mulFn j.val, hmem_compl j⟩
    have hsum_eq :
        ((∑ a' : {a' : Fin 13 // a' ∈ A.image mulFn}, ((C13 (mulFn j.val).val a'.val.val : ℤ) * δ a' +
          (B13 a'.val.val (mulFn j.val).val : ℤ) * β a') : ℤ) : ZMod 13) =
        ((inv13 q.val : ℕ) : ZMod 13) *
        ((∑ a : {a : Fin 13 // a ∈ A}, ((C13 j.val.val a.val.val : ℤ) * δ0 a +
          (B13 a.val.val j.val.val : ℤ) * β0 a) : ℤ) : ZMod 13) := by
      push_cast
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a _ => ⟨mulFn a.val, Finset.mem_image_of_mem mulFn a.property⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a1 _ a2 _ h => Subtype.ext (mulQ.injective (congrArg Subtype.val h)))
        (fun a' _ => by
          rcases Finset.mem_image.mp a'.property with ⟨a, haA, haeq⟩
          exact ⟨⟨a, haA⟩, Finset.mem_univ _, Subtype.ext haeq⟩)
        (fun a _ => ?_)
      dsimp [mulFn, β0, δ0]
      have hCeq := C13_q_equiv q j.val a.val hq
      have hBeq := B13_q_equiv q a.val j.val hq
      have hCz : ((C13 ((q.val * j.val.val) % 13) ((q.val * a.val.val) % 13) : ℕ) : ZMod 13) =
          ((inv13 q.val : ℕ) : ZMod 13) * ((C13 j.val.val a.val.val : ℕ) : ZMod 13) := by
        rw [hCeq, ZMod.natCast_mod, Nat.cast_mul]
      have hBz : ((B13 ((q.val * a.val.val) % 13) ((q.val * j.val.val) % 13) : ℕ) : ZMod 13) =
          ((inv13 q.val : ℕ) : ZMod 13) * ((B13 a.val.val j.val.val : ℕ) : ZMod 13) := by
        rw [hBeq, ZMod.natCast_mod, Nat.cast_mul]
      rw [hCz, hBz]; ring
    dsimp only at hj'
    rw [hsum_eq] at hj'
    have hq_mul_inv : ((q.val : ℕ) : ZMod 13) * ((inv13 q.val : ℕ) : ZMod 13) = 1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, Nat.mul_comm, hq_inv]; simp
    have h0 := congrArg (fun z : ZMod 13 => ((q.val : ℕ) : ZMod 13) * z) hj'
    rw [mul_zero, ← mul_assoc, hq_mul_inv, one_mul] at h0
    exact h0
  rcases hame β0 δ0 hβ0 hne0 hr0 with ⟨j0, hσ0, hc0⟩
  refine ⟨⟨mulFn j0.val, hmem_compl j0⟩, ?_, ?_⟩
  · have hσeq :
        ((∑ a' : {a' : Fin 13 // a' ∈ A.image mulFn}, (G13 (mulFn j0.val).val a'.val.val : ℤ) * β a' : ℤ) : ZMod 2) =
        ((∑ a : {a : Fin 13 // a ∈ A}, (G13 j0.val.val a.val.val : ℤ) * β0 a : ℤ) : ZMod 2) := by
      push_cast
      symm
      refine Finset.sum_bij (fun a _ => ⟨mulFn a.val, Finset.mem_image_of_mem mulFn a.property⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a1 _ a2 _ h => Subtype.ext (mulQ.injective (congrArg Subtype.val h)))
        (fun a' _ => by
          rcases Finset.mem_image.mp a'.property with ⟨a, haA, haeq⟩
          exact ⟨⟨a, haA⟩, Finset.mem_univ _, Subtype.ext haeq⟩)
        (fun a _ => ?_)
      dsimp [mulFn, β0]
      rw [G13_q_equiv q j0.val a.val hq]
    dsimp only; rw [hσeq]; exact hσ0
  · have hceq :
        ((∑ a' : {a' : Fin 13 // a' ∈ A.image mulFn}, (B13 (mulFn j0.val).val a'.val.val : ℤ) * δ a' : ℤ) : ZMod 13) =
        ((inv13 q.val : ℕ) : ZMod 13) *
        ((∑ a : {a : Fin 13 // a ∈ A}, (B13 j0.val.val a.val.val : ℤ) * δ0 a : ℤ) : ZMod 13) := by
      push_cast
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a _ => ⟨mulFn a.val, Finset.mem_image_of_mem mulFn a.property⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a1 _ a2 _ h => Subtype.ext (mulQ.injective (congrArg Subtype.val h)))
        (fun a' _ => by
          rcases Finset.mem_image.mp a'.property with ⟨a, haA, haeq⟩
          exact ⟨⟨a, haA⟩, Finset.mem_univ _, Subtype.ext haeq⟩)
        (fun a _ => ?_)
      dsimp [mulFn, δ0]
      have hBeq := B13_q_equiv q j0.val a.val hq
      have hBz : ((B13 ((q.val * j0.val.val) % 13) ((q.val * a.val.val) % 13) : ℕ) : ZMod 13) =
          ((inv13 q.val : ℕ) : ZMod 13) * ((B13 j0.val.val a.val.val : ℕ) : ZMod 13) := by
        rw [hBeq, ZMod.natCast_mod, Nat.cast_mul]
      rw [hBz]; ring
    dsimp only; rw [hceq, hc0, mul_zero]

-- ---------------------------------------------------------------------------
-- 5. Soundness of `checkOrbitCert` over `ZMod 13` and `ZMod 2`
-- ---------------------------------------------------------------------------

/-- Convert a list of `Nat` `< 13` into a `Finset (Fin 13)`. -/
def listToFinset13 (L : List Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun i : Fin 13 => L.contains i.val

private lemma getD_eq_getElem' {α : Type*} (L : List α) (i : ℕ) (d : α) (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma foldl_add_mod13 (k : ℕ) (f : ℕ → ℕ) :
    (((List.range k).foldl (fun acc idx => (acc + f idx) % 13) 0 : ℕ) : ZMod 13) =
      ∑ idx : Fin k, (f idx.val : ZMod 13) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ZMod.natCast_mod, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

private lemma list_getD_mem_of_range {L : List Nat} {m : ℕ} (hlen : L.length = m)
    (i : Fin m) : L.getD i.val 0 ∈ L := by
  have hi : i.val < L.length := by omega
  rw [getD_eq_getElem' L i.val 0 hi]
  exact List.getElem_mem hi

/-- Fast 6-branch helper proving `isHalfBeta6` when scaled by the first nonzero sign. -/
private lemma isHalfBeta6_scaled (v0 v1 v2 v3 v4 v5 : ℤ)
    (h0 : v0 = -1 ∨ v0 = 0 ∨ v0 = 1) (h1 : v1 = -1 ∨ v1 = 0 ∨ v1 = 1)
    (h2 : v2 = -1 ∨ v2 = 0 ∨ v2 = 1) (h3 : v3 = -1 ∨ v3 = 0 ∨ v3 = 1)
    (h4 : v4 = -1 ∨ v4 = 0 ∨ v4 = 1) (h5 : v5 = -1 ∨ v5 = 0 ∨ v5 = 1)
    (hne : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 ∨ v4 ≠ 0 ∨ v5 ≠ 0) :
    let s : ℤ :=
      if v0 ≠ 0 then v0 else if v1 ≠ 0 then v1 else if v2 ≠ 0 then v2
      else if v3 ≠ 0 then v3 else if v4 ≠ 0 then v4 else v5
    let enc : ℤ → Nat := fun z => if z = 1 then 1 else if z = -1 then 2 else 0
    isHalfBeta6 (enc (s * v0)) (enc (s * v1)) (enc (s * v2)) (enc (s * v3)) (enc (s * v4)) (enc (s * v5)) = true := by
  intro s enc
  have hsq : ∀ v : ℤ, (v = -1 ∨ v = 0 ∨ v = 1) → v ≠ 0 → v * v = 1 := by
    intro v hv hvn; rcases hv with rfl | rfl | rfl <;> simp_all
  by_cases c0 : v0 ≠ 0
  · have hs : s = v0 := by simp [s, c0]
    have h1' : s * v0 = 1 := by rw [hs]; exact hsq v0 h0 c0
    simp [isHalfBeta6, enc, h1']
  · push Not at c0
    by_cases c1 : v1 ≠ 0
    · have hs : s = v1 := by simp [s, c0, c1]
      have h1' : s * v1 = 1 := by rw [hs]; exact hsq v1 h1 c1
      simp [isHalfBeta6, enc, c0, h1']
    · push Not at c1
      by_cases c2 : v2 ≠ 0
      · have hs : s = v2 := by simp [s, c0, c1, c2]
        have h1' : s * v2 = 1 := by rw [hs]; exact hsq v2 h2 c2
        simp [isHalfBeta6, enc, c0, c1, h1']
      · push Not at c2
        by_cases c3 : v3 ≠ 0
        · have hs : s = v3 := by simp [s, c0, c1, c2, c3]
          have h1' : s * v3 = 1 := by rw [hs]; exact hsq v3 h3 c3
          simp [isHalfBeta6, enc, c0, c1, c2, h1']
        · push Not at c3
          by_cases c4 : v4 ≠ 0
          · have hs : s = v4 := by simp [s, c0, c1, c2, c3, c4]
            have h1' : s * v4 = 1 := by rw [hs]; exact hsq v4 h4 c4
            simp [isHalfBeta6, enc, c0, c1, c2, c3, h1']
          · push Not at c4
            have c5 : v5 ≠ 0 := by simp [c0, c1, c2, c3, c4] at hne; exact hne
            have hs : s = v5 := by simp [s, c0, c1, c2, c3, c4]
            have h1' : s * v5 = 1 := by rw [hs]; exact hsq v5 h5 c5
            simp [isHalfBeta6, enc, c0, c1, c2, c3, c4, h1']

set_option maxHeartbeats 800000 in
/-- Soundness of one verified `OrbitCert`: if `checkOrbitCert A T L h = true`,
then `listToFinset13 A` satisfies `CutSatisfiesAme`! -/
theorem orbitCert_sound (c : OrbitCert)
    (hok : checkOrbitCert c.A c.T c.L c.h = true)
    (hA_lt : c.A.all (· < 13) = true) (hT_lt : c.T.all (· < 13) = true)
    (hA_nodup : c.A.Nodup) (hT_nodup : c.T.Nodup) :
    CutSatisfiesAme (listToFinset13 c.A) := by
  unfold checkOrbitCert at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hAlen, hTlen⟩, hpart⟩, hLinv⟩, hNull⟩, hBetas⟩
  let Af := listToFinset13 c.A
  have hA_mem : ∀ r : Fin 6, c.A.getD r.val 0 < 13 := fun r => by
    have hm := list_getD_mem_of_range hAlen r
    exact of_decide_eq_true (List.all_eq_true.mp hA_lt _ hm)
  have hT_mem : ∀ idx : Fin 7, c.T.getD idx.val 0 < 13 := fun idx => by
    have hm := list_getD_mem_of_range hTlen idx
    exact of_decide_eq_true (List.all_eq_true.mp hT_lt _ hm)
  let eA : Fin 6 → {a : Fin 13 // a ∈ Af} := fun r =>
    ⟨⟨c.A.getD r.val 0, hA_mem r⟩, by
      simp only [Af, listToFinset13, Finset.mem_filter, Finset.mem_univ, true_and]
      exact List.contains_iff_mem.mpr (list_getD_mem_of_range hAlen r)⟩
  let eT : Fin 7 → {j : Fin 13 // j ∈ Afᶜ} := fun idx =>
    ⟨⟨c.T.getD idx.val 0, hT_mem idx⟩, by
      simp only [Af, listToFinset13, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx := List.all_eq_true.mp hpart (c.T.getD idx.val 0) (List.mem_range.mpr (hT_mem idx))
      have hTin : c.T.contains (c.T.getD idx.val 0) = true :=
        List.contains_iff_mem.mpr (list_getD_mem_of_range hTlen idx)
      rw [hTin] at hx
      cases hAc : c.A.contains (c.T.getD idx.val 0) <;> simp_all⟩
  have heA_inj : Function.Injective eA := by
    intro r1 r2 h
    have hv : c.A.getD r1.val 0 = c.A.getD r2.val 0 := congrArg (fun x => x.val.val) h
    have hr1 : r1.val < c.A.length := by omega
    have hr2 : r2.val < c.A.length := by omega
    rw [getD_eq_getElem' c.A r1.val 0 hr1, getD_eq_getElem' c.A r2.val 0 hr2] at hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hA_nodup).mp hv)
  have heT_inj : Function.Injective eT := by
    intro j1 j2 h
    have hv : c.T.getD j1.val 0 = c.T.getD j2.val 0 := congrArg (fun x => x.val.val) h
    have hj1 : j1.val < c.T.length := by omega
    have hj2 : j2.val < c.T.length := by omega
    rw [getD_eq_getElem' c.T j1.val 0 hj1, getD_eq_getElem' c.T j2.val 0 hj2] at hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hT_nodup).mp hv)
  have heA_surj : Function.Surjective eA := by
    intro ⟨a, ha⟩
    simp only [Af, listToFinset13, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases List.getElem_of_mem (List.contains_iff_mem.mp ha) with ⟨k, hk, hka⟩
    refine ⟨⟨k, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    dsimp [eA]; rw [getD_eq_getElem' c.A k 0 hk, hka]
  have heA_bij : Function.Bijective eA := ⟨heA_inj, heA_surj⟩
  let eqA : Fin 6 ≃ {a : Fin 13 // a ∈ Af} := Equiv.ofBijective eA heA_bij
  have heT_surj : Function.Surjective eT := by
    intro ⟨j, hj⟩
    simp only [Af, listToFinset13, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hx := List.all_eq_true.mp hpart j.val (List.mem_range.mpr j.isLt)
    have hAfalse : c.A.contains j.val = false := by cases h : c.A.contains j.val <;> simp_all
    rw [hAfalse] at hx
    have hTtrue : c.T.contains j.val = true := by cases h : c.T.contains j.val <;> simp_all
    rcases List.getElem_of_mem (List.contains_iff_mem.mp hTtrue) with ⟨k, hk, hkj⟩
    refine ⟨⟨k, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    dsimp [eT]; rw [getD_eq_getElem' c.T k 0 hk, hkj]
  have hL_id : ∀ r col : Fin 6,
      (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
        (C13 (eT idx).val.val (eA col).val.val : ZMod 13)) =
      if r = col then 1 else 0 := by
    intro r col
    unfold checkLeftInv at hLinv
    have hr := List.all_eq_true.mp hLinv r.val (List.mem_range.mpr r.isLt)
    have hrc := List.all_eq_true.mp hr col.val (List.mem_range.mpr col.isLt)
    simp only [beq_iff_eq] at hrc
    have hcast : (((List.range 7).foldl (fun acc idx =>
        (acc + (c.L.getD r.val []).getD idx 0 * C13 (c.T.getD idx 0) (c.A.getD col.val 0)) % 13) 0 : ℕ) : ZMod 13) =
        ((if r.val = col.val then 1 else 0 : ℕ) : ZMod 13) := congrArg Nat.cast hrc
    rw [foldl_add_mod13] at hcast
    convert hcast using 1
    · refine Finset.sum_congr rfl fun idx _ => by simp [eT, eA]
    · by_cases h : r = col
      · subst h; simp
      · have hne : r.val ≠ col.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
  have hh_null : ∀ col : Fin 6,
      (∑ idx : Fin 7, (c.h.getD idx.val 0 : ZMod 13) *
        (C13 (eT idx).val.val (eA col).val.val : ZMod 13)) = 0 := by
    intro col
    unfold checkNullVec at hNull
    have hN2 := (Bool.and_eq_true _ _).mp hNull |>.2
    have hcol := List.all_eq_true.mp hN2 col.val (List.mem_range.mpr col.isLt)
    simp only [beq_iff_eq] at hcol
    have hcast := congrArg (Nat.cast (R := ZMod 13)) hcol
    rw [foldl_add_mod13] at hcast
    simpa [eT, eA] using hcast
  intro β δ hβ hne hr
  let β6 : Fin 6 → ℤ := fun col => β (eA col)
  let δ6 : Fin 6 → ℤ := fun col => δ (eA col)
  have hr6 : ∀ idx : Fin 7,
      (∑ col : Fin 6, ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13) +
        (B13 (eA col).val.val (eT idx).val.val : ZMod 13) * (β6 col : ZMod 13))) = 0 := by
    intro idx
    have h1 := hr (eT idx)
    push_cast at h1
    rw [← Equiv.sum_comp eqA] at h1
    exact h1
  have hδ_eq : ∀ r : Fin 6,
      (δ6 r : ZMod 13) =
      - ∑ col : Fin 6,
          (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
            (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) * (β6 col : ZMod 13) := by
    intro r
    have h0 : (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
        (∑ col : Fin 6, ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13) +
          (B13 (eA col).val.val (eT idx).val.val : ZMod 13) * (β6 col : ZMod 13)))) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => by rw [hr6 idx, mul_zero]
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at h0
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at h0
    have hleft : (∑ col : Fin 6, ∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
        ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13))) = (δ6 r : ZMod 13) := by
      have hre : ∀ col : Fin 6,
          (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
            ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13))) =
          (if r = col then 1 else 0) * (δ6 col : ZMod 13) := by
        intro col
        rw [← hL_id r col, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx _ => by ring
      simp_rw [hre]; simp
    have hright : (∑ idx : Fin 7, ∑ col : Fin 6, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
        ((B13 (eA col).val.val (eT idx).val.val : ZMod 13) * (β6 col : ZMod 13))) =
        ∑ col : Fin 6, (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
          (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) * (β6 col : ZMod 13) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hleft, hright] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hβ_ne : ∃ col : Fin 6, β6 col ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hne with ⟨a, ha⟩
    rcases heA_surj a with ⟨r, rfl⟩
    have hbr : β6 r = 0 := hall r
    have hdr : (δ6 r : ZMod 13) = 0 := by
      rw [hδ_eq r]
      have : ∀ col : Fin 6, (β6 col : ZMod 13) = 0 := fun col => by rw [hall col]; simp
      simp [this]
    rcases ha with hb | hd
    · exact hb hbr
    · exact hd hdr
  have hu_dot : (∑ col : Fin 6, ((computeU c.A c.T c.h).getD col.val 0 : ZMod 13) * (β6 col : ZMod 13)) = 0 := by
    have h0 : (∑ idx : Fin 7, (c.h.getD idx.val 0 : ZMod 13) *
        (∑ col : Fin 6, ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13) +
          (B13 (eA col).val.val (eT idx).val.val : ZMod 13) * (β6 col : ZMod 13)))) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => by rw [hr6 idx, mul_zero]
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at h0
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at h0
    have hleft : (∑ col : Fin 6, ∑ idx : Fin 7, (c.h.getD idx.val 0 : ZMod 13) *
        ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13))) = 0 := by
      refine Finset.sum_eq_zero fun col _ => ?_
      have : (∑ idx : Fin 7, (c.h.getD idx.val 0 : ZMod 13) *
          ((C13 (eT idx).val.val (eA col).val.val : ZMod 13) * (δ6 col : ZMod 13))) =
          (∑ idx : Fin 7, (c.h.getD idx.val 0 : ZMod 13) *
            (C13 (eT idx).val.val (eA col).val.val : ZMod 13)) * (δ6 col : ZMod 13) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun idx _ => by ring
      rw [this, hh_null col, zero_mul]
    rw [hleft, zero_add, Finset.sum_comm] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun col _ => ?_
    have hulen : (computeU c.A c.T c.h).length = 6 := by simp [computeU, hAlen]
    have hget : (computeU c.A c.T c.h).getD col.val 0 =
        (List.range 7).foldl (fun acc idx => (acc + c.h.getD idx 0 * B13 (c.A.getD col.val 0) (c.T.getD idx 0)) % 13) 0 := by
      rw [getD_eq_getElem' (computeU c.A c.T c.h) col.val 0 (by omega)]
      simp only [computeU, List.getElem_map]
      rw [← getD_eq_getElem' c.A col.val 0 (by omega)]
    rw [hget, foldl_add_mod13, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ => by simp [eA, eT]; ring
  let firstNonzeroSign : ℤ :=
    if β6 0 ≠ 0 then β6 0
    else if β6 1 ≠ 0 then β6 1
    else if β6 2 ≠ 0 then β6 2
    else if β6 3 ≠ 0 then β6 3
    else if β6 4 ≠ 0 then β6 4
    else β6 5
  have hβ6_ne_or : β6 0 ≠ 0 ∨ β6 1 ≠ 0 ∨ β6 2 ≠ 0 ∨ β6 3 ≠ 0 ∨ β6 4 ≠ 0 ∨ β6 5 ≠ 0 := by
    rcases hβ_ne with ⟨⟨k, hk⟩, hcol⟩
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hcol
    · exact Or.inr (Or.inl hcol)
    · exact Or.inr (Or.inr (Or.inl hcol))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcol)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcol))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcol))))
  have hs_pm : firstNonzeroSign = 1 ∨ firstNonzeroSign = -1 := by
    have h0 : β6 0 = -1 ∨ β6 0 = 0 ∨ β6 0 = 1 := hβ (eA 0)
    have h1 : β6 1 = -1 ∨ β6 1 = 0 ∨ β6 1 = 1 := hβ (eA 1)
    have h2 : β6 2 = -1 ∨ β6 2 = 0 ∨ β6 2 = 1 := hβ (eA 2)
    have h3 : β6 3 = -1 ∨ β6 3 = 0 ∨ β6 3 = 1 := hβ (eA 3)
    have h4 : β6 4 = -1 ∨ β6 4 = 0 ∨ β6 4 = 1 := hβ (eA 4)
    have h5 : β6 5 = -1 ∨ β6 5 = 0 ∨ β6 5 = 1 := hβ (eA 5)
    dsimp only [firstNonzeroSign]
    split_ifs
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases hβ6_ne_or with hc | hc | hc | hc | hc | hc <;> omega
  let βh : Fin 6 → ℤ := fun col => firstNonzeroSign * β6 col
  let encTrit : ℤ → Nat := fun z => if z = 1 then 1 else if z = -1 then 2 else 0
  let b0 := encTrit (βh 0); let b1 := encTrit (βh 1); let b2 := encTrit (βh 2)
  let b3 := encTrit (βh 3); let b4 := encTrit (βh 4); let b5 := encTrit (βh 5)
  have hβh_trit : ∀ col : Fin 6, βh col = -1 ∨ βh col = 0 ∨ βh col = 1 := by
    intro col
    have hc := hβ (eA col)
    dsimp [βh, β6]
    rcases hs_pm with hs | hs <;> rw [hs] <;> rcases hc with h | h | h <;> rw [h] <;> norm_num
  have hb_in : ∀ col : Fin 6, encTrit (βh col) ∈ ([0, 1, 2] : List Nat) := by
    intro col; rcases hβh_trit col with h | h | h <;> simp [encTrit, h]
  have hhalf : isHalfBeta6 b0 b1 b2 b3 b4 b5 = true :=
    isHalfBeta6_scaled (β6 0) (β6 1) (β6 2) (β6 3) (β6 4) (β6 5)
      (hβ (eA 0)) (hβ (eA 1)) (hβ (eA 2)) (hβ (eA 3)) (hβ (eA 4)) (hβ (eA 5)) hβ6_ne_or
  have htrit13 : ∀ col : Fin 6, ((tritToMod13 (encTrit (βh col)) : ℕ) : ZMod 13) = (βh col : ZMod 13) := by
    intro col
    rcases hβh_trit col with h | h | h
    · rw [h]; decide
    · rw [h]; simp [encTrit, tritToMod13]
    · rw [h]; simp [encTrit, tritToMod13]
  have htrit2 : ∀ col : Fin 6, ((tritToBit (encTrit (βh col)) : ℕ) : ZMod 2) = (βh col : ZMod 2) := by
    intro col
    rcases hβh_trit col with h | h | h
    · rw [h]; decide
    · rw [h]; simp [encTrit, tritToBit]
    · rw [h]; simp [encTrit, tritToBit]
  have hdot6_13_eq : ∀ v : List Nat,
      ((dot6_13 v (tritToMod13 b0) (tritToMod13 b1) (tritToMod13 b2)
          (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) : ℕ) : ZMod 13) =
      ∑ col : Fin 6, (v.getD col.val 0 : ZMod 13) * (βh col : ZMod 13) := by
    intro v
    unfold dot6_13
    rw [ZMod.natCast_mod]
    push_cast
    rw [Fin.sum_univ_six]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ← htrit13]
    rfl
  have hdot6_2_eq : ∀ v : List Nat,
      ((dot6_2 v (tritToBit b0) (tritToBit b1) (tritToBit b2)
          (tritToBit b3) (tritToBit b4) (tritToBit b5) : ℕ) : ZMod 2) =
      ∑ col : Fin 6, (v.getD col.val 0 : ZMod 2) * (βh col : ZMod 2) := by
    intro v
    unfold dot6_2
    rw [ZMod.natCast_mod]
    push_cast
    rw [Fin.sum_univ_six]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ← htrit2]
    rfl
  have hu_zero_nat : dot6_13 (computeU c.A c.T c.h) (tritToMod13 b0) (tritToMod13 b1)
      (tritToMod13 b2) (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) = 0 := by
    have hz : ((dot6_13 (computeU c.A c.T c.h) (tritToMod13 b0) (tritToMod13 b1)
        (tritToMod13 b2) (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) : ℕ) : ZMod 13) = 0 := by
      rw [hdot6_13_eq]
      have hscale : (∑ col : Fin 6, ((computeU c.A c.T c.h).getD col.val 0 : ZMod 13) * (βh col : ZMod 13)) =
          (firstNonzeroSign : ZMod 13) *
          (∑ col : Fin 6, ((computeU c.A c.T c.h).getD col.val 0 : ZMod 13) * (β6 col : ZMod 13)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by dsimp [βh]; push_cast; ring
      rw [hscale, hu_dot, mul_zero]
    have hlt : dot6_13 (computeU c.A c.T c.h) (tritToMod13 b0) (tritToMod13 b1)
        (tritToMod13 b2) (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) < 13 :=
      Nat.mod_lt _ (by omega)
    have hdvd : 13 ∣ dot6_13 (computeU c.A c.T c.h) (tritToMod13 b0) (tritToMod13 b1)
        (tritToMod13 b2) (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) :=
      (ZMod.natCast_eq_zero_iff _ 13).mp hz
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  unfold checkAllHalfBetas at hBetas
  have hstep0 := List.all_eq_true.mp hBetas b0 (hb_in 0)
  have hstep1 := List.all_eq_true.mp hstep0 b1 (hb_in 1)
  have hstep2 := List.all_eq_true.mp hstep1 b2 (hb_in 2)
  have hstep3 := List.all_eq_true.mp hstep2 b3 (hb_in 3)
  have hstep4 := List.all_eq_true.mp hstep3 b4 (hb_in 4)
  have hstep5 := List.all_eq_true.mp hstep4 b5 (hb_in 5)
  simp only [hhalf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu_zero_nat, bne_self_eq_false] at hstep5
  rcases List.any_eq_true.mp hstep5 with ⟨jnat, hjmem, hjok⟩
  have hjlt : jnat < 7 := List.mem_range.mp hjmem
  let j0 : Fin 7 := ⟨jnat, hjlt⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hjok
  rcases hjok with ⟨hσ_nat, hc_nat⟩
  refine ⟨eT j0, ?_, ?_⟩
  · have hσz : ((dot6_2 ((computeGTA c.A c.T).getD jnat []) (tritToBit b0) (tritToBit b1)
        (tritToBit b2) (tritToBit b3) (tritToBit b4) (tritToBit b5) : ℕ) : ZMod 2) = 1 := by
      rw [hσ_nat]; simp
    rw [hdot6_2_eq] at hσz
    push_cast
    rw [← Equiv.sum_comp eqA]
    change (∑ col : Fin 6, (G13 (eT j0).val.val (eA col).val.val : ZMod 2) * (β (eA col) : ZMod 2)) = 1
    rw [← hσz]
    refine Finset.sum_congr rfl fun col _ => ?_
    have hGTA_get : ((computeGTA c.A c.T).getD jnat []).getD col.val 0 = G13 (eT j0).val.val (eA col).val.val := by
      have hlen1 : (computeGTA c.A c.T).length = 7 := by simp [computeGTA, hTlen]
      rw [getD_eq_getElem' (computeGTA c.A c.T) jnat [] (by omega)]
      simp only [computeGTA, List.getElem_map]
      have hlen2 : (c.A.map fun ai => G13 c.T[jnat] ai).length = 6 := by simp [hAlen]
      rw [getD_eq_getElem' _ col.val 0 (by omega), List.getElem_map]
      simp only [eT, eA, j0, getD_eq_getElem' c.T jnat 0 (by omega), getD_eq_getElem' c.A col.val 0 (by omega)]
    rw [hGTA_get]
    have hpm2 : (firstNonzeroSign : ZMod 2) = 1 := by rcases hs_pm with h | h <;> rw [h] <;> decide
    dsimp [βh, β6]; push_cast; rw [hpm2, one_mul]
  · have hcz : ((dot6_13 ((computeMc c.A c.T c.L).getD jnat []) (tritToMod13 b0) (tritToMod13 b1)
        (tritToMod13 b2) (tritToMod13 b3) (tritToMod13 b4) (tritToMod13 b5) : ℕ) : ZMod 13) = 0 := by
      rw [hc_nat]; simp
    rw [hdot6_13_eq] at hcz
    have hMc_eq : ∀ col : Fin 6,
        (((computeMc c.A c.T c.L).getD jnat []).getD col.val 0 : ZMod 13) =
        - ∑ r : Fin 6, (B13 (eT j0).val.val (eA r).val.val : ZMod 13) *
            (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
              (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) := by
      intro col
      have hlen1 : (computeMc c.A c.T c.L).length = 7 := by simp [computeMc, hTlen]
      rw [getD_eq_getElem' (computeMc c.A c.T c.L) jnat [] (by omega)]
      simp only [computeMc, List.getElem_map]
      rw [getD_eq_getElem' _ col.val 0 (by simp)]
      simp only [List.getElem_map, List.getElem_range]
      set s_inner := (List.range 6).foldl (fun acc r =>
        (acc + B13 c.T[jnat] (c.A.getD r 0) *
          (((List.range 6).map fun r' => c.A.map fun a =>
            (List.range 7).foldl (fun acc2 idx => (acc2 + (c.L.getD r' []).getD idx 0 * B13 a (c.T.getD idx 0)) % 13) 0).getD r []).getD col.val 0) % 13) 0
      have hs_lt : s_inner ≤ 13 := by
        have hstep : ∀ (l : List ℕ) (init : ℕ), init < 13 →
            l.foldl (fun acc r => (acc + B13 c.T[jnat] (c.A.getD r 0) *
              (((List.range 6).map fun r' => c.A.map fun a =>
                (List.range 7).foldl (fun acc2 idx => (acc2 + (c.L.getD r' []).getD idx 0 * B13 a (c.T.getD idx 0)) % 13) 0).getD r []).getD col.val 0) % 13) init < 13 := by
          intro l; induction l with
          | nil => intro init hi; exact hi
          | cons _ _ ihl => intro init _; exact ihl _ (Nat.mod_lt _ (by omega))
        exact Nat.le_of_lt (hstep _ 0 (by omega))
      rw [ZMod.natCast_mod, Nat.cast_sub hs_lt]
      have h13z : ((13 : ℕ) : ZMod 13) = 0 := by decide
      rw [h13z, zero_sub]
      congr 1
      rw [foldl_add_mod13]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.cast_mul]
      congr 1
      · simp only [eT, eA, j0, getD_eq_getElem' c.T jnat 0 (by omega), getD_eq_getElem' c.A r.val 0 (by omega)]
      · rw [getD_eq_getElem' _ r.val [] (by simp)]
        simp only [List.getElem_map, List.getElem_range]
        rw [getD_eq_getElem' _ col.val 0 (by simp [hAlen])]
        simp only [List.getElem_map]
        rw [foldl_add_mod13]
        refine Finset.sum_congr rfl fun idx _ => by
          simp only [eA, eT, getD_eq_getElem' c.A col.val 0 (by omega), getD_eq_getElem' c.T idx.val 0 (by omega)]
          push_cast; rfl
    generalize (computeMc c.A c.T c.L).getD jnat [] = McRow at hcz hMc_eq
    push_cast
    rw [← Equiv.sum_comp eqA]
    change (∑ r : Fin 6, (B13 (eT j0).val.val (eA r).val.val : ZMod 13) * (δ (eA r) : ZMod 13)) = 0
    have hc_expand :
        (∑ r : Fin 6, (B13 (eT j0).val.val (eA r).val.val : ZMod 13) * (δ (eA r) : ZMod 13)) =
        ∑ col : Fin 6, (McRow.getD col.val 0 : ZMod 13) * (β6 col : ZMod 13) := by
      calc (∑ r : Fin 6, (B13 (eT j0).val.val (eA r).val.val : ZMod 13) * (δ (eA r) : ZMod 13))
          = ∑ r : Fin 6, (B13 (eT j0).val.val (eA r).val.val : ZMod 13) *
              (- ∑ col : Fin 6,
                (∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
                  (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) * (β6 col : ZMod 13)) := by
            refine Finset.sum_congr rfl fun r _ => by
              rw [show (δ (eA r) : ZMod 13) = (δ6 r : ZMod 13) from rfl, hδ_eq r]
        _ = - ∑ r : Fin 6, ∑ col : Fin 6,
              (B13 (eT j0).val.val (eA r).val.val : ZMod 13) *
              ((∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
                (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) * (β6 col : ZMod 13)) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        _ = - ∑ col : Fin 6, ∑ r : Fin 6,
              (B13 (eT j0).val.val (eA r).val.val : ZMod 13) *
              ((∑ idx : Fin 7, ((c.L.getD r.val []).getD idx.val 0 : ZMod 13) *
                (B13 (eA col).val.val (eT idx).val.val : ZMod 13)) * (β6 col : ZMod 13)) := by
            rw [Finset.sum_comm]
        _ = ∑ col : Fin 6, (McRow.getD col.val 0 : ZMod 13) * (β6 col : ZMod 13) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun col _ => ?_
            rw [hMc_eq col, neg_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ => by rw [← mul_assoc]
    rw [hc_expand]
    have hscale : (∑ col : Fin 6, (McRow.getD col.val 0 : ZMod 13) * (βh col : ZMod 13)) =
        (firstNonzeroSign : ZMod 13) *
        (∑ col : Fin 6, (McRow.getD col.val 0 : ZMod 13) * (β6 col : ZMod 13)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by dsimp [βh]; push_cast; ring
    rw [hscale] at hcz
    rcases hs_pm with h | h <;> rw [h] at hcz <;> simpa using hcz

-- ---------------------------------------------------------------------------
-- 6. Final Pure-Kernel Metadata Check & End-to-End `AME(13, 26)` Theorem!
-- ---------------------------------------------------------------------------

/-- Pure-kernel `Nodup` checker on `List Nat`. -/
def isNodupList : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && isNodupList as

private lemma nodup_of_isNodupList : ∀ {L : List Nat}, isNodupList L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    unfold isNodupList at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isNodupList h.2⟩
    intro hmem
    have hc : as.contains a = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at hc
    exact Bool.false_ne_true hc

/-- Check that every orbit certificate in `allOrbitCerts` has `< 13` entries and no duplicates. -/
def checkCertMeta (c : OrbitCert) : Bool :=
  c.A.all (· < 13) && c.T.all (· < 13) && isNodupList c.A && isNodupList c.T

set_option maxRecDepth 20000 in
theorem allOrbitCerts_meta_ok : allOrbitCerts.all checkCertMeta = true := by
  decide

/-- Extract orbit coverage for any strictly increasing 6-tuple in `{0..12}` without unfolding `orbitReps`. -/
private lemma covered_of_strict_inc (a0 a1 a2 a3 a4 a5 : ℕ)
    (h0 : a0 < 13) (h1 : a1 < 13) (h2 : a2 < 13) (h3 : a3 < 13) (h4 : a4 < 13) (h5 : a5 < 13)
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5) :
    orbitReps.any (fun rep => inQOrbit6 a0 a1 a2 a3 a4 a5 rep) = true := by
  have hcov := all_1716_cuts_covered
  unfold checkAll1716CutsCovered at hcov
  have s0 := List.all_eq_true.mp hcov a0 (List.mem_range.mpr (by omega))
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_range.mpr (by omega))
  simp only [h01, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 a2 (List.mem_range.mpr (by omega))
  simp only [h12, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 a3 (List.mem_range.mpr (by omega))
  simp only [h23, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 a4 (List.mem_range.mpr (by omega))
  simp only [h34, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 a5 (List.mem_range.mpr h5)
  simp only [h45, ↓reduceIte] at s5
  unfold checkCutFast at s5
  cases hlu : repBST.lookup (canonMask6 a0 a1 a2 a3 a4 a5) with
  | none => simp [hlu] at s5
  | some rep =>
    simp only [hlu] at s5
    have hmem_bst : rep ∈ repBST.toList := RepBST.lookup_mem hlu
    have hcont : orbitRepsLit.contains rep = true :=
      List.all_eq_true.mp repBST_subset rep hmem_bst
    have hmem_lit : rep ∈ orbitRepsLit := List.contains_iff_mem.mp hcont
    have hmem : rep ∈ orbitReps := orbitReps_eq_lit.symm ▸ hmem_lit
    exact List.any_eq_true.mpr ⟨rep, hmem, s5⟩

/-- Every 6-subset `A : Finset (Fin 13)` with `A.card = 6` satisfies `CutSatisfiesAme A`. -/
theorem all_1716_cuts_satisfy_ame (A : Finset (Fin 13)) (hcard : A.card = 6) :
    CutSatisfiesAme A := by
  let s : List (Fin 13) := A.sort (· ≤ ·)
  have hslen : s.length = 6 := by rw [Finset.length_sort, hcard]
  have hsorted : s.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort A (· ≤ ·)
    have hnd : s.Nodup := A.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hp i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq))
  let a0 := s[0].val; let a1 := s[1].val; let a2 := s[2].val
  let a3 := s[3].val; let a4 := s[4].val; let a5 := s[5].val
  have hlt01 : a0 < a1 := List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
  have hlt12 : a1 < a2 := List.pairwise_iff_getElem.mp hsorted 1 2 (by omega) (by omega) (by omega)
  have hlt23 : a2 < a3 := List.pairwise_iff_getElem.mp hsorted 2 3 (by omega) (by omega) (by omega)
  have hlt34 : a3 < a4 := List.pairwise_iff_getElem.mp hsorted 3 4 (by omega) (by omega) (by omega)
  have hlt45 : a4 < a5 := List.pairwise_iff_getElem.mp hsorted 4 5 (by omega) (by omega) (by omega)
  have h5 := covered_of_strict_inc a0 a1 a2 a3 a4 a5
    s[0].isLt s[1].isLt s[2].isLt s[3].isLt s[4].isLt s[5].isLt
    hlt01 hlt12 hlt23 hlt34 hlt45
  rcases List.any_eq_true.mp h5 with ⟨rep, hrep_mem, hinorb⟩
  rcases List.mem_map.mp hrep_mem with ⟨cert, hcert_mem, rfl⟩
  have hcert_ok : checkOrbitCert cert.A cert.T cert.L cert.h = true :=
    List.all_eq_true.mp all_292_orbits_cert_ok cert hcert_mem
  have hcert_meta : checkCertMeta cert = true :=
    List.all_eq_true.mp allOrbitCerts_meta_ok cert hcert_mem
  unfold checkCertMeta at hcert_meta
  simp only [Bool.and_eq_true] at hcert_meta
  rcases hcert_meta with ⟨⟨⟨hAlt, hTlt⟩, hAnd⟩, hTnd⟩
  have hrep_ame : CutSatisfiesAme (listToFinset13 cert.A) :=
    orbitCert_sound cert hcert_ok hAlt hTlt (nodup_of_isNodupList hAnd) (nodup_of_isNodupList hTnd)
  unfold inQOrbit6 at hinorb
  rcases List.any_eq_true.mp hinorb with ⟨qnat, hqmem, hqall⟩
  have hqlt : qnat < 13 := by
    simp only [Q13, List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let q : Fin 13 := ⟨qnat, hqlt⟩
  have hq_qr : isQR13 q.val = true := by
    dsimp only [q]
    simp only [Q13, List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have himg_eq : (listToFinset13 cert.A).image (fun a : Fin 13 => ⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩) = A := by
    have hsub : (listToFinset13 cert.A).image (fun a : Fin 13 => ⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      simp only [listToFinset13, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hqr := List.all_eq_true.mp hqall a.val (List.contains_iff_mem.mp ha)
      simp only [Bool.or_eq_true, beq_iff_eq] at hqr
      have hs_mem : ∀ k : ℕ, (hk : k < 6) → s[k]'(hslen ▸ hk) ∈ A := fun k hk =>
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hslen ▸ hk))
      rcases hqr with (((((heq | heq) | heq) | heq) | heq) | heq)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[0]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 0 (by omega)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[1]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 1 (by omega)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[2]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 2 (by omega)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[3]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 3 (by omega)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[4]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 4 (by omega)
      · exact (show (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = s[5]'(hslen ▸ (by omega)) from Fin.ext heq) ▸ hs_mem 5 (by omega)
    have hcard_rep : (listToFinset13 cert.A).card = 6 := by
      have hAlen : cert.A.length = 6 := by
        unfold checkOrbitCert at hcert_ok
        simp only [Bool.and_eq_true, beq_iff_eq] at hcert_ok
        exact hcert_ok.1.1.1.1.1
      have hbij : (listToFinset13 cert.A).card = cert.A.length := by
        rw [← List.toFinset_card_of_nodup (nodup_of_isNodupList hAnd)]
        refine Finset.card_bij (fun (a : Fin 13) _ => a.val)
          (fun a ha => by
            simp only [listToFinset13, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact List.mem_toFinset.mpr (List.contains_iff_mem.mp ha))
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => by
            have hm := List.mem_toFinset.mp hn
            have hlt : n < 13 := of_decide_eq_true (List.all_eq_true.mp hAlt n hm)
            exact ⟨⟨n, hlt⟩, by simp [listToFinset13, hm], rfl⟩)
      rw [hbij, hAlen]
    have hq_inj : Function.Injective (fun a : Fin 13 => (⟨(q.val * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13)) := by
      intro x y hxy
      have hqne : q.val ≠ 0 := by
        intro h0
        rw [h0] at hq_qr
        exact absurd hq_qr (by decide)
      have hinv := inv13_mul q hqne
      have hv : (q.val * x.val) % 13 = (q.val * y.val) % 13 := congrArg Fin.val hxy
      have hx := mod13_mul_cancel (inv13 q.val) q.val x.val hinv x.isLt
      have hy := mod13_mul_cancel (inv13 q.val) q.val y.val hinv y.isLt
      exact Fin.ext (by rw [← hx, hv, hy])
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hq_inj, hcard_rep, hcard]
  rw [← himg_eq]
  exact cutSatisfiesAme_q_mul hq_qr hrep_ame

/-- **Main End-to-End Theorem (`AME(13, 26)`)**:
Pandya's explicit `26^13`-dimensional pure state `pandyaState` has unit norm and
maximally mixed 6-party reduced density matrix `ρ_A = (26^6)⁻¹ * I` on EVERY
6-party cut `A : Finset (Fin 13)` (`A.card = 6`). -/
theorem pandya_ame13_26_is_ame (A : Finset (Fin 13)) (hcard : A.card = 6)
    (xA xA' : {i : Fin 13 // i ∈ A} → Fin 2)
    (yA yA' : {i : Fin 13 // i ∈ A} → Fin 13) :
    rhoA A xA xA' yA yA' = if xA = xA' ∧ yA = yA' then ((26 : ℂ) ^ 6)⁻¹ else 0 :=
  rhoA_eq_maximally_mixed A hcard (all_1716_cuts_satisfy_ame A hcard) xA xA' yA yA'

end Oqp35Ame.Ame13_26Bridge
