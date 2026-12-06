module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Shadow LP & Quantum MacWilliams Core (OQP #35)

Defines the exact quaternary Krawtchouk polynomials `K_m(j; N, 4)`, the Quantum MacWilliams
transform `b_m`, and the Rains Shadow transform `s_m` directly inside Lean 4, and proves the
universal pure-kernel Farkas refutation theorem `false_of_farkas_cert` without any external
identity hypothesis, placeholders, or compiler-trusted evaluation.
-/

@[expose] public section

namespace Oqp35Ame

open scoped BigOperators

/-- Linear-time binomial coefficient for fast pure-kernel reduction. -/
def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Exact integer quaternary Krawtchouk polynomial `K_m(j; N, 4) = [w^m] (1 + 3w)^{N-j} (1 - w)^j`. -/
def krawtchouk4Int (N m j : ℕ) : ℤ :=
  ∑ u ∈ Finset.range (m + 1),
    ((-1 : ℤ) ^ u) * ((3 : ℤ) ^ (m - u)) *
      ((fastChoose j u : ℤ) * (fastChoose (N - j) (m - u) : ℤ))

/-- Quantum MacWilliams dual enumerator `b_m = 2^{-N} ∑_r K_m(r; N, 4) a_r` (Pandya Eq. 35). -/
def macWilliams (N : ℕ) (a : Fin (N + 1) → ℚ) (m : ℕ) : ℚ :=
  ((2 : ℚ) ^ N)⁻¹ * ∑ r : Fin (N + 1), (krawtchouk4Int N m r.val : ℚ) * a r

/-- Rains shadow enumerator `s_m = 2^{-N} ∑_r (-1)^r K_m(r; N, 4) a_r` (Pandya Eq. 35). -/
def shadowTransform (N : ℕ) (a : Fin (N + 1) → ℚ) (m : ℕ) : ℚ :=
  ((2 : ℚ) ^ N)⁻¹ * ∑ r : Fin (N + 1), (((-1 : ℤ) ^ r.val * krawtchouk4Int N m r.val : ℤ) : ℚ) * a r

/-- Cauchy–Schwarz rank difference `D_j = R * b_j - a_j` (Pandya Eq. 36). -/
def diffD (N R : ℕ) (a : Fin (N + 1) → ℚ) (j : Fin (N + 1)) : ℚ :=
  (R : ℚ) * macWilliams N a j.val - a j

/-- Complementary purification purity difference `D_t^c = ∑_{j ≤ t} C(N-j, t-j) (R a_j - b_j)`
(Pandya Eq. 38). -/
def diffDc (N R : ℕ) (a : Fin (N + 1) → ℚ) (t : ℕ) : ℚ :=
  ∑ j : Fin (N + 1),
    if j.val ≤ t then
      (fastChoose (N - j.val) (t - j.val) : ℚ) * ((R : ℚ) * a j - macWilliams N a j.val)
    else 0

/-- Unconditional Shor–Laflamme / Rains necessary conditions for an arbitrary-spectrum
`k`-uniform `N`-qubit density matrix of rank at most `R` (Pandya, arXiv:2611.17216v1, App. F.2). -/
structure UniformRankSystem (N k R : ℕ) where
  /-- Shor–Laflamme enumerator `a_j = ∑_{wt(E)=j} (Tr E ρ)^2`. -/
  a : Fin (N + 1) → ℚ
  /-- Normalization `a_0 = (Tr ρ)^2 = 1`. -/
  ha0 : a ⟨0, Nat.zero_lt_succ N⟩ = 1
  /-- `k`-uniformity: `a_j = 0` for `1 ≤ j ≤ k`. -/
  ha_unif : ∀ j : Fin (N + 1), 1 ≤ j.val → j.val ≤ k → a j = 0
  /-- Nonnegativity `a_j ≥ 0`. -/
  ha_nonneg : ∀ j : Fin (N + 1), 0 ≤ a j
  /-- Nonnegativity of Rains shadow enumerator `s_m ≥ 0`. -/
  hs_nonneg : ∀ m : ℕ, m ≤ N → 0 ≤ shadowTransform N a m
  /-- Cauchy–Schwarz rank bound `D_j = R b_j - a_j ≥ 0`. -/
  hD_nonneg : ∀ j : Fin (N + 1), 0 ≤ diffD N R a j
  /-- Complementary purification purity bound `D_t^c ≥ 0`. -/
  hDc_nonneg : ∀ t : ℕ, t ≤ N → 0 ≤ diffDc N R a t

-- ---------------------------------------------------------------------------
-- Integer-scaled coefficient extractor (multiplied by 2^N) for pure-kernel reduction
-- ---------------------------------------------------------------------------

/-- Integer coefficient of `a_r` in `2^N * s_m`. -/
def coeffSInt (N m r : ℕ) : ℤ :=
  ((-1 : ℤ) ^ r) * krawtchouk4Int N m r

/-- Integer coefficient of `a_r` in `2^N * D_j`. -/
def coeffDInt (N R j r : ℕ) : ℤ :=
  (R : ℤ) * krawtchouk4Int N j r - (if r = j then (2 : ℤ) ^ N else 0)

/-- Integer coefficient of `a_r` in `2^N * D_t^c`. -/
def coeffDcInt (N R t r : ℕ) : ℤ :=
  (if r ≤ t then (fastChoose (N - r) (t - r) : ℤ) * (R : ℤ) * (2 : ℤ) ^ N else 0) -
    ∑ j ∈ Finset.range (t + 1),
      (fastChoose (N - j) (t - j) : ℤ) * krawtchouk4Int N j r

/-- Integer coefficient of `a_r` in `2^N * a_u`. -/
def coeffAInt (N u r : ℕ) : ℤ :=
  if r = u then (2 : ℤ) ^ N else 0

/-- Total integer coefficient of `a_r` in `2^N * (Farkas linear combination)`. -/
def farkasCoeffInt (N R : ℕ) (ws wd wdc wa : List (ℕ × ℕ)) (r : ℕ) : ℤ :=
  (ws.map (fun p => (p.2 : ℤ) * coeffSInt N p.1 r)).sum +
  (wd.map (fun p => (p.2 : ℤ) * coeffDInt N R p.1 r)).sum +
  (wdc.map (fun p => (p.2 : ℤ) * coeffDcInt N R p.1 r)).sum +
  (wa.map (fun p => (p.2 : ℤ) * coeffAInt N p.1 r)).sum

-- ---------------------------------------------------------------------------
-- Exact algebraic expansion lemmas: 2^N * (term) = ∑_r (coeffInt r : ℚ) * a r
-- ---------------------------------------------------------------------------

private lemma pow_two_ne_zero (N : ℕ) : ((2 : ℚ) ^ N) ≠ 0 := by positivity

private lemma two_pow_mul_macWilliams (N : ℕ) (a : Fin (N + 1) → ℚ) (m : ℕ) :
    (2 : ℚ) ^ N * macWilliams N a m =
      ∑ r : Fin (N + 1), (krawtchouk4Int N m r.val : ℚ) * a r := by
  unfold macWilliams
  rw [mul_inv_cancel_left₀ (pow_two_ne_zero N)]

private lemma two_pow_mul_shadow (N : ℕ) (a : Fin (N + 1) → ℚ) (m : ℕ) :
    (2 : ℚ) ^ N * shadowTransform N a m =
      ∑ r : Fin (N + 1), (coeffSInt N m r.val : ℚ) * a r := by
  unfold shadowTransform coeffSInt
  rw [mul_inv_cancel_left₀ (pow_two_ne_zero N)]

private lemma two_pow_mul_diffD (N R : ℕ) (a : Fin (N + 1) → ℚ) (j : Fin (N + 1)) :
    (2 : ℚ) ^ N * diffD N R a j =
      ∑ r : Fin (N + 1), (coeffDInt N R j.val r.val : ℚ) * a r := by
  unfold diffD coeffDInt
  have h1 : (2 : ℚ) ^ N * ((R : ℚ) * macWilliams N a j.val - a j) =
      (R : ℚ) * ((2 : ℚ) ^ N * macWilliams N a j.val) - (2 : ℚ) ^ N * a j := by ring
  rw [h1, two_pow_mul_macWilliams, Finset.mul_sum]
  have h2 : (2 : ℚ) ^ N * a j =
      ∑ r : Fin (N + 1), (if r.val = j.val then (2 : ℚ) ^ N else 0) * a r := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      have hne : r.val ≠ j.val := fun h => hr (Fin.ext h)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.val = j.val
  · simp [hr]; ring
  · simp [hr]; ring

private lemma two_pow_mul_diffDc (N R : ℕ) (a : Fin (N + 1) → ℚ) (t : ℕ) (ht : t ≤ N) :
    (2 : ℚ) ^ N * diffDc N R a t =
      ∑ r : Fin (N + 1), (coeffDcInt N R t r.val : ℚ) * a r := by
  unfold diffDc coeffDcInt
  rw [Finset.mul_sum]
  have hsplit :
      ∑ j : Fin (N + 1), (2 : ℚ) ^ N *
        (if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℚ) *
          ((R : ℚ) * a j - macWilliams N a j.val) else 0) =
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℚ) * (R : ℚ) * (2 : ℚ) ^ N * a j else 0) -
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℚ) *
          ((2 : ℚ) ^ N * macWilliams N a j.val) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hswap :
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℚ) *
          ((2 : ℚ) ^ N * macWilliams N a j.val) else 0) =
      ∑ r : Fin (N + 1),
        ((∑ j ∈ Finset.range (t + 1),
          (fastChoose (N - j) (t - j) : ℤ) * krawtchouk4Int N j r.val : ℤ) : ℚ) * a r := by
    have hfin : ∀ r : Fin (N + 1),
        ((∑ j ∈ Finset.range (t + 1),
          (fastChoose (N - j) (t - j) : ℤ) * krawtchouk4Int N j r.val : ℤ) : ℚ) =
        ∑ j : Fin (N + 1),
          if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℚ) * (krawtchouk4Int N j.val r.val : ℚ) else 0 := by
      intro r
      rw [Int.cast_sum]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro b hb
        have hb' : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        refine ⟨⟨b, Nat.lt_succ_of_le (le_trans hb' ht)⟩, ?_, rfl⟩
        simp [hb']
      · intro j _; push_cast; rfl
    simp_rw [hfin, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [two_pow_mul_macWilliams, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  split_ifs <;> ring

private lemma two_pow_mul_a (N : ℕ) (a : Fin (N + 1) → ℚ) (u : Fin (N + 1)) :
    (2 : ℚ) ^ N * a u = ∑ r : Fin (N + 1), (coeffAInt N u.val r.val : ℚ) * a r := by
  unfold coeffAInt
  rw [Finset.sum_eq_single u]
  · simp
  · intro r _ hr
    have hne : r.val ≠ u.val := fun h => hr (Fin.ext h)
    simp [hne]
  · intro hu; exact absurd (Finset.mem_univ u) hu

-- ---------------------------------------------------------------------------
-- List-sum linearity helpers
-- ---------------------------------------------------------------------------

private lemma list_sum_linear {N : ℕ} (a : Fin (N + 1) → ℚ)
    (l : List (ℕ × ℕ)) (term : ℕ → ℚ) (coeff : ℕ → ℕ → ℤ)
    (hvalid : ∀ p ∈ l, (2 : ℚ) ^ N * term p.1 = ∑ r : Fin (N + 1), (coeff p.1 r.val : ℚ) * a r) :
    (2 : ℚ) ^ N * (l.map (fun p => (p.2 : ℚ) * term p.1)).sum =
      ∑ r : Fin (N + 1), ((l.map (fun p => (p.2 : ℤ) * coeff p.1 r.val)).sum : ℚ) * a r := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hhd := hvalid hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hvalid p (List.mem_cons_of_mem hd hp))
    have hstep : (2 : ℚ) ^ N * ((hd.2 : ℚ) * term hd.1) =
        (hd.2 : ℚ) * ((2 : ℚ) ^ N * term hd.1) := by ring
    rw [hstep, hhd, Finset.mul_sum, htl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring

private lemma list_sum_nonneg_of_mem (l : List (ℕ × ℕ)) (term : ℕ → ℚ)
    (hnonneg : ∀ p ∈ l, 0 ≤ term p.1) :
    0 ≤ (l.map (fun p => (p.2 : ℚ) * term p.1)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ (hd.2 : ℚ) * term hd.1 :=
      mul_nonneg (Nat.cast_nonneg hd.2) (hnonneg hd (List.mem_cons_self ..))
    have h2 : 0 ≤ (tl.map (fun p => (p.2 : ℚ) * term p.1)).sum :=
      ih (fun p hp => hnonneg p (List.mem_cons_of_mem hd hp))
    linarith

-- ---------------------------------------------------------------------------
-- Universal Unconditional Pure-Kernel Farkas Refutation Theorem
-- ---------------------------------------------------------------------------

/-- Universal unconditional Farkas refutation theorem:
if integer multipliers `(ws, wd, wdc, wa)` have valid indices `≤ N`, cancel `farkasCoeffInt`
identically for all `k < r ≤ N`, and yield a strictly negative integer at `r = 0`,
then NO `UniformRankSystem N k R` can exist. -/
theorem false_of_farkas_cert {N k R : ℕ} (sys : UniformRankSystem N k R)
    (ws wd wdc wa : List (ℕ × ℕ))
    (hws_bd : ∀ p ∈ ws, p.1 ≤ N)
    (hwd_bd : ∀ p ∈ wd, p.1 ≤ N)
    (hwdc_bd : ∀ p ∈ wdc, p.1 ≤ N)
    (hwa_bd : ∀ p ∈ wa, p.1 ≤ N)
    (hzero : ∀ r ∈ Finset.Ioc k N, farkasCoeffInt N R ws wd wdc wa r = 0)
    (hneg : farkasCoeffInt N R ws wd wdc wa 0 < 0) : False := by
  let termS : ℕ → ℚ := fun m => shadowTransform N sys.a m
  let termD : ℕ → ℚ := fun j => if hj : j ≤ N then diffD N R sys.a ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  let termDc : ℕ → ℚ := fun t => diffDc N R sys.a t
  let termA : ℕ → ℚ := fun u => if hu : u ≤ N then sys.a ⟨u, Nat.lt_succ_of_le hu⟩ else 0
  let lhs : ℚ :=
    (ws.map (fun p => (p.2 : ℚ) * termS p.1)).sum +
    (wd.map (fun p => (p.2 : ℚ) * termD p.1)).sum +
    (wdc.map (fun p => (p.2 : ℚ) * termDc p.1)).sum +
    (wa.map (fun p => (p.2 : ℚ) * termA p.1)).sum
  have hlhs_nonneg : 0 ≤ lhs := by
    have h1 := list_sum_nonneg_of_mem ws termS (fun p hp => sys.hs_nonneg p.1 (hws_bd p hp))
    have h2 := list_sum_nonneg_of_mem wd termD (fun p hp => by
      dsimp [termD]; rw [dite_eq_left (hwd_bd p hp)]; exact sys.hD_nonneg _)
    have h3 := list_sum_nonneg_of_mem wdc termDc (fun p hp => sys.hDc_nonneg p.1 (hwdc_bd p hp))
    have h4 := list_sum_nonneg_of_mem wa termA (fun p hp => by
      dsimp [termA]; rw [dite_eq_left (hwa_bd p hp)]; exact sys.ha_nonneg _)
    linarith
  have hscaled_nonneg : 0 ≤ (2 : ℚ) ^ N * lhs := mul_nonneg (by positivity) hlhs_nonneg
  have hlinS := list_sum_linear sys.a ws termS (coeffSInt N)
    (fun p _ => two_pow_mul_shadow N sys.a p.1)
  have hlinD := list_sum_linear sys.a wd termD (coeffDInt N R) (fun p hp => by
    dsimp [termD]; rw [dite_eq_left (hwd_bd p hp)]
    exact two_pow_mul_diffD N R sys.a ⟨p.1, Nat.lt_succ_of_le (hwd_bd p hp)⟩)
  have hlinDc := list_sum_linear sys.a wdc termDc (coeffDcInt N R)
    (fun p hp => two_pow_mul_diffDc N R sys.a p.1 (hwdc_bd p hp))
  have hlinA := list_sum_linear sys.a wa termA (coeffAInt N) (fun p hp => by
    dsimp [termA]; rw [dite_eq_left (hwa_bd p hp)]
    exact two_pow_mul_a N sys.a ⟨p.1, Nat.lt_succ_of_le (hwa_bd p hp)⟩)
  have hexpand : (2 : ℚ) ^ N * lhs =
      ∑ r : Fin (N + 1), (farkasCoeffInt N R ws wd wdc wa r.val : ℚ) * sys.a r := by
    dsimp [lhs]
    rw [mul_add, mul_add, mul_add, hlinS, hlinD, hlinDc, hlinA]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold farkasCoeffInt
    push_cast; ring
  have hcollapse : (∑ r : Fin (N + 1), (farkasCoeffInt N R ws wd wdc wa r.val : ℚ) * sys.a r) =
      (farkasCoeffInt N R ws wd wdc wa 0 : ℚ) := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ N⟩]
    · rw [sys.ha0, mul_one]
    · intro r _ hr
      have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))
      by_cases hle : r.val ≤ k
      · rw [sys.ha_unif r hr_pos hle, mul_zero]
      · have hgt : k < r.val := Nat.lt_of_not_le hle
        have hmem : r.val ∈ Finset.Ioc k N :=
          Finset.mem_Ioc.mpr ⟨hgt, Nat.le_of_lt_succ r.isLt⟩
        rw [hzero r.val hmem]; simp
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hneg_q : (farkasCoeffInt N R ws wd wdc wa 0 : ℚ) < 0 := by exact_mod_cast hneg
  linarith

end Oqp35Ame
