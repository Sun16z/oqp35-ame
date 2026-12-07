module

public import Oqp35Ame.ShadowLpCore
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Real-Valued Shadow LP Core (`UniformRankSystemReal` over `ℝ`)

Closes the `ℚ`-vs-`ℝ` statement gap noted in red-team review: for an arbitrary complex
density matrix `ρ`, Shor–Laflamme enumerators `a_j(ρ) = ∑_{wt(E)=j} |Tr(E ρ)|^2` lie in `ℝ≥0`,
not necessarily `ℚ`. This module lifts `UniformRankSystem` and the exact integer Farkas
refutation theorem `false_of_farkas_cert` directly to `ℝ` without changing any integer
certificate arithmetic (`farkasCoeffInt`).
-/

@[expose] public section

namespace Oqp35Ame.ShadowLpReal

open scoped BigOperators
open Oqp35Ame

/-- Real-valued Quantum MacWilliams dual enumerator `b_m = 2^{-N} ∑_r K_m(r; N, 4) a_r`. -/
noncomputable def macWilliamsReal (N : ℕ) (a : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ r : Fin (N + 1), (krawtchouk4Int N m r.val : ℝ) * a r

/-- Real-valued Rains shadow enumerator `s_m = 2^{-N} ∑_r (-1)^r K_m(r; N, 4) a_r`. -/
noncomputable def shadowTransformReal (N : ℕ) (a : Fin (N + 1) → ℝ) (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ r : Fin (N + 1), (((-1 : ℤ) ^ r.val * krawtchouk4Int N m r.val : ℤ) : ℝ) * a r

/-- Real-valued Cauchy–Schwarz rank difference `D_j = R * b_j - a_j`. -/
noncomputable def diffDReal (N R : ℕ) (a : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (R : ℝ) * macWilliamsReal N a j.val - a j

/-- Real-valued complementary purification purity difference `D_t^c`. -/
noncomputable def diffDcReal (N R : ℕ) (a : Fin (N + 1) → ℝ) (t : ℕ) : ℝ :=
  ∑ j : Fin (N + 1),
    if j.val ≤ t then
      (fastChoose (N - j.val) (t - j.val) : ℝ) * ((R : ℝ) * a j - macWilliamsReal N a j.val)
    else 0

/-- Real-valued unconditional Shor–Laflamme / Rains necessary conditions for an
arbitrary-spectrum `k`-uniform `N`-qubit density matrix of rank at most `R`. -/
structure UniformRankSystemReal (N k R : ℕ) where
  a : Fin (N + 1) → ℝ
  ha0 : a ⟨0, Nat.zero_lt_succ N⟩ = 1
  ha_unif : ∀ j : Fin (N + 1), 1 ≤ j.val → j.val ≤ k → a j = 0
  ha_nonneg : ∀ j : Fin (N + 1), 0 ≤ a j
  hs_nonneg : ∀ m : ℕ, m ≤ N → 0 ≤ shadowTransformReal N a m
  hD_nonneg : ∀ j : Fin (N + 1), 0 ≤ diffDReal N R a j
  hDc_nonneg : ∀ t : ℕ, t ≤ N → 0 ≤ diffDcReal N R a t

private lemma pow_two_ne_zero_real (N : ℕ) : ((2 : ℝ) ^ N) ≠ 0 := by positivity

private lemma two_pow_mul_macWilliamsReal (N : ℕ) (a : Fin (N + 1) → ℝ) (m : ℕ) :
    (2 : ℝ) ^ N * macWilliamsReal N a m =
      ∑ r : Fin (N + 1), (krawtchouk4Int N m r.val : ℝ) * a r := by
  unfold macWilliamsReal
  rw [mul_inv_cancel_left₀ (pow_two_ne_zero_real N)]

private lemma two_pow_mul_shadowReal (N : ℕ) (a : Fin (N + 1) → ℝ) (m : ℕ) :
    (2 : ℝ) ^ N * shadowTransformReal N a m =
      ∑ r : Fin (N + 1), (coeffSInt N m r.val : ℝ) * a r := by
  unfold shadowTransformReal coeffSInt
  rw [mul_inv_cancel_left₀ (pow_two_ne_zero_real N)]

private lemma two_pow_mul_diffDReal (N R : ℕ) (a : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    (2 : ℝ) ^ N * diffDReal N R a j =
      ∑ r : Fin (N + 1), (coeffDInt N R j.val r.val : ℝ) * a r := by
  unfold diffDReal coeffDInt
  have h1 : (2 : ℝ) ^ N * ((R : ℝ) * macWilliamsReal N a j.val - a j) =
      (R : ℝ) * ((2 : ℝ) ^ N * macWilliamsReal N a j.val) - (2 : ℝ) ^ N * a j := by ring
  rw [h1, two_pow_mul_macWilliamsReal, Finset.mul_sum]
  have h2 : (2 : ℝ) ^ N * a j =
      ∑ r : Fin (N + 1), (if r.val = j.val then (2 : ℝ) ^ N else 0) * a r := by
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

private lemma two_pow_mul_diffDcReal (N R : ℕ) (a : Fin (N + 1) → ℝ) (t : ℕ) (ht : t ≤ N) :
    (2 : ℝ) ^ N * diffDcReal N R a t =
      ∑ r : Fin (N + 1), (coeffDcInt N R t r.val : ℝ) * a r := by
  unfold diffDcReal coeffDcInt
  rw [Finset.mul_sum]
  have hsplit :
      ∑ j : Fin (N + 1), (2 : ℝ) ^ N *
        (if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) *
          ((R : ℝ) * a j - macWilliamsReal N a j.val) else 0) =
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) * (R : ℝ) * (2 : ℝ) ^ N * a j else 0) -
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) *
          ((2 : ℝ) ^ N * macWilliamsReal N a j.val) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hswap :
      (∑ j : Fin (N + 1),
        if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) *
          ((2 : ℝ) ^ N * macWilliamsReal N a j.val) else 0) =
      ∑ r : Fin (N + 1),
        ((∑ j ∈ Finset.range (t + 1),
          (fastChoose (N - j) (t - j) : ℤ) * krawtchouk4Int N j r.val : ℤ) : ℝ) * a r := by
    have hfin : ∀ r : Fin (N + 1),
        ((∑ j ∈ Finset.range (t + 1),
          (fastChoose (N - j) (t - j) : ℤ) * krawtchouk4Int N j r.val : ℤ) : ℝ) =
        ∑ j : Fin (N + 1),
          if j.val ≤ t then (fastChoose (N - j.val) (t - j.val) : ℝ) * (krawtchouk4Int N j.val r.val : ℝ) else 0 := by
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
    · rw [two_pow_mul_macWilliamsReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  split_ifs <;> ring

private lemma two_pow_mul_a_real (N : ℕ) (a : Fin (N + 1) → ℝ) (u : Fin (N + 1)) :
    (2 : ℝ) ^ N * a u = ∑ r : Fin (N + 1), (coeffAInt N u.val r.val : ℝ) * a r := by
  unfold coeffAInt
  rw [Finset.sum_eq_single u]
  · simp
  · intro r _ hr
    have hne : r.val ≠ u.val := fun h => hr (Fin.ext h)
    simp [hne]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma list_sum_linear_real {N : ℕ} (a : Fin (N + 1) → ℝ)
    (l : List (ℕ × ℕ)) (term : ℕ → ℝ) (coeff : ℕ → ℕ → ℤ)
    (hvalid : ∀ p ∈ l, (2 : ℝ) ^ N * term p.1 = ∑ r : Fin (N + 1), (coeff p.1 r.val : ℝ) * a r) :
    (2 : ℝ) ^ N * (l.map (fun p => (p.2 : ℝ) * term p.1)).sum =
      ∑ r : Fin (N + 1), ((l.map (fun p => (p.2 : ℤ) * coeff p.1 r.val)).sum : ℝ) * a r := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hhd := hvalid hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hvalid p (List.mem_cons_of_mem hd hp))
    have hstep : (2 : ℝ) ^ N * ((hd.2 : ℝ) * term hd.1) =
        (hd.2 : ℝ) * ((2 : ℝ) ^ N * term hd.1) := by ring
    rw [hstep, hhd, Finset.mul_sum, htl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring

private lemma list_sum_nonneg_of_mem_real (l : List (ℕ × ℕ)) (term : ℕ → ℝ)
    (hnonneg : ∀ p ∈ l, 0 ≤ term p.1) :
    0 ≤ (l.map (fun p => (p.2 : ℝ) * term p.1)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ (hd.2 : ℝ) * term hd.1 :=
      mul_nonneg (Nat.cast_nonneg hd.2) (hnonneg hd (List.mem_cons_self ..))
    have h2 : 0 ≤ (tl.map (fun p => (p.2 : ℝ) * term p.1)).sum :=
      ih (fun p hp => hnonneg p (List.mem_cons_of_mem hd hp))
    linarith

/-- Real-valued universal pure-kernel Farkas refutation theorem:
any verified integer certificate `(ws, wd, wdc, wa)` directly refutes `UniformRankSystemReal N k R`
for arbitrary real-valued Shor–Laflamme enumerators `a : Fin (N + 1) → ℝ`. -/
theorem false_of_farkas_cert_real {N k R : ℕ} (sys : UniformRankSystemReal N k R)
    (ws wd wdc wa : List (ℕ × ℕ))
    (hws_bd : ∀ p ∈ ws, p.1 ≤ N)
    (hwd_bd : ∀ p ∈ wd, p.1 ≤ N)
    (hwdc_bd : ∀ p ∈ wdc, p.1 ≤ N)
    (hwa_bd : ∀ p ∈ wa, p.1 ≤ N)
    (hzero : ∀ r ∈ Finset.Ioc k N, farkasCoeffInt N R ws wd wdc wa r = 0)
    (hneg : farkasCoeffInt N R ws wd wdc wa 0 < 0) : False := by
  let termS : ℕ → ℝ := fun m => shadowTransformReal N sys.a m
  let termD : ℕ → ℝ := fun j => if hj : j ≤ N then diffDReal N R sys.a ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  let termDc : ℕ → ℝ := fun t => diffDcReal N R sys.a t
  let termA : ℕ → ℝ := fun u => if hu : u ≤ N then sys.a ⟨u, Nat.lt_succ_of_le hu⟩ else 0
  let lhs : ℝ :=
    (ws.map (fun p => (p.2 : ℝ) * termS p.1)).sum +
    (wd.map (fun p => (p.2 : ℝ) * termD p.1)).sum +
    (wdc.map (fun p => (p.2 : ℝ) * termDc p.1)).sum +
    (wa.map (fun p => (p.2 : ℝ) * termA p.1)).sum
  have hlhs_nonneg : 0 ≤ lhs := by
    have h1 := list_sum_nonneg_of_mem_real ws termS (fun p hp => sys.hs_nonneg p.1 (hws_bd p hp))
    have h2 := list_sum_nonneg_of_mem_real wd termD (fun p hp => by
      dsimp [termD]; rw [dite_eq_left (hwd_bd p hp)]; exact sys.hD_nonneg _)
    have h3 := list_sum_nonneg_of_mem_real wdc termDc (fun p hp => sys.hDc_nonneg p.1 (hwdc_bd p hp))
    have h4 := list_sum_nonneg_of_mem_real wa termA (fun p hp => by
      dsimp [termA]; rw [dite_eq_left (hwa_bd p hp)]; exact sys.ha_nonneg _)
    linarith
  have hscaled_nonneg : 0 ≤ (2 : ℝ) ^ N * lhs := mul_nonneg (by positivity) hlhs_nonneg
  have hlinS := list_sum_linear_real sys.a ws termS (coeffSInt N)
    (fun p _ => two_pow_mul_shadowReal N sys.a p.1)
  have hlinD := list_sum_linear_real sys.a wd termD (coeffDInt N R) (fun p hp => by
    dsimp [termD]; rw [dite_eq_left (hwd_bd p hp)]
    exact two_pow_mul_diffDReal N R sys.a ⟨p.1, Nat.lt_succ_of_le (hwd_bd p hp)⟩)
  have hlinDc := list_sum_linear_real sys.a wdc termDc (coeffDcInt N R)
    (fun p hp => two_pow_mul_diffDcReal N R sys.a p.1 (hwdc_bd p hp))
  have hlinA := list_sum_linear_real sys.a wa termA (coeffAInt N) (fun p hp => by
    dsimp [termA]; rw [dite_eq_left (hwa_bd p hp)]
    exact two_pow_mul_a_real N sys.a ⟨p.1, Nat.lt_succ_of_le (hwa_bd p hp)⟩)
  have hexpand : (2 : ℝ) ^ N * lhs =
      ∑ r : Fin (N + 1), (farkasCoeffInt N R ws wd wdc wa r.val : ℝ) * sys.a r := by
    dsimp [lhs]
    rw [mul_add, mul_add, mul_add, hlinS, hlinD, hlinDc, hlinA]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold farkasCoeffInt
    push_cast; ring
  have hcollapse : (∑ r : Fin (N + 1), (farkasCoeffInt N R ws wd wdc wa r.val : ℝ) * sys.a r) =
      (farkasCoeffInt N R ws wd wdc wa 0 : ℝ) := by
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
  have hneg_r : (farkasCoeffInt N R ws wd wdc wa 0 : ℝ) < 0 := by exact_mod_cast hneg
  linarith

/-- Real-valued unconditional proof that `μ_9 ≥ 4` (`UniformRankSystemReal 9 4 3 → False`). -/
theorem rank_lower_bound_N9_excludes_R3_real (sys : UniformRankSystemReal 9 4 3) : False :=
  false_of_farkas_cert_real sys
    [(0, 3456), (1, 1152), (2, 576)]
    [(1, 128), (2, 160)]
    [(7, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_11 ≥ 2` (`UniformRankSystemReal 11 5 1 → False`). -/
theorem rank_lower_bound_N11_excludes_R1_real (sys : UniformRankSystemReal 11 5 1) : False :=
  false_of_farkas_cert_real sys
    [(3, 560), (2, 112)]
    [(6, 18), (3, 560), (2, 364), (1, 2016)]
    [(6, 37)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_13 ≥ 9` (`UniformRankSystemReal 13 6 8 → False`). -/
theorem rank_lower_bound_N13_excludes_R8_real (sys : UniformRankSystemReal 13 6 8) : False :=
  false_of_farkas_cert_real sys
    [(0, 292864), (1, 133120), (2, 39936), (3, 13312)]
    [(1, 8192), (2, 3584), (3, 1536)]
    [(10, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_15 ≥ 8` (`UniformRankSystemReal 15 7 7 → False`). -/
theorem rank_lower_bound_N15_excludes_R7_real (sys : UniformRankSystemReal 15 7 7) : False :=
  false_of_farkas_cert_real sys
    [(4, 96096), (3, 69888), (2, 401856), (0, 305760)]
    [(4, 21568), (3, 51648), (2, 162240), (1, 180544)]
    [(11, 7)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_17 ≥ 23` (`UniformRankSystemReal 17 8 22 → False`). -/
theorem rank_lower_bound_N17_excludes_R22_real (sys : UniformRankSystemReal 17 8 22) : False :=
  false_of_farkas_cert_real sys
    [(0, 134041600), (1, 53616640), (2, 20106240), (3, 5361664), (4, 1340416)]
    [(1, 1003520), (2, 645120), (3, 207872), (4, 58368)]
    [(13, 5)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_19 ≥ 19` (`UniformRankSystemReal 19 9 18 → False`). -/
theorem rank_lower_bound_N19_excludes_R18_real (sys : UniformRankSystemReal 19 9 18) : False :=
  false_of_farkas_cert_real sys
    [(1, 4935168), (2, 2310912), (3, 1997568), (4, 499392), (5, 283968)]
    [(1, 1135872), (2, 681088), (3, 323712), (4, 88608), (5, 25056)]
    [(14, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_21 ≥ 56` (`UniformRankSystemReal 21 10 55 → False`). -/
theorem rank_lower_bound_N21_excludes_R55_real (sys : UniformRankSystemReal 21 10 55) : False :=
  false_of_farkas_cert_real sys
    [(0, 16044779520), (1, 6585272320), (2, 2364876800), (3, 764037120), (4, 181913600), (5, 36382720)]
    [(1, 50274304), (2, 29106176), (3, 11698176), (4, 3063808), (5, 647168)]
    [(16, 7)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_23 ≥ 48` (`UniformRankSystemReal 23 11 47 → False`). -/
theorem rank_lower_bound_N23_excludes_R47_real (sys : UniformRankSystemReal 23 11 47) : False :=
  false_of_farkas_cert_real sys
    [(1, 8730996736), (2, 10164826112), (3, 4850147328), (4, 2728665088), (5, 705941504), (6, 267014144)]
    [(1, 1749794816), (2, 1182146560), (3, 508035072), (4, 182730752), (5, 43958272), (6, 9428992)]
    [(17, 51)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_25 ≥ 140` (`UniformRankSystemReal 25 12 139 → False`). -/
theorem rank_lower_bound_N25_excludes_R139_real (sys : UniformRankSystemReal 25 12 139) : False :=
  false_of_farkas_cert_real sys
    [(0, 1814954803200), (1, 731023462400), (2, 270982835200), (3, 88226969600), (4, 25207705600), (5, 5401651200), (6, 900275200)]
    [(1, 2125426688), (2, 1296655360), (3, 521185280), (4, 165867520), (5, 37386240), (6, 6403072)]
    [(19, 9)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_27 ≥ 120` (`UniformRankSystemReal 27 13 119 → False`). -/
theorem rank_lower_bound_N27_excludes_R119_real (sys : UniformRankSystemReal 27 13 119) : False :=
  false_of_farkas_cert_real sys
    [(1, 174870242426880), (2, 131299430563840), (3, 81227279400960), (4, 34203555921920), (5, 14292587724800), (6, 3507171655680), (7, 964348887040)]
    [(1, 11588394188800), (2, 7473128734720), (3, 3397043257344), (4, 1203801882624), (5, 361628647424), (6, 77539344384), (7, 13548929024)]
    [(20, 9553)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_29 ≥ 399` (`UniformRankSystemReal 29 14 398 → False`). -/
theorem rank_lower_bound_N29_excludes_R398_real (sys : UniformRankSystemReal 29 14 398) : False :=
  false_of_farkas_cert_real sys
    [(6, 678505611264), (5, 2714022445056), (4, 16284134670336), (3, 46138381565952), (2, 180482492596224), (1, 398961299423232), (0, 1335299042967552)]
    [(7, 849477632), (6, 4194893824), (5, 23062118400), (4, 71712636928), (3, 241100128256), (2, 492507365376), (1, 1080012570624)]
    [(22, 89)]
    [(29, 1325206272)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_31 ≥ 300` (`UniformRankSystemReal 31 15 299 → False`). -/
theorem rank_lower_bound_N31_excludes_R299_real (sys : UniformRankSystemReal 31 15 299) : False :=
  false_of_farkas_cert_real sys
    [(1, 17513602181038080), (2, 15117553378197504), (3, 8488161454915584), (4, 4125169209507840), (5, 1554348953763840), (6, 538653330309120), (7, 122579369263104), (8, 26616854544384)]
    [(1, 584858643333120), (2, 381229577404416), (3, 172874379165696), (4, 64592269148160), (5, 20021222440960), (6, 5264299130880), (7, 1019717222400), (8, 150637248512)]
    [(23, 14003)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Real-valued unconditional proof that `μ_33 ≥ 859` (`UniformRankSystemReal 33 16 858 → False`). -/
theorem rank_lower_bound_N33_excludes_R858_real (sys : UniformRankSystemReal 33 16 858) : False :=
  false_of_farkas_cert_real sys
    [(0, 170193589034287104), (1, 68134214125486080), (2, 25514843727200256), (3, 8800669324541952), (4, 2756123592228864), (5, 757046823616512), (6, 177432849285120), (7, 31543617650688), (8, 3942952206336)]
    [(1, 31323032911872), (2, 19218445369344), (3, 8221228793856), (4, 2872938332160), (5, 835535241216), (6, 201783508992), (7, 36392665088), (8, 4581228544)]
    [(25, 109)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Oqp35Ame.ShadowLpReal
