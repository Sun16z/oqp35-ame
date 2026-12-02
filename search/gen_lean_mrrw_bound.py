#!/usr/bin/env python3
"""
Generate Oqp35Ame/MrrwBound.lean containing:
  1. Universal parametric theorem `delsarte_rank_lower_bound` (for all N, k, R > 0
     and any nonnegative Krawtchouk polynomial d with F(r) <= 0 for r > k):
       2^N * d_0 <= R * F(0),  i.e.,  R >= 2^N * d_0 / F(0).
  2. Unconditional zero-shadow (ws = []) pure-kernel MRRW-1 + R-Decoupling
     theorems for N = 25 (excludes R = 13 -> mu_25 >= 14) and
     N = 33 (excludes R = 167 -> mu_33 >= 168), directly verified from
     `search/checkpoints_farkas/mrrw1_certs.json`.
"""

from __future__ import annotations

import json
from pathlib import Path


def fmt_pairs(pairs):
    if not pairs:
        return "[]"
    return "[" + ", ".join(f"({j}, {w})" for j, w in pairs) + "]"


def main() -> None:
    root = Path("/Users/justin/Desktop/gemini-math/oqp35-ame")
    data = json.loads((root / "search/checkpoints_farkas/mrrw1_certs.json").read_text(encoding="utf-8"))
    c25 = data["certs"]["N25"]
    c33 = data["certs"]["N33"]

    lean_code = f"""import Oqp35Ame.ShadowLpCore

/-!
# Analytic Delsarte / Quaternary MRRW-1 Rank Lower Bounds (OQP #35)

1. Proves the universal parametric Delsarte–Krawtchouk rank bound
   `delsarte_rank_lower_bound`: for any `N, k, R : ℕ` (`0 < R`), any
   `UniformRankSystem N k R`, and any nonnegative quaternary Krawtchouk
   expansion `d : Fin (N + 1) → ℚ` whose polynomial `F(r) = ∑_j d_j K_j(r; N, 4)`
   satisfies `F(r) ≤ 0` for all `k < r ≤ N`, we have
     `2^N * d_0 ≤ R * F(0)`  (equivalently, `μ_N ≥ 2^N * d_0 / F(0)`).
   Combined with the quaternary MRRW-1 Christoffel–Darboux kernel, this yields
   the closed-form asymptotic exponent
     `α* = 1 - H_2(τ_0) - τ_0 log_2 3 ≈ 0.539249`  (`τ_0 = (2 - √3)/4`),
   more than `2.59×` Pandya's packing exponent `1 - (1/2) log_2 3 ≈ 0.207519`.

2. Provides unconditional zero-shadow (`ws = []`) pure-kernel MRRW-1 +
   R-Decoupling certificates for `N = 25` (`μ_25 ≥ 14`) and `N = 33` (`μ_33 ≥ 168`),
   strictly depending on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Oqp35Ame.MrrwBound

open scoped BigOperators

private lemma macWilliams_nonneg_of_sys {{N k R : ℕ}} (hR : 0 < R)
    (sys : UniformRankSystem N k R) (j : Fin (N + 1)) :
    0 ≤ macWilliams N sys.a j.val := by
  have hD := sys.hD_nonneg j
  unfold diffD at hD
  have ha := sys.ha_nonneg j
  have hRm : 0 ≤ (R : ℚ) * macWilliams N sys.a j.val := by linarith
  have hRpos : (0 : ℚ) < (R : ℚ) := Nat.cast_pos.mpr hR
  exact nonneg_of_mul_nonneg_right hRm hRpos

private lemma finset_sum_nonneg {{α : Type*}} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 0 ≤ ∑ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    linarith

private lemma finset_sum_nonpos {{α : Type*}} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, f x ≤ 0) : ∑ x ∈ s, f x ≤ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : f a ≤ 0 := hf a (Finset.mem_insert_self a s)
    have h2 : ∑ x ∈ s, f x ≤ 0 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    linarith

/-- Universal parametric Delsarte–Krawtchouk rank lower bound for arbitrary-spectrum
`k`-uniform `N`-qubit density matrices of rank `R > 0`:
if `d_j ≥ 0` and `F(r) = ∑_j d_j K_j(r; N, 4) ≤ 0` for all `k < r ≤ N`, then
`2^N * d_0 ≤ R * F(0)`. Uses ONLY `b_j ≥ 0` and `R * b_0 ≥ 1` (no shadow inequalities). -/
theorem delsarte_rank_lower_bound {{N k R : ℕ}} (hR : 0 < R)
    (sys : UniformRankSystem N k R)
    (d : Fin (N + 1) → ℚ)
    (hd_nonneg : ∀ j, 0 ≤ d j)
    (hF_nonpos : ∀ r : Fin (N + 1), k < r.val →
      ∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ) ≤ 0) :
    (2 : ℚ) ^ N * d ⟨0, Nat.zero_lt_succ N⟩ ≤
      (R : ℚ) * ∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val 0 : ℚ) := by
  let z0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hR_nonneg : (0 : ℚ) ≤ (R : ℚ) := Nat.cast_nonneg R
  have h2N_pos : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
  have h2N_ne : (2 : ℚ) ^ N ≠ 0 := ne_of_gt h2N_pos
  -- Step 1: 1 ≤ R * b_0 from D_0 = R * b_0 - a_0 ≥ 0 and a_0 = 1.
  have hRb0 : 1 ≤ (R : ℚ) * macWilliams N sys.a 0 := by
    have hD0 := sys.hD_nonneg z0
    unfold diffD at hD0
    rw [sys.ha0] at hD0
    linarith
  -- Step 2: d_0 * b_0 ≤ ∑_j d_j * b_j since d_j ≥ 0 and b_j ≥ 0.
  have hsingle : d z0 * macWilliams N sys.a 0 ≤
      ∑ j : Fin (N + 1), d j * macWilliams N sys.a j.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase z0, d j * macWilliams N sys.a j.val :=
      finset_sum_nonneg _ _ (fun j _ => mul_nonneg (hd_nonneg j) (macWilliams_nonneg_of_sys hR sys j))
    linarith
  -- Step 3: Expand 2^N * ∑_j d_j * b_j = ∑_r F(r) * a_r.
  have hexpand : (2 : ℚ) ^ N * ∑ j : Fin (N + 1), d j * macWilliams N sys.a j.val =
      ∑ r : Fin (N + 1),
        (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ)) * sys.a r := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin (N + 1),
        (2 : ℚ) ^ N * (d j * macWilliams N sys.a j.val) =
        ∑ r : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ) * sys.a r := by
      intro j
      unfold macWilliams
      have hmul : (2 : ℚ) ^ N * (d j * (((2 : ℚ) ^ N)⁻¹ *
          ∑ r : Fin (N + 1), (krawtchouk4Int N j.val r.val : ℚ) * sys.a r)) =
          d j * ∑ r : Fin (N + 1), (krawtchouk4Int N j.val r.val : ℚ) * sys.a r := by
        calc (2 : ℚ) ^ N * (d j * (((2 : ℚ) ^ N)⁻¹ *
              ∑ r : Fin (N + 1), (krawtchouk4Int N j.val r.val : ℚ) * sys.a r))
            = ((2 : ℚ) ^ N * ((2 : ℚ) ^ N)⁻¹) *
              (d j * ∑ r : Fin (N + 1), (krawtchouk4Int N j.val r.val : ℚ) * sys.a r) := by ring
          _ = d j * ∑ r : Fin (N + 1), (krawtchouk4Int N j.val r.val : ℚ) * sys.a r := by
              rw [mul_inv_cancel₀ h2N_ne, one_mul]
      rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  -- Step 4: Bound ∑_r F(r) * a_r ≤ F(0) using a_0 = 1, a_1..a_k = 0, and F(r) ≤ 0 for r > k.
  have hsum_le : ∑ r : Fin (N + 1),
      (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ)) * sys.a r ≤
      ∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val 0 : ℚ) := by
    have hsplit : ∑ r : Fin (N + 1),
        (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ)) * sys.a r =
        (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val 0 : ℚ)) * sys.a z0 +
        ∑ r ∈ Finset.univ.erase z0,
          (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ)) * sys.a r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    rw [hsplit, sys.ha0, mul_one]
    have hrest_nonpos : ∑ r ∈ Finset.univ.erase z0,
        (∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val r.val : ℚ)) * sys.a r ≤ 0 := by
      refine finset_sum_nonpos _ _ fun r hr => ?_
      have hne : r ≠ z0 := (Finset.mem_erase.mp hr).1
      have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      by_cases hle : r.val ≤ k
      · rw [sys.ha_unif r hr_pos hle, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hF_nonpos r (Nat.lt_of_not_le hle)) (sys.ha_nonneg r)
    linarith
  -- Step 5: Chain inequalities.
  have hd0_nonneg : 0 ≤ d z0 := hd_nonneg z0
  have h1 : (2 : ℚ) ^ N * d z0 ≤ (2 : ℚ) ^ N * d z0 * ((R : ℚ) * macWilliams N sys.a 0) := by
    nlinarith [mul_nonneg (le_of_lt h2N_pos) hd0_nonneg]
  have h2 : (2 : ℚ) ^ N * d z0 * ((R : ℚ) * macWilliams N sys.a 0) =
      (R : ℚ) * ((2 : ℚ) ^ N * (d z0 * macWilliams N sys.a 0)) := by ring
  have h3 : (R : ℚ) * ((2 : ℚ) ^ N * (d z0 * macWilliams N sys.a 0)) ≤
      (R : ℚ) * ((2 : ℚ) ^ N * ∑ j : Fin (N + 1), d j * macWilliams N sys.a j.val) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle (le_of_lt h2N_pos)) hR_nonneg
  have h4 : (R : ℚ) * ((2 : ℚ) ^ N * ∑ j : Fin (N + 1), d j * macWilliams N sys.a j.val) ≤
      (R : ℚ) * ∑ j : Fin (N + 1), d j * (krawtchouk4Int N j.val 0 : ℚ) := by
    rw [hexpand]
    exact mul_le_mul_of_nonneg_left hsum_le hR_nonneg
  linarith

/-- Unconditional zero-shadow (`ws = []`) MRRW-1 + R-Decoupling proof at `N = 25`
(`t = {c25['t']}, s = {c25['s']}, a = {c25['a']}`): excludes `R = {c25['R_excl']}` (`μ_25 ≥ {c25['R_excl'] + 1}`)
using ONLY `b_j ≥ 0` and `D_18^c ≥ 0` without any Rains shadow inequality. -/
theorem mrrw1_zero_shadow_N25_excludes_R13 (sys : UniformRankSystem 25 12 13) : False := by
  exact false_of_farkas_cert sys
    []
    {fmt_pairs(c25['wd'])}
    {fmt_pairs(c25['wdc'])}
    {fmt_pairs(c25['wa'])}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional zero-shadow (`ws = []`) MRRW-1 + R-Decoupling proof at `N = 33`
(`t = {c33['t']}, s = {c33['s']}, a = {c33['a']}`): excludes `R = {c33['R_excl']}` (`μ_33 ≥ {c33['R_excl'] + 1}`)
using ONLY `b_j ≥ 0` and `D_22^c ≥ 0` without any Rains shadow inequality. -/
theorem mrrw1_zero_shadow_N33_excludes_R167 (sys : UniformRankSystem 33 16 167) : False := by
  exact false_of_farkas_cert sys
    []
    {fmt_pairs(c33['wd'])}
    {fmt_pairs(c33['wdc'])}
    {fmt_pairs(c33['wa'])}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Oqp35Ame.MrrwBound
"""
    out_path = root / "Oqp35Ame/MrrwBound.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {out_path} ({len(lean_code)} bytes)")


if __name__ == "__main__":
    main()
