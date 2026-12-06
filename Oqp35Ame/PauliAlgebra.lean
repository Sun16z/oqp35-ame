module

public import Oqp35Ame.ShadowLpCore
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# N-Qubit Pauli Algebra & Combinatorial Krawtchouk Identity (Route B Foundation)

Establishes the exact finite-dimensional `N`-qubit Pauli operator basis `{I, X, Y, Z}^{⊗ N}`
on `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ` and proves:
  1. Hermiticity, involution (`P^2 = I`), and trace orthogonality (`Tr(P Q) = 2^N δ_{P,Q}`).
  2. Pauli basis expansion `M = 2^{-N} ∑_Q Tr(Q M) Q`.
  3. Conjugation sign `P Q P = pauliSymp P Q • Q` and `Y^{⊗ N} Qᵀ Y^{⊗ N} = (-1)^{wt(Q)} Q`.
  4. Exact combinatorial Krawtchouk identity:
       `∑_{wt(P) = m} pauliSymp P Q = krawtchouk4Int N m (wt Q)`.
-/

@[expose] public section

namespace Oqp35Ame.PauliAlgebra

open scoped BigOperators Matrix
open Oqp35Ame

/-- Computational-basis configuration of `N` qubits. -/
abbrev QubitCfg (N : ℕ) := Fin N → Fin 2

/-- Label of an `N`-qubit Pauli operator (`0 = I`, `1 = X`, `2 = Y`, `3 = Z`). -/
abbrev PauliOp (N : ℕ) := Fin N → Fin 4

/-- Single-qubit Pauli matrix (`0 = I`, `1 = X`, `2 = Y`, `3 = Z`). -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Single-qubit Pauli commutation sign: `+1` if `p` and `q` commute, `-1` if they anticommute. -/
def pauliSymp1 (p q : Fin 4) : ℤ :=
  if p = 0 ∨ q = 0 ∨ p = q then 1 else -1

/-- `N`-qubit tensor-product Pauli operator `P_0 ⊗ ⋯ ⊗ P_{N-1}`. -/
def pauliN {N : ℕ} (P : PauliOp N) : Matrix (QubitCfg N) (QubitCfg N) ℂ :=
  fun x y => ∏ i : Fin N, pauli1 (P i) (x i) (y i)

/-- Support of an `N`-qubit Pauli operator (non-identity coordinates). -/
def pauliSupp {N : ℕ} (P : PauliOp N) : Finset (Fin N) :=
  Finset.univ.filter fun i => P i ≠ 0

/-- Hamming weight of an `N`-qubit Pauli operator. -/
def pauliWeight {N : ℕ} (P : PauliOp N) : ℕ :=
  (pauliSupp P).card

/-- `N`-qubit Pauli commutation sign `∏_i pauliSymp1 (P i) (Q i) ∈ {+1, -1}`. -/
def pauliSymp {N : ℕ} (P Q : PauliOp N) : ℤ :=
  ∏ i : Fin N, pauliSymp1 (P i) (Q i)

-- ---------------------------------------------------------------------------
-- 1-qubit Pauli identities
-- ---------------------------------------------------------------------------

lemma pauli1_conjTranspose (p : Fin 4) : (pauli1 p)ᴴ = pauli1 p := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.conjTranspose]

lemma pauli1_mul_self (p : Fin 4) : pauli1 p * pauli1 p = 1 := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli1_trace_mul (p q : Fin 4) :
    (pauli1 p * pauli1 q).trace = if p = q then (2 : ℂ) else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

lemma pauli1_conj_pauli1 (p q : Fin 4) :
    pauli1 p * pauli1 q * pauli1 p = (pauliSymp1 p q : ℂ) • pauli1 q := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliSymp1, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli1_Y_transpose_Y (q : Fin 4) :
    pauli1 2 * (pauli1 q)ᵀ * pauli1 2 = (if q = 0 then (1 : ℂ) else -1) • pauli1 q := by
  fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Matrix.transpose, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]

lemma pauli1_completeness (a b c d : Fin 2) :
    ∑ p : Fin 4, pauli1 p a b * pauli1 p c d = if a = d ∧ b = c then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauli1, Fin.sum_univ_four] <;> norm_num

lemma sum_pauli1_symp_nonzero (q : Fin 4) :
    ∑ p ∈ (Finset.univ : Finset (Fin 4)).filter (· ≠ 0), pauliSymp1 p q =
      if q = 0 then (3 : ℤ) else -1 := by
  fin_cases q <;> decide

-- ---------------------------------------------------------------------------
-- N-qubit Pauli matrix identities
-- ---------------------------------------------------------------------------

/-- Product of two tensor-product matrices equals the tensor product of entrywise products. -/
lemma pauliN_mul {N : ℕ} (P Q : PauliOp N) (x y : QubitCfg N) :
    (pauliN P * pauliN Q) x y = ∏ i : Fin N, (pauli1 (P i) * pauli1 (Q i)) (x i) (y i) := by
  simp only [Matrix.mul_apply, pauliN]
  have h : (∑ z : QubitCfg N, (∏ i : Fin N, pauli1 (P i) (x i) (z i)) *
      (∏ i : Fin N, pauli1 (Q i) (z i) (y i))) =
      ∑ z : QubitCfg N, ∏ i : Fin N, (pauli1 (P i) (x i) (z i) * pauli1 (Q i) (z i) (y i)) := by
    refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [h]
  exact (Fintype.prod_sum (fun i j => pauli1 (P i) (x i) j * pauli1 (Q i) j (y i))).symm

lemma pauliN_conjTranspose {N : ℕ} (P : PauliOp N) : (pauliN P)ᴴ = pauliN P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliN]
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1_conjTranspose (P i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

lemma pauliN_mul_self {N : ℕ} (P : PauliOp N) : pauliN P * pauliN P = 1 := by
  ext x y
  rw [pauliN_mul]
  have h1 : ∀ i : Fin N, (pauli1 (P i) * pauli1 (P i)) (x i) (y i) = (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i) (y i) := by
    intro i; rw [pauli1_mul_self]
  simp_rw [h1, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma pauliN_trace_mul {N : ℕ} (P Q : PauliOp N) :
    (pauliN P * pauliN Q).trace = if P = Q then (2 : ℂ) ^ N else 0 := by
  simp only [Matrix.trace, Matrix.diag]
  have h1 : (∑ x : QubitCfg N, (pauliN P * pauliN Q) x x) =
      ∏ i : Fin N, (pauli1 (P i) * pauli1 (Q i)).trace := by
    simp_rw [pauliN_mul]
    exact (Fintype.prod_sum (fun i b => (pauli1 (P i) * pauli1 (Q i)) b b)).symm
  rw [h1]
  simp_rw [pauli1_trace_mul]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · have hex : ∃ i : Fin N, P i ≠ Q i := by
      by_contra hall; push Not at hall; exact hPQ (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    simp only [hPQ, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma pauliN_conj_pauliN {N : ℕ} (P Q : PauliOp N) :
    pauliN P * pauliN Q * pauliN P = (pauliSymp P Q : ℂ) • pauliN Q := by
  ext x y
  have h1 : ((pauliN P * pauliN Q) * pauliN P) x y =
      ∑ z : QubitCfg N, ∏ i : Fin N, ((pauli1 (P i) * pauli1 (Q i)) (x i) (z i) * pauli1 (P i) (z i) (y i)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pauliN_mul, pauliN, ← Finset.prod_mul_distrib]
  rw [h1]
  have hps : (∑ z : QubitCfg N, ∏ i : Fin N,
      ((pauli1 (P i) * pauli1 (Q i)) (x i) (z i) * pauli1 (P i) (z i) (y i))) =
      ∏ i : Fin N, ∑ b : Fin 2, ((pauli1 (P i) * pauli1 (Q i)) (x i) b * pauli1 (P i) b (y i)) :=
    (Fintype.prod_sum (fun i b => (pauli1 (P i) * pauli1 (Q i)) (x i) b * pauli1 (P i) b (y i))).symm
  rw [hps]
  have h2 : ∀ i : Fin N,
      (∑ b : Fin 2, (pauli1 (P i) * pauli1 (Q i)) (x i) b * pauli1 (P i) b (y i)) =
      (pauliSymp1 (P i) (Q i) : ℂ) * pauli1 (Q i) (x i) (y i) := by
    intro i
    have hc := congrFun (congrFun (pauli1_conj_pauli1 (P i) (Q i)) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hc
  simp_rw [h2, Finset.prod_mul_distrib]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliN, pauliSymp, Int.cast_prod]

lemma pauliN_Y_transpose_Y {N : ℕ} (Q : PauliOp N) :
    pauliN (fun _ : Fin N => (2 : Fin 4)) * (pauliN Q)ᵀ * pauliN (fun _ : Fin N => (2 : Fin 4)) =
      (((-1 : ℤ) ^ pauliWeight Q : ℤ) : ℂ) • pauliN Q := by
  let Y : Matrix (QubitCfg N) (QubitCfg N) ℂ := pauliN (fun _ : Fin N => (2 : Fin 4))
  change Y * (pauliN Q)ᵀ * Y = _
  ext x y
  have hmul : ∀ u v : QubitCfg N,
      (Y * (pauliN Q)ᵀ) u v =
      ∏ i : Fin N, (pauli1 2 * (pauli1 (Q i))ᵀ) (u i) (v i) := by
    intro u v
    rw [Matrix.mul_apply]
    have hs : (∑ z : QubitCfg N, Y u z * (pauliN Q)ᵀ z v) =
        ∑ z : QubitCfg N, ∏ i : Fin N, (pauli1 2 (u i) (z i) * (pauli1 (Q i))ᵀ (z i) (v i)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Y, pauliN, Matrix.transpose_apply]
      exact (Finset.prod_mul_distrib).symm
    rw [hs]
    exact (Fintype.prod_sum (fun i b => pauli1 2 (u i) b * (pauli1 (Q i))ᵀ b (v i))).symm
  have h1 : ((Y * (pauliN Q)ᵀ) * Y) x y =
      ∑ z : QubitCfg N, ∏ i : Fin N, ((pauli1 2 * (pauli1 (Q i))ᵀ) (x i) (z i) * pauli1 2 (z i) (y i)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hmul x z]
    simp only [Y, pauliN]
    exact (Finset.prod_mul_distrib).symm
  rw [h1]
  have hps : (∑ z : QubitCfg N, ∏ i : Fin N,
      ((pauli1 2 * (pauli1 (Q i))ᵀ) (x i) (z i) * pauli1 2 (z i) (y i))) =
      ∏ i : Fin N, ∑ b : Fin 2, ((pauli1 2 * (pauli1 (Q i))ᵀ) (x i) b * pauli1 2 b (y i)) :=
    (Fintype.prod_sum (fun i b => (pauli1 2 * (pauli1 (Q i))ᵀ) (x i) b * pauli1 2 b (y i))).symm
  rw [hps]
  have h2 : ∀ i : Fin N,
      (∑ b : Fin 2, (pauli1 2 * (pauli1 (Q i))ᵀ) (x i) b * pauli1 2 b (y i)) =
      (if Q i = 0 then (1 : ℂ) else -1) * pauli1 (Q i) (x i) (y i) := by
    intro i
    have hc := congrFun (congrFun (pauli1_Y_transpose_Y (Q i)) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hc
  simp_rw [h2, Finset.prod_mul_distrib]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliN]
  congr 1
  have hprod : (∏ i : Fin N, (if Q i = 0 then (1 : ℂ) else -1)) =
      ∏ i ∈ pauliSupp Q, (-1 : ℂ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => Q i ≠ 0)]
    have hA : (∏ i ∈ Finset.univ.filter (fun i : Fin N => Q i ≠ 0),
        (if Q i = 0 then (1 : ℂ) else -1)) = ∏ i ∈ pauliSupp Q, (-1 : ℂ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : Q i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp [hne]
    have hB : (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ Q i ≠ 0),
        (if Q i = 0 then (1 : ℂ) else -1)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have heq : Q i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [heq]
    rw [hA, hB, mul_one]
  rw [hprod, Finset.prod_const]
  simp [pauliWeight]

/-- Exact `N`-qubit Pauli completeness: `∑_P P_{a,b} P_{c,d} = 2^N` iff `a = d ∧ b = c`. -/
lemma pauliN_completeness {N : ℕ} (a b c d : QubitCfg N) :
    ∑ P : PauliOp N, pauliN P a b * pauliN P c d =
      if a = d ∧ b = c then (2 : ℂ) ^ N else 0 := by
  have h1 : (∑ P : PauliOp N, pauliN P a b * pauliN P c d) =
      ∏ i : Fin N, ∑ p : Fin 4, pauli1 p (a i) (b i) * pauli1 p (c i) (d i) := by
    simp only [pauliN]
    have hs : (∑ P : PauliOp N, (∏ i : Fin N, pauli1 (P i) (a i) (b i)) *
        (∏ i : Fin N, pauli1 (P i) (c i) (d i))) =
        ∑ P : PauliOp N, ∏ i : Fin N, (pauli1 (P i) (a i) (b i) * pauli1 (P i) (c i) (d i)) := by
      refine Finset.sum_congr rfl fun P _ => (Finset.prod_mul_distrib).symm
    rw [hs]
    exact (Fintype.prod_sum (fun i p => pauli1 p (a i) (b i) * pauli1 p (c i) (d i))).symm
  rw [h1]
  simp_rw [pauli1_completeness]
  by_cases h : a = d ∧ b = c
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin N, ¬ (a i = d i ∧ b i = c i) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Exact `N`-qubit Pauli basis expansion: `M = 2^{-N} ∑_Q Tr(Q M) Q`. -/
theorem pauliN_expansion {N : ℕ} (M : Matrix (QubitCfg N) (QubitCfg N) ℂ) :
    M = ((2 : ℂ) ^ N)⁻¹ • ∑ Q : PauliOp N, (pauliN Q * M).trace • pauliN Q := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hswap : (∑ Q : PauliOp N, (∑ a : QubitCfg N, ∑ b : QubitCfg N, pauliN Q a b * M b a) *
      pauliN Q x y) =
      ∑ a : QubitCfg N, ∑ b : QubitCfg N, M b a * (∑ Q : PauliOp N, pauliN Q a b * pauliN Q x y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => by ring
  rw [hswap]
  simp_rw [pauliN_completeness]
  have hcollapse : (∑ a : QubitCfg N, ∑ b : QubitCfg N,
      M b a * (if a = y ∧ b = x then (2 : ℂ) ^ N else 0)) = M x y * (2 : ℂ) ^ N := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro a _ hay
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hay]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hcollapse]
  have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  rw [mul_comm (M x y), ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

-- ---------------------------------------------------------------------------
-- Exact Combinatorial Krawtchouk Identity: ∑_{wt(P) = m} pauliSymp P Q = K_m(wt Q; N, 4)
-- ---------------------------------------------------------------------------

/-- For any fixed support `S : Finset (Fin N)`, summing `pauliSymp P Q` over all `P` with
`pauliSupp P = S` equals `(-1)^{|S ∩ supp(Q)|} * 3^{|S \ supp(Q)|}`. -/
lemma sum_pauliSymp_fixed_supp {N : ℕ} (S : Finset (Fin N)) (Q : PauliOp N) :
    ∑ P ∈ (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliSupp P = S), pauliSymp P Q =
      ((-1 : ℤ) ^ (S ∩ pauliSupp Q).card) * ((3 : ℤ) ^ (S \ pauliSupp Q).card) := by
  let fiber : Fin N → Finset (Fin 4) := fun i =>
    if i ∈ S then (Finset.univ : Finset (Fin 4)).filter (· ≠ 0) else {0}
  have hmem_iff : ∀ P : PauliOp N,
      P ∈ (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliSupp P = S) ↔
      P ∈ Fintype.piFinset fiber := by
    intro P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber]
    constructor
    · intro hS i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : i ∈ pauliSupp P := hS.symm ▸ hi
        exact (Finset.mem_filter.mp hmem).2
      · simp only [hi, ↓reduceIte, Finset.mem_singleton]
        by_contra hne
        have hmem : i ∈ pauliSupp P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact hi (hS ▸ hmem)
    · intro hP
      ext i
      simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hP i
      by_cases hS : i ∈ S
      · simp only [hS, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨fun _ => hS, fun _ => hi⟩
      · simp only [hS, ↓reduceIte, Finset.mem_singleton] at hi
        exact ⟨fun hne => absurd hi hne, fun h => absurd h hS⟩
  have hset : (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliSupp P = S) =
      Fintype.piFinset fiber := by
    ext P; exact hmem_iff P
  rw [hset]
  have hps : (∑ P ∈ Fintype.piFinset fiber, pauliSymp P Q) =
      ∏ i : Fin N, ∑ p ∈ fiber i, pauliSymp1 p (Q i) := by
    unfold pauliSymp
    exact (Finset.prod_univ_sum (t := fiber) (f := fun i p => pauliSymp1 p (Q i))).symm
  rw [hps]
  -- Evaluate each coordinate sum
  have hcoord : ∀ i : Fin N,
      (∑ p ∈ fiber i, pauliSymp1 p (Q i)) =
      if i ∈ S then (if Q i = 0 then (3 : ℤ) else -1) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [fiber, hi, ↓reduceIte, sum_pauli1_symp_nonzero]
    · simp [fiber, hi, pauliSymp1]
  simp_rw [hcoord]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ S)]
  have hnotS : (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i ∈ S),
      (if i ∈ S then (if Q i = 0 then (3 : ℤ) else -1) else 1)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  rw [hnotS, mul_one]
  have hS : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hS]
  have hS_simp : (∏ i ∈ S, (if i ∈ S then (if Q i = 0 then (3 : ℤ) else -1) else 1)) =
      ∏ i ∈ S, (if Q i = 0 then (3 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun i hi => by simp [hi]
  rw [hS_simp]
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i : Fin N => Q i ≠ 0)]
  have hInter : S.filter (fun i : Fin N => Q i ≠ 0) = S ∩ pauliSupp Q := by
    ext i; simp [pauliSupp]
  have hSdiff : S.filter (fun i : Fin N => ¬ Q i ≠ 0) = S \ pauliSupp Q := by
    ext i; simp [pauliSupp]
  rw [hInter, hSdiff]
  have h1 : (∏ i ∈ S ∩ pauliSupp Q, (if Q i = 0 then (3 : ℤ) else -1)) =
      (-1 : ℤ) ^ (S ∩ pauliSupp Q).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : Q i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    simp [hne]
  have h2 : (∏ i ∈ S \ pauliSupp Q, (if Q i = 0 then (3 : ℤ) else -1)) =
      (3 : ℤ) ^ (S \ pauliSupp Q).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hnot : i ∉ pauliSupp Q := (Finset.mem_sdiff.mp hi).2
    have heq : Q i = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [heq]
  rw [h1, h2]

/-- **Exact Combinatorial Krawtchouk Identity**:
For any `N`-qubit Pauli `Q` and weight `m`,
  `∑_{wt(P) = m} pauliSymp P Q = krawtchouk4Int N m (pauliWeight Q)`. -/
theorem sum_pauliSymp_eq_krawtchouk4Int {N : ℕ} (m : ℕ) (Q : PauliOp N) :
    ∑ P : PauliOp N, (if pauliWeight P = m then pauliSymp P Q else 0) =
      krawtchouk4Int N m (pauliWeight Q) := by
  rw [← Finset.sum_filter]
  have hgroup :
      (∑ P ∈ (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliWeight P = m), pauliSymp P Q) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        ∑ P ∈ (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliSupp P = S), pauliSymp P Q := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (PauliOp N)).filter (fun P => pauliWeight P = m))
      (t := (Finset.univ : Finset (Fin N)).powersetCard m)
      (g := pauliSupp)
      (fun P hP => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩)
      (fun P => pauliSymp P Q)
    rw [← h1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hEq⟩; exact hEq
    · intro hEq; exact ⟨by unfold pauliWeight; rw [hEq, hScard], hEq⟩
  rw [hgroup]
  simp_rw [sum_pauliSymp_fixed_supp]
  have hgroup_u :
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        ((-1 : ℤ) ^ (S ∩ pauliSupp Q).card) * ((3 : ℤ) ^ (S \ pauliSupp Q).card)) =
      ∑ u ∈ Finset.range (m + 1),
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter
          (fun S => (S ∩ pauliSupp Q).card = u),
          ((-1 : ℤ) ^ (S ∩ pauliSupp Q).card) * ((3 : ℤ) ^ (S \ pauliSupp Q).card) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun S hS => ?_) _
    rw [Finset.mem_range]
    have hle : (S ∩ pauliSupp Q).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    omega
  rw [hgroup_u]
  unfold krawtchouk4Int
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_le : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hconst : ∀ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).filter
      (fun S => (S ∩ pauliSupp Q).card = u),
      ((-1 : ℤ) ^ (S ∩ pauliSupp Q).card) * ((3 : ℤ) ^ (S \ pauliSupp Q).card) =
      ((-1 : ℤ) ^ u) * ((3 : ℤ) ^ (m - u)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSu⟩
    have hcard : S.card = m := (Finset.mem_powersetCard.mp hSp).2
    have hsplit := Finset.card_sdiff_add_card_inter S (pauliSupp Q)
    have hsdiff : (S \ pauliSupp Q).card = m - u := by omega
    rw [hSu, hsdiff]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  let A := pauliSupp Q
  have hcard_bij :
      (((Finset.univ : Finset (Fin N)).powersetCard m).filter
        (fun S => (S ∩ A).card = u)).card =
      (A.powersetCard u ×ˢ Aᶜ.powersetCard (m - u)).card := by
    refine Finset.card_bij (fun S _ => (S ∩ A, S \ A)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSu⟩
      have hcard : S.card = m := (Finset.mem_powersetCard.mp hSp).2
      have hsplit := Finset.card_sdiff_add_card_inter S A
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      dsimp only
      refine ⟨⟨Finset.inter_subset_right, hSu⟩, ⟨?_, by omega⟩⟩
      intro x hx
      rw [Finset.mem_compl]
      exact (Finset.mem_sdiff.mp hx).2
    · intro S₁ _ S₂ _ heq
      have h1 : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst heq
      have h2 : S₁ \ A = S₂ \ A := congrArg Prod.snd heq
      calc S₁ = (S₁ \ A) ∪ (S₁ ∩ A) := (Finset.sdiff_union_inter S₁ A).symm
        _ = (S₂ \ A) ∪ (S₂ ∩ A) := by rw [h1, h2]
        _ = S₂ := Finset.sdiff_union_inter S₂ A
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨h1sub, h1card⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨h2sub, h2card⟩
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp (h2sub hx2)) (h1sub hx1)
      have hinter : (p.1 ∪ p.2) ∩ A = p.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxA⟩
          · exact hx1
          · exact absurd hxA (Finset.mem_compl.mp (h2sub hx2))
        · intro hx1; exact ⟨Or.inl hx1, h1sub hx1⟩
      have hsdiff : (p.1 ∪ p.2) \ A = p.2 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxA⟩
          · exact absurd (h1sub hx1) hxA
          · exact hx2
        · intro hx2; exact ⟨Or.inr hx2, Finset.mem_compl.mp (h2sub hx2)⟩
      refine ⟨p.1 ∪ p.2, ?_, Prod.ext hinter hsdiff⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hinter, h1card]⟩
      rw [Finset.card_union_of_disjoint hdisj, h1card, h2card]
      omega
  rw [hcard_bij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hAc : Aᶜ.card = N - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hAc, fastChoose_eq_choose, fastChoose_eq_choose]
  dsimp [A, pauliWeight]
  ring

end Oqp35Ame.PauliAlgebra
