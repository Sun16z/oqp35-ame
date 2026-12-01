import Oqp35Ame.ShadowLpCore

/-!
# Exact Pure-Kernel Farkas Certificates for N-Qubit k-Uniform Mixed States (N = 9..33)

Auto-generated from `search/checkpoints_farkas/pandya_farkas_N9_to_N33.json`.
Every theorem below is verified purely in the Lean 4 kernel without placeholders
or compiler-trusted evaluation, certifying that the nonnegative Farkas combination
cancels all free enumerators `a_{k+1} .. a_N` identically and yields a strictly
negative integer contradiction.
-/

namespace Oqp35Ame.RankBoundsCert

/-- Exact Farkas certificate proving `μ_9 ≥ 4` (excludes rank `R = 3` for
`4`-uniform `9`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N9_excludes_R3 (sys : UniformRankSystem 9 4 3)
    (h_ident : (3456 : ℚ) * sys.s ⟨0, by omega⟩ +
    (1152 : ℚ) * sys.s ⟨1, by omega⟩ +
    (576 : ℚ) * sys.s ⟨2, by omega⟩ +
    (128 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (160 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (1 : ℚ) * diffDc sys ⟨7, by omega⟩ = (-288 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (3456 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (1152 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (576 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (128 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h4 : (0 : ℚ) ≤ (160 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h5 : (0 : ℚ) ≤ (1 : ℚ) * diffDc sys ⟨7, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-288 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_11 ≥ 2` (excludes rank `R = 1` for
`5`-uniform `11`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N11_excludes_R1 (sys : UniformRankSystem 11 5 1)
    (h_ident : (37 : ℚ) * diffDc sys ⟨6, by omega⟩ +
    (18 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (560 : ℚ) * sys.s ⟨3, by omega⟩ +
    (560 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (364 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (2016 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (112 : ℚ) * sys.s ⟨2, by omega⟩ = (-11550 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (37 : ℚ) * diffDc sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  have h1 : (0 : ℚ) ≤ (18 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h2 : (0 : ℚ) ≤ (560 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (560 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h4 : (0 : ℚ) ≤ (364 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h5 : (0 : ℚ) ≤ (2016 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h6 : (0 : ℚ) ≤ (112 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  exact false_of_farkas_identity sys _ (-11550 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_13 ≥ 9` (excludes rank `R = 8` for
`6`-uniform `13`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N13_excludes_R8 (sys : UniformRankSystem 13 6 8)
    (h_ident : (292864 : ℚ) * sys.s ⟨0, by omega⟩ +
    (133120 : ℚ) * sys.s ⟨1, by omega⟩ +
    (39936 : ℚ) * sys.s ⟨2, by omega⟩ +
    (13312 : ℚ) * sys.s ⟨3, by omega⟩ +
    (8192 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (3584 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (1536 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (1 : ℚ) * diffDc sys ⟨10, by omega⟩ = (-3328 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (292864 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (133120 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (39936 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (13312 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (8192 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h5 : (0 : ℚ) ≤ (3584 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h6 : (0 : ℚ) ≤ (1536 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (1 : ℚ) * diffDc sys ⟨10, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-3328 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_15 ≥ 8` (excludes rank `R = 7` for
`7`-uniform `15`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N15_excludes_R7 (sys : UniformRankSystem 15 7 7)
    (h_ident : (7 : ℚ) * diffDc sys ⟨11, by omega⟩ +
    (21568 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (96096 : ℚ) * sys.s ⟨4, by omega⟩ +
    (51648 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (162240 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (69888 : ℚ) * sys.s ⟨3, by omega⟩ +
    (401856 : ℚ) * sys.s ⟨2, by omega⟩ +
    (180544 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (305760 : ℚ) * sys.s ⟨0, by omega⟩ = (-114660 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (7 : ℚ) * diffDc sys ⟨11, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  have h1 : (0 : ℚ) ≤ (21568 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h2 : (0 : ℚ) ≤ (96096 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (51648 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h4 : (0 : ℚ) ≤ (162240 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h5 : (0 : ℚ) ≤ (69888 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (401856 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h7 : (0 : ℚ) ≤ (180544 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (305760 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  exact false_of_farkas_identity sys _ (-114660 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_17 ≥ 23` (excludes rank `R = 22` for
`8`-uniform `17`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N17_excludes_R22 (sys : UniformRankSystem 17 8 22)
    (h_ident : (134041600 : ℚ) * sys.s ⟨0, by omega⟩ +
    (53616640 : ℚ) * sys.s ⟨1, by omega⟩ +
    (20106240 : ℚ) * sys.s ⟨2, by omega⟩ +
    (5361664 : ℚ) * sys.s ⟨3, by omega⟩ +
    (1340416 : ℚ) * sys.s ⟨4, by omega⟩ +
    (1003520 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (645120 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (207872 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (58368 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (5 : ℚ) * diffDc sys ⟨13, by omega⟩ = (-228480 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (134041600 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (53616640 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (20106240 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (5361664 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (1340416 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (1003520 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h6 : (0 : ℚ) ≤ (645120 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (207872 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (58368 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (5 : ℚ) * diffDc sys ⟨13, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-228480 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_19 ≥ 19` (excludes rank `R = 18` for
`9`-uniform `19`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N19_excludes_R18 (sys : UniformRankSystem 19 9 18)
    (h_ident : (4935168 : ℚ) * sys.s ⟨1, by omega⟩ +
    (2310912 : ℚ) * sys.s ⟨2, by omega⟩ +
    (1997568 : ℚ) * sys.s ⟨3, by omega⟩ +
    (499392 : ℚ) * sys.s ⟨4, by omega⟩ +
    (283968 : ℚ) * sys.s ⟨5, by omega⟩ +
    (1135872 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (681088 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (323712 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (88608 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (25056 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (1 : ℚ) * diffDc sys ⟨14, by omega⟩ = (-93024 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (4935168 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (2310912 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (1997568 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (499392 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (283968 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (1135872 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h6 : (0 : ℚ) ≤ (681088 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (323712 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (88608 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (25056 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (1 : ℚ) * diffDc sys ⟨14, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-93024 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_21 ≥ 56` (excludes rank `R = 55` for
`10`-uniform `21`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N21_excludes_R55 (sys : UniformRankSystem 21 10 55)
    (h_ident : (16044779520 : ℚ) * sys.s ⟨0, by omega⟩ +
    (6585272320 : ℚ) * sys.s ⟨1, by omega⟩ +
    (2364876800 : ℚ) * sys.s ⟨2, by omega⟩ +
    (764037120 : ℚ) * sys.s ⟨3, by omega⟩ +
    (181913600 : ℚ) * sys.s ⟨4, by omega⟩ +
    (36382720 : ℚ) * sys.s ⟨5, by omega⟩ +
    (50274304 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (29106176 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (11698176 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (3063808 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (647168 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (7 : ℚ) * diffDc sys ⟨16, by omega⟩ = (-5209344 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (16044779520 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (6585272320 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (2364876800 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (764037120 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (181913600 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (36382720 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (50274304 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (29106176 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (11698176 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (3063808 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (647168 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (7 : ℚ) * diffDc sys ⟨16, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-5209344 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_23 ≥ 48` (excludes rank `R = 47` for
`11`-uniform `23`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N23_excludes_R47 (sys : UniformRankSystem 23 11 47)
    (h_ident : (8730996736 : ℚ) * sys.s ⟨1, by omega⟩ +
    (10164826112 : ℚ) * sys.s ⟨2, by omega⟩ +
    (4850147328 : ℚ) * sys.s ⟨3, by omega⟩ +
    (2728665088 : ℚ) * sys.s ⟨4, by omega⟩ +
    (705941504 : ℚ) * sys.s ⟨5, by omega⟩ +
    (267014144 : ℚ) * sys.s ⟨6, by omega⟩ +
    (1749794816 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (1182146560 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (508035072 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (182730752 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (43958272 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (9428992 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (51 : ℚ) * diffDc sys ⟨17, by omega⟩ = (-219660672 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (8730996736 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (10164826112 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (4850147328 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (2728665088 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (705941504 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (267014144 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (1749794816 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (1182146560 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (508035072 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (182730752 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (43958272 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (9428992 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h12 : (0 : ℚ) ≤ (51 : ℚ) * diffDc sys ⟨17, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-219660672 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_25 ≥ 140` (excludes rank `R = 139` for
`12`-uniform `25`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N25_excludes_R139 (sys : UniformRankSystem 25 12 139)
    (h_ident : (1814954803200 : ℚ) * sys.s ⟨0, by omega⟩ +
    (731023462400 : ℚ) * sys.s ⟨1, by omega⟩ +
    (270982835200 : ℚ) * sys.s ⟨2, by omega⟩ +
    (88226969600 : ℚ) * sys.s ⟨3, by omega⟩ +
    (25207705600 : ℚ) * sys.s ⟨4, by omega⟩ +
    (5401651200 : ℚ) * sys.s ⟨5, by omega⟩ +
    (900275200 : ℚ) * sys.s ⟨6, by omega⟩ +
    (2125426688 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (1296655360 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (521185280 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (165867520 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (37386240 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (6403072 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (9 : ℚ) * diffDc sys ⟨19, by omega⟩ = (-59505600 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (1814954803200 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (731023462400 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (270982835200 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (88226969600 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (25207705600 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (5401651200 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (900275200 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h7 : (0 : ℚ) ≤ (2125426688 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (1296655360 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (521185280 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (165867520 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (37386240 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h12 : (0 : ℚ) ≤ (6403072 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h13 : (0 : ℚ) ≤ (9 : ℚ) * diffDc sys ⟨19, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-59505600 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_27 ≥ 120` (excludes rank `R = 119` for
`13`-uniform `27`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N27_excludes_R119 (sys : UniformRankSystem 27 13 119)
    (h_ident : (174870242426880 : ℚ) * sys.s ⟨1, by omega⟩ +
    (131299430563840 : ℚ) * sys.s ⟨2, by omega⟩ +
    (81227279400960 : ℚ) * sys.s ⟨3, by omega⟩ +
    (34203555921920 : ℚ) * sys.s ⟨4, by omega⟩ +
    (14292587724800 : ℚ) * sys.s ⟨5, by omega⟩ +
    (3507171655680 : ℚ) * sys.s ⟨6, by omega⟩ +
    (964348887040 : ℚ) * sys.s ⟨7, by omega⟩ +
    (11588394188800 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (7473128734720 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (3397043257344 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (1203801882624 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (361628647424 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (77539344384 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (13548929024 : ℚ) * diffD sys ⟨7, by omega⟩ +
    (9553 : ℚ) * diffDc sys ⟨20, by omega⟩ = (-158907640320 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (174870242426880 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (131299430563840 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (81227279400960 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (34203555921920 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (14292587724800 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (3507171655680 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (964348887040 : ℚ) * sys.s ⟨7, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h7 : (0 : ℚ) ≤ (11588394188800 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h8 : (0 : ℚ) ≤ (7473128734720 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (3397043257344 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (1203801882624 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (361628647424 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h12 : (0 : ℚ) ≤ (77539344384 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h13 : (0 : ℚ) ≤ (13548929024 : ℚ) * diffD sys ⟨7, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h14 : (0 : ℚ) ≤ (9553 : ℚ) * diffDc sys ⟨20, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-158907640320 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_29 ≥ 399` (excludes rank `R = 398` for
`14`-uniform `29`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N29_excludes_R398 (sys : UniformRankSystem 29 14 398)
    (h_ident : (89 : ℚ) * diffDc sys ⟨22, by omega⟩ +
    (849477632 : ℚ) * diffD sys ⟨7, by omega⟩ +
    (4194893824 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (23062118400 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (678505611264 : ℚ) * sys.s ⟨6, by omega⟩ +
    (2714022445056 : ℚ) * sys.s ⟨5, by omega⟩ +
    (71712636928 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (16284134670336 : ℚ) * sys.s ⟨4, by omega⟩ +
    (241100128256 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (46138381565952 : ℚ) * sys.s ⟨3, by omega⟩ +
    (492507365376 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (1325206272 : ℚ) * sys.a ⟨29, by omega⟩ +
    (180482492596224 : ℚ) * sys.s ⟨2, by omega⟩ +
    (1080012570624 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (398961299423232 : ℚ) * sys.s ⟨1, by omega⟩ +
    (1335299042967552 : ℚ) * sys.s ⟨0, by omega⟩ = (-3675949056 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (89 : ℚ) * diffDc sys ⟨22, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  have h1 : (0 : ℚ) ≤ (849477632 : ℚ) * diffD sys ⟨7, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h2 : (0 : ℚ) ≤ (4194893824 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h3 : (0 : ℚ) ≤ (23062118400 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h4 : (0 : ℚ) ≤ (678505611264 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (2714022445056 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (71712636928 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h7 : (0 : ℚ) ≤ (16284134670336 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h8 : (0 : ℚ) ≤ (241100128256 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (46138381565952 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h10 : (0 : ℚ) ≤ (492507365376 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (1325206272 : ℚ) * sys.a ⟨29, by omega⟩ := mul_nonneg (by norm_num) (sys.ha_nonneg _)
  have h12 : (0 : ℚ) ≤ (180482492596224 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h13 : (0 : ℚ) ≤ (1080012570624 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h14 : (0 : ℚ) ≤ (398961299423232 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h15 : (0 : ℚ) ≤ (1335299042967552 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  exact false_of_farkas_identity sys _ (-3675949056 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_31 ≥ 300` (excludes rank `R = 299` for
`15`-uniform `31`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N31_excludes_R299 (sys : UniformRankSystem 31 15 299)
    (h_ident : (17513602181038080 : ℚ) * sys.s ⟨1, by omega⟩ +
    (15117553378197504 : ℚ) * sys.s ⟨2, by omega⟩ +
    (8488161454915584 : ℚ) * sys.s ⟨3, by omega⟩ +
    (4125169209507840 : ℚ) * sys.s ⟨4, by omega⟩ +
    (1554348953763840 : ℚ) * sys.s ⟨5, by omega⟩ +
    (538653330309120 : ℚ) * sys.s ⟨6, by omega⟩ +
    (122579369263104 : ℚ) * sys.s ⟨7, by omega⟩ +
    (26616854544384 : ℚ) * sys.s ⟨8, by omega⟩ +
    (584858643333120 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (381229577404416 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (172874379165696 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (64592269148160 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (20021222440960 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (5264299130880 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (1019717222400 : ℚ) * diffD sys ⟨7, by omega⟩ +
    (150637248512 : ℚ) * diffD sys ⟨8, by omega⟩ +
    (14003 : ℚ) * diffDc sys ⟨23, by omega⟩ = (-10383127223040 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (17513602181038080 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (15117553378197504 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (8488161454915584 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (4125169209507840 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (1554348953763840 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (538653330309120 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (122579369263104 : ℚ) * sys.s ⟨7, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h7 : (0 : ℚ) ≤ (26616854544384 : ℚ) * sys.s ⟨8, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h8 : (0 : ℚ) ≤ (584858643333120 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h9 : (0 : ℚ) ≤ (381229577404416 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (172874379165696 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (64592269148160 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h12 : (0 : ℚ) ≤ (20021222440960 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h13 : (0 : ℚ) ≤ (5264299130880 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h14 : (0 : ℚ) ≤ (1019717222400 : ℚ) * diffD sys ⟨7, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h15 : (0 : ℚ) ≤ (150637248512 : ℚ) * diffD sys ⟨8, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h16 : (0 : ℚ) ≤ (14003 : ℚ) * diffDc sys ⟨23, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-10383127223040 : ℚ) (by linarith) (by norm_num) h_ident

/-- Exact Farkas certificate proving `μ_33 ≥ 859` (excludes rank `R = 858` for
`16`-uniform `33`-qubit density matrices of arbitrary spectrum). -/
theorem rank_lower_bound_N33_excludes_R858 (sys : UniformRankSystem 33 16 858)
    (h_ident : (170193589034287104 : ℚ) * sys.s ⟨0, by omega⟩ +
    (68134214125486080 : ℚ) * sys.s ⟨1, by omega⟩ +
    (25514843727200256 : ℚ) * sys.s ⟨2, by omega⟩ +
    (8800669324541952 : ℚ) * sys.s ⟨3, by omega⟩ +
    (2756123592228864 : ℚ) * sys.s ⟨4, by omega⟩ +
    (757046823616512 : ℚ) * sys.s ⟨5, by omega⟩ +
    (177432849285120 : ℚ) * sys.s ⟨6, by omega⟩ +
    (31543617650688 : ℚ) * sys.s ⟨7, by omega⟩ +
    (3942952206336 : ℚ) * sys.s ⟨8, by omega⟩ +
    (31323032911872 : ℚ) * diffD sys ⟨1, by omega⟩ +
    (19218445369344 : ℚ) * diffD sys ⟨2, by omega⟩ +
    (8221228793856 : ℚ) * diffD sys ⟨3, by omega⟩ +
    (2872938332160 : ℚ) * diffD sys ⟨4, by omega⟩ +
    (835535241216 : ℚ) * diffD sys ⟨5, by omega⟩ +
    (201783508992 : ℚ) * diffD sys ⟨6, by omega⟩ +
    (36392665088 : ℚ) * diffD sys ⟨7, by omega⟩ +
    (4581228544 : ℚ) * diffD sys ⟨8, by omega⟩ +
    (109 : ℚ) * diffDc sys ⟨25, by omega⟩ = (-135065069568 : ℚ)) : False := by
  have h0 : (0 : ℚ) ≤ (170193589034287104 : ℚ) * sys.s ⟨0, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h1 : (0 : ℚ) ≤ (68134214125486080 : ℚ) * sys.s ⟨1, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h2 : (0 : ℚ) ≤ (25514843727200256 : ℚ) * sys.s ⟨2, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h3 : (0 : ℚ) ≤ (8800669324541952 : ℚ) * sys.s ⟨3, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h4 : (0 : ℚ) ≤ (2756123592228864 : ℚ) * sys.s ⟨4, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h5 : (0 : ℚ) ≤ (757046823616512 : ℚ) * sys.s ⟨5, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h6 : (0 : ℚ) ≤ (177432849285120 : ℚ) * sys.s ⟨6, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h7 : (0 : ℚ) ≤ (31543617650688 : ℚ) * sys.s ⟨7, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h8 : (0 : ℚ) ≤ (3942952206336 : ℚ) * sys.s ⟨8, by omega⟩ := mul_nonneg (by norm_num) (sys.hs_nonneg _)
  have h9 : (0 : ℚ) ≤ (31323032911872 : ℚ) * diffD sys ⟨1, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h10 : (0 : ℚ) ≤ (19218445369344 : ℚ) * diffD sys ⟨2, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h11 : (0 : ℚ) ≤ (8221228793856 : ℚ) * diffD sys ⟨3, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h12 : (0 : ℚ) ≤ (2872938332160 : ℚ) * diffD sys ⟨4, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h13 : (0 : ℚ) ≤ (835535241216 : ℚ) * diffD sys ⟨5, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h14 : (0 : ℚ) ≤ (201783508992 : ℚ) * diffD sys ⟨6, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h15 : (0 : ℚ) ≤ (36392665088 : ℚ) * diffD sys ⟨7, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h16 : (0 : ℚ) ≤ (4581228544 : ℚ) * diffD sys ⟨8, by omega⟩ := mul_nonneg (by norm_num) (diffD_nonneg sys _)
  have h17 : (0 : ℚ) ≤ (109 : ℚ) * diffDc sys ⟨25, by omega⟩ := mul_nonneg (by norm_num) (diffDc_nonneg sys _)
  exact false_of_farkas_identity sys _ (-135065069568 : ℚ) (by linarith) (by norm_num) h_ident

end Oqp35Ame.RankBoundsCert
