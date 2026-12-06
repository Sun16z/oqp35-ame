module

import Oqp35Ame
import Solution

/-! Unconditional pure-kernel audit: strictly `[propext, Classical.choice, Quot.sound]`. -/
#print axioms Oqp35Ame.fastChoose_eq_choose
#print axioms Oqp35Ame.false_of_farkas_cert
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N9_excludes_R3
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N11_excludes_R1
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N13_excludes_R8
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N15_excludes_R7
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N17_excludes_R22
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N19_excludes_R18
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N21_excludes_R55
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N23_excludes_R47
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N25_excludes_R139
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N27_excludes_R119
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N29_excludes_R398
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N31_excludes_R299
#print axioms Oqp35Ame.RankBoundsCert.rank_lower_bound_N33_excludes_R858
#print axioms Oqp35Ame.MrrwBound.delsarte_rank_lower_bound
#print axioms Oqp35Ame.MrrwBound.mrrw1_zero_shadow_N25_excludes_R13
#print axioms Oqp35Ame.MrrwBound.mrrw1_zero_shadow_N33_excludes_R167
#print axioms Oqp35Ame.Ame13_26.G13_q_equiv
#print axioms Oqp35Ame.Ame13_26.C13_q_equiv
#print axioms Oqp35Ame.Ame13_26.B13_q_equiv
#print axioms Oqp35Ame.Ame13_26.binary_phase_prod_eq_zero
#print axioms Oqp35Ame.Ame13_26Cert.all_292_orbits_cert_ok
#print axioms Oqp35Ame.Ame13_26Cert.all_1716_cuts_covered
#print axioms Oqp35Ame.Ame13_26Bridge.pandya_ame13_26_unit_norm
#print axioms Oqp35Ame.Ame13_26Bridge.pandya_ame13_26_is_ame
#print axioms Oqp35Ame.ShadowLpReal.false_of_farkas_cert_real
#print axioms Oqp35Ame.ShadowLpReal.rank_lower_bound_N13_excludes_R8_real
#print axioms Oqp35Ame.ShadowLpReal.rank_lower_bound_N17_excludes_R22_real
#print axioms Oqp35Ame.Ame13_26Official.pandyaOfficialState_isNormalized
#print axioms Oqp35Ame.Ame13_26Official.pandyaOfficialState_isAME
#print axioms Oqp35Ame.Ame13_26Official.pandya_ame13_26_exists
#print axioms OpenQuantumProblem35.pandya_ame13_26_exists
#print axioms Oqp35Ame.PauliAlgebra.sum_pauliSymp_eq_krawtchouk4Int
#print axioms Oqp35Ame.DensityMatrixBridge.macWilliamsReal_eq_slB
#print axioms Oqp35Ame.DensityMatrixBridge.diffDReal_nonneg
#print axioms Oqp35Ame.DensityMatrixBridge.shadowTransformReal_nonneg
#print axioms Oqp35Ame.DensityMatrixBridge.diffDcReal_nonneg
#print axioms Oqp35Ame.DensityMatrixBridge.mu13_ge_9_physical
#print axioms Oqp35Ame.DensityMatrixBridge.mu17_ge_23_physical

set_option pp.all true in
#check OpenQuantumProblem35.ExistsAME

set_option pp.all true in
#check OpenQuantumProblem35.pandya_ame13_26_exists
