module

public import Oqp35Ame.ShadowLpCore

/-!
# Unconditional Pure-Kernel Farkas Rank Lower Bounds (N = 9..33)

Auto-generated from `search/checkpoints_farkas/pandya_farkas_N9_to_N33.json`.
Every theorem below is completely unconditional (`UniformRankSystem N k R → False`),
verified directly from the Quantum MacWilliams and Rains Shadow transforms in the
Lean 4 kernel without placeholders or compiler-trusted evaluation.
-/

@[expose] public section

namespace Oqp35Ame.RankBoundsCert

/-- Unconditional proof that `μ_9 ≥ 4` (excludes rank `R = 3` for
arbitrary-spectrum `4`-uniform `9`-qubit density matrices). -/
theorem rank_lower_bound_N9_excludes_R3 (sys : UniformRankSystem 9 4 3) : False := by
  exact false_of_farkas_cert sys
    [(0, 3456), (1, 1152), (2, 576)]
    [(1, 128), (2, 160)]
    [(7, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_11 ≥ 2` (excludes rank `R = 1` for
arbitrary-spectrum `5`-uniform `11`-qubit density matrices). -/
theorem rank_lower_bound_N11_excludes_R1 (sys : UniformRankSystem 11 5 1) : False := by
  exact false_of_farkas_cert sys
    [(3, 560), (2, 112)]
    [(6, 18), (3, 560), (2, 364), (1, 2016)]
    [(6, 37)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_13 ≥ 9` (excludes rank `R = 8` for
arbitrary-spectrum `6`-uniform `13`-qubit density matrices). -/
theorem rank_lower_bound_N13_excludes_R8 (sys : UniformRankSystem 13 6 8) : False := by
  exact false_of_farkas_cert sys
    [(0, 292864), (1, 133120), (2, 39936), (3, 13312)]
    [(1, 8192), (2, 3584), (3, 1536)]
    [(10, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_15 ≥ 8` (excludes rank `R = 7` for
arbitrary-spectrum `7`-uniform `15`-qubit density matrices). -/
theorem rank_lower_bound_N15_excludes_R7 (sys : UniformRankSystem 15 7 7) : False := by
  exact false_of_farkas_cert sys
    [(4, 96096), (3, 69888), (2, 401856), (0, 305760)]
    [(4, 21568), (3, 51648), (2, 162240), (1, 180544)]
    [(11, 7)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_17 ≥ 23` (excludes rank `R = 22` for
arbitrary-spectrum `8`-uniform `17`-qubit density matrices). -/
theorem rank_lower_bound_N17_excludes_R22 (sys : UniformRankSystem 17 8 22) : False := by
  exact false_of_farkas_cert sys
    [(0, 134041600), (1, 53616640), (2, 20106240), (3, 5361664), (4, 1340416)]
    [(1, 1003520), (2, 645120), (3, 207872), (4, 58368)]
    [(13, 5)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_19 ≥ 19` (excludes rank `R = 18` for
arbitrary-spectrum `9`-uniform `19`-qubit density matrices). -/
theorem rank_lower_bound_N19_excludes_R18 (sys : UniformRankSystem 19 9 18) : False := by
  exact false_of_farkas_cert sys
    [(1, 4935168), (2, 2310912), (3, 1997568), (4, 499392), (5, 283968)]
    [(1, 1135872), (2, 681088), (3, 323712), (4, 88608), (5, 25056)]
    [(14, 1)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_21 ≥ 56` (excludes rank `R = 55` for
arbitrary-spectrum `10`-uniform `21`-qubit density matrices). -/
theorem rank_lower_bound_N21_excludes_R55 (sys : UniformRankSystem 21 10 55) : False := by
  exact false_of_farkas_cert sys
    [(0, 16044779520), (1, 6585272320), (2, 2364876800), (3, 764037120), (4, 181913600), (5, 36382720)]
    [(1, 50274304), (2, 29106176), (3, 11698176), (4, 3063808), (5, 647168)]
    [(16, 7)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_23 ≥ 48` (excludes rank `R = 47` for
arbitrary-spectrum `11`-uniform `23`-qubit density matrices). -/
theorem rank_lower_bound_N23_excludes_R47 (sys : UniformRankSystem 23 11 47) : False := by
  exact false_of_farkas_cert sys
    [(1, 8730996736), (2, 10164826112), (3, 4850147328), (4, 2728665088), (5, 705941504), (6, 267014144)]
    [(1, 1749794816), (2, 1182146560), (3, 508035072), (4, 182730752), (5, 43958272), (6, 9428992)]
    [(17, 51)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_25 ≥ 140` (excludes rank `R = 139` for
arbitrary-spectrum `12`-uniform `25`-qubit density matrices). -/
theorem rank_lower_bound_N25_excludes_R139 (sys : UniformRankSystem 25 12 139) : False := by
  exact false_of_farkas_cert sys
    [(0, 1814954803200), (1, 731023462400), (2, 270982835200), (3, 88226969600), (4, 25207705600), (5, 5401651200), (6, 900275200)]
    [(1, 2125426688), (2, 1296655360), (3, 521185280), (4, 165867520), (5, 37386240), (6, 6403072)]
    [(19, 9)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_27 ≥ 120` (excludes rank `R = 119` for
arbitrary-spectrum `13`-uniform `27`-qubit density matrices). -/
theorem rank_lower_bound_N27_excludes_R119 (sys : UniformRankSystem 27 13 119) : False := by
  exact false_of_farkas_cert sys
    [(1, 174870242426880), (2, 131299430563840), (3, 81227279400960), (4, 34203555921920), (5, 14292587724800), (6, 3507171655680), (7, 964348887040)]
    [(1, 11588394188800), (2, 7473128734720), (3, 3397043257344), (4, 1203801882624), (5, 361628647424), (6, 77539344384), (7, 13548929024)]
    [(20, 9553)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_29 ≥ 399` (excludes rank `R = 398` for
arbitrary-spectrum `14`-uniform `29`-qubit density matrices). -/
theorem rank_lower_bound_N29_excludes_R398 (sys : UniformRankSystem 29 14 398) : False := by
  exact false_of_farkas_cert sys
    [(6, 678505611264), (5, 2714022445056), (4, 16284134670336), (3, 46138381565952), (2, 180482492596224), (1, 398961299423232), (0, 1335299042967552)]
    [(7, 849477632), (6, 4194893824), (5, 23062118400), (4, 71712636928), (3, 241100128256), (2, 492507365376), (1, 1080012570624)]
    [(22, 89)]
    [(29, 1325206272)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_31 ≥ 300` (excludes rank `R = 299` for
arbitrary-spectrum `15`-uniform `31`-qubit density matrices). -/
theorem rank_lower_bound_N31_excludes_R299 (sys : UniformRankSystem 31 15 299) : False := by
  exact false_of_farkas_cert sys
    [(1, 17513602181038080), (2, 15117553378197504), (3, 8488161454915584), (4, 4125169209507840), (5, 1554348953763840), (6, 538653330309120), (7, 122579369263104), (8, 26616854544384)]
    [(1, 584858643333120), (2, 381229577404416), (3, 172874379165696), (4, 64592269148160), (5, 20021222440960), (6, 5264299130880), (7, 1019717222400), (8, 150637248512)]
    [(23, 14003)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconditional proof that `μ_33 ≥ 859` (excludes rank `R = 858` for
arbitrary-spectrum `16`-uniform `33`-qubit density matrices). -/
theorem rank_lower_bound_N33_excludes_R858 (sys : UniformRankSystem 33 16 858) : False := by
  exact false_of_farkas_cert sys
    [(0, 170193589034287104), (1, 68134214125486080), (2, 25514843727200256), (3, 8800669324541952), (4, 2756123592228864), (5, 757046823616512), (6, 177432849285120), (7, 31543617650688), (8, 3942952206336)]
    [(1, 31323032911872), (2, 19218445369344), (3, 8221228793856), (4, 2872938332160), (5, 835535241216), (6, 201783508992), (7, 36392665088), (8, 4581228544)]
    [(25, 109)]
    []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Oqp35Ame.RankBoundsCert
