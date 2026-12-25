module

public import FormalChemResearch.MoharMedians.D4.CertificateBoundsCore

@[expose] public section

open Polynomial
open scoped BigOperators

namespace FormalChemResearch.MoharMedians.D4

-- The closed rational goals below are checked by Lean. This file is generated
-- by generate_bounds.py, which is not part of the proof's trusted base.
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

local macro "cert_num" : tactic => `(tactic|
  norm_num [q, pForm, qForm, Quartic.eval, Quartic.shift, Quartic.width, combinedShift,
    weight, Fin.sum_univ_succ])

local macro "log_certificate" a:term : tactic => `(tactic|
  apply log_le_numeric $a <;>
    norm_num [pForm, Quartic.eval, Quartic.shift, Quartic.width, expLower,
      Finset.sum_range_succ, Nat.factorial])

theorem leaf42 : GoodInterval (-0.2990381) 0.41746825 := by
  intro x hx hn
  apply interval_crude 0.059215075 0.358253175 0
    ![1.1528691, 0.8827209, 0.6841828, 1.7047262, 2.1195054]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.07471371958
    · log_certificate 1.05672030128
    · log_certificate 1.04368886707
    · log_certificate 1.11242841564
    · log_certificate 1.14164372447
  · cert_num

theorem leaf43 : GoodInterval 0.41746825 0.5965948375 := by
  intro x hx hn
  apply interval_crude 0.50703154375 0.08956329375 0
    ![1.0444248, 0.954201, 0.5109082, 1.659985, 1.7301773]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.06745418802
    · log_certificate 1.06145176689
    · log_certificate 1.03244705129
    · log_certificate 1.10932204948
    · log_certificate 1.11419935671
  · cert_num

theorem leaf44 : GoodInterval 0.5965948375 0.775721425 := by
  intro x hx hn
  apply interval_tangent 0.68615813125 0.08956329375 0
    ![0.927898, 0.988112, 0.4564441, 1.6516053, 1.3112014]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05970824004
    · log_certificate 1.06370383328
    · log_certificate 1.02893856991
    · log_certificate 1.10874121497
    · log_certificate 1.08540163336
  · cert_num

theorem leaf45 : GoodInterval 0.775721425 0.86528471875 := by
  intro x hx hn
  apply interval_tangent 0.820503071875 0.044781646875 0
    ![0.8444831, 1.0369153, 0.3474104, 1.638468, 0.9529611]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05419790036
    · log_certificate 1.06695330262
    · log_certificate 1.02195059589
    · log_certificate 1.10783122199
    · log_certificate 1.0613695142
  · cert_num

theorem leaf46 : GoodInterval 0.86528471875 0.910066365625 := by
  intro x hx hn
  apply interval_tangent 0.8876755421875 0.0223908234375 0
    ![0.7939117, 1.0604519, 0.2530312, 1.6291833, 0.6958489]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05087114411
    · log_certificate 1.06852398592
    · log_certificate 1.01594016021
    · log_certificate 1.10718854094
    · log_certificate 1.04445013073
  · cert_num

theorem leaf47 : GoodInterval 0.910066365625 0.9324571890625 := by
  intro x hx hn
  apply interval_tangent 0.92126177734375 0.01119541171875 0
    ![0.7660615, 1.0720157, 0.1921927, 1.6238414, 0.5345792]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04904354944
    · log_certificate 1.06929652742
    · log_certificate 1.01208447808
    · log_certificate 1.10681894699
    · log_certificate 1.03397562261
  · cert_num

theorem leaf48 : GoodInterval 0.9324571890625 0.94365260078125 := by
  intro x hx hn
  apply interval_tangent 0.938054894921875 0.005597705859375 0
    ![0.7514411, 1.0777478, 0.1576226, 1.6209925, 0.4424847]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0480853975
    · log_certificate 1.06967967821
    · log_certificate 1.0099000974
    · log_certificate 1.1066218885
    · log_certificate 1.02804125109
  · cert_num

theorem leaf49 : GoodInterval 0.94365260078125 0.949250306640625 := by
  intro x hx hn
  apply interval_tangent 0.9464514537109375 0.0027988529296875 0
    ![0.7439495, 1.0806016, 0.1391787, 1.6195232, 0.392941]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04759477259
    · log_certificate 1.06987048597
    · log_certificate 1.0087366121
    · log_certificate 1.1065202707
    · log_certificate 1.02486286408
  · cert_num

theorem leaf50 : GoodInterval 0.949250306640625 0.9548480125 := by
  intro x hx hn
  apply interval_tangent 0.9520491595703125 0.0027988529296875 0
    ![0.7388863, 1.0824996, 0.1264262, 1.6185268, 0.3584587]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04726331367
    · log_certificate 1.06999740688
    · log_certificate 1.00793293782
    · log_certificate 1.10645136429
    · log_certificate 1.02265651563
  · cert_num

theorem leaf51 : GoodInterval 0.9548480125 0.960445718359375 := by
  intro x hx hn
  apply interval_tangent 0.9576468654296875 0.0027988529296875 0
    ![0.7337672, 1.084394, 0.1132932, 1.6175171, 0.3227192]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04692830191
    · log_certificate 1.07012410207
    · log_certificate 1.00710595331
    · log_certificate 1.1063815425
    · log_certificate 1.02037473797
  · cert_num

theorem leaf52 : GoodInterval 0.960445718359375 0.96604342421875 := by
  intro x hx hn
  apply interval_tangent 0.9632445712890625 0.0027988529296875 0
    ![0.7285915, 1.0862849, 0.0997658, 1.6164939, 0.2856316]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04658969501
    · log_certificate 1.07025057815
    · log_certificate 1.00625484284
    · log_certificate 1.10631079166
    · log_certificate 1.01801227396
  · cert_num

theorem leaf53 : GoodInterval 0.96604342421875 0.9772388359375 := by
  intro x hx hn
  apply interval_tangent 0.971641130078125 0.005597705859375 0
    ![0.7207203, 1.0891144, 0.0787026, 1.6149338, 0.2272466]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04607495183
    · log_certificate 1.07043986201
    · log_certificate 1.00493103021
    · log_certificate 1.1062029247
    · log_certificate 1.01430425307
  · cert_num

theorem leaf54 : GoodInterval 0.9772388359375 0.999629659375 := by
  intro x hx hn
  apply interval_tangent 0.98843424765625 0.01119541171875 0
    ![0.7045805, 1.0947496, 0.0335932, 1.6117217, 0.0990175]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.04502026884
    · log_certificate 1.07081693733
    · log_certificate 1.00210178065
    · log_certificate 1.10598086984
    · log_certificate 1.00620778266
  · cert_num

theorem leaf55 : GoodInterval 0.999629659375 1.04441130625 := by
  intro x hx hn
  apply interval_tangent 1.0220204828125 0.0223908234375 0
    ![0.6706327, 1.1059257, (-0.070435), 1.6049267, (-0.2208229)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0428053607
    · log_certificate 1.07156517095
    · log_certificate 0.99560748792
    · log_certificate 1.10551127332
    · log_certificate 0.98629337186
  · cert_num

theorem leaf56 : GoodInterval 1.04441130625 1.089192953125 := by
  intro x hx hn
  apply interval_tangent 1.0668021296875 0.0223908234375 0
    ![0.6216154, 1.1206354, (-0.2466099), 1.5950825, (-0.9163078)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0396155304
    · log_certificate 1.07255077408
    · log_certificate 0.98470505544
    · log_certificate 1.10483130289
    · log_certificate 0.94433978345
  · cert_num

theorem leaf57 : GoodInterval 1.089192953125 1.1339746 := by
  intro x hx hn
  apply interval_crude 1.1115837765625 0.0223908234375 0
    ![0.5958989, 1.1423021, (-0.350641), 1.5900216, (-1.6081148)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.03794591798
    · log_certificate 1.07400417267
    · log_certificate 0.97832332785
    · log_certificate 1.1044818931
    · log_certificate 0.90437862347
  · cert_num

theorem leaf58 : GoodInterval 1.1339746 1.22353789375 := by
  intro x hx hn
  apply interval_tangent 1.178756246875 0.044781646875 0
    ![0.4765657, 1.1564901, (-1.1080442), 1.5663822, (-0.5362504)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.03023337706
    · log_certificate 1.07495696825
    · log_certificate 0.9330907999
    · log_certificate 1.10285126742
    · log_certificate 0.96703977694
  · cert_num

theorem leaf59 : GoodInterval 1.22353789375 1.3131011875 := by
  intro x hx hn
  apply interval_crude 1.268319540625 0.044781646875 0
    ![0.4100983, 1.1978847, (-1.0157602), 1.5540317, 0.5312693]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.02596244601
    · log_certificate 1.07774165728
    · log_certificate 0.93848818478
    · log_certificate 1.10200029811
    · log_certificate 1.03376174749
  · cert_num

theorem leaf60 : GoodInterval 1.3131011875 1.492227775 := by
  intro x hx hn
  apply interval_tangent 1.40266448125 0.08956329375 0
    ![0.0320144, 1.2245588, (-0.0813883), 1.489572, 0.8486719]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.00200290313
    · log_certificate 1.0795398926
    · log_certificate 0.99492614694
    · log_certificate 1.09756956618
    · log_certificate 1.0544739255
  · cert_num

theorem leaf61 : GoodInterval 1.492227775 1.6713543625 := by
  intro x hx hn
  apply interval_crude 1.58179106875 0.08956329375 0
    ![(-0.2366095), 1.3005607, 1.1376793, 1.4543098, 1.3303822]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 0.98532071309
    · log_certificate 1.08468003377
    · log_certificate 1.07369391084
    · log_certificate 1.09515330988
    · log_certificate 1.08670359308
  · cert_num

theorem leaf62 : GoodInterval 1.6713543625 1.85048095 := by
  intro x hx hn
  apply interval_crude 1.76091765625 0.08956329375 0
    ![(-0.8573622), 1.3481981, 1.6213433, 1.3594298, 1.3565929]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 0.94782524209
    · log_certificate 1.08791430467
    · log_certificate 1.10664615145
    · log_certificate 1.08867826823
    · log_certificate 1.08848525588
  · cert_num

theorem leaf63 : GoodInterval 1.85048095 2.0296075375 := by
  intro x hx hn
  apply interval_tangent 1.94004424375 0.08956329375 0
    ![(-0.2694863), 1.371192, 1.8222187, 1.1557084, 1.2109575]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.98329815478
    · log_certificate 1.0894788907
    · log_certificate 1.12062735709
    · log_certificate 1.07490445117
    · log_certificate 1.07862258593
  · cert_num

theorem leaf64 : GoodInterval 2.0296075375 2.208734125 := by
  intro x hx hn
  apply interval_tangent 2.11917083125 0.08956329375 0
    ![0.39937, 1.4156519, 2.1712794, 0.9663319, 0.6399747]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.02527474953
    · log_certificate 1.09251048342
    · log_certificate 1.14534392432
    · log_certificate 1.06225684488
    · log_certificate 1.04080912841
  · cert_num

theorem leaf65 : GoodInterval 2.208734125 2.253515771875 := by
  intro x hx hn
  apply interval_crude 2.2311249484375 0.0223908234375 0
    ![0.7315663, 1.4477459, 2.3992949, 0.8463962, (-0.3511472)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.04678430029
    · log_certificate 1.09470412223
    · log_certificate 1.16178304326
    · log_certificate 1.05432395702
    · log_certificate 0.97829237664
  · cert_num

theorem leaf66 : GoodInterval 2.253515771875 2.29829741875 := by
  intro x hx hn
  apply interval_crude 2.2759065953125 0.0223908234375 0
    ![0.8251272, 1.458219, 2.4702647, 0.7775735, (-0.0943028)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.05292336213
    · log_certificate 1.09542091591
    · log_certificate 1.1669477084
    · log_certificate 1.04979860787
    · log_certificate 0.9941234101
  · cert_num

theorem leaf67 : GoodInterval 2.29829741875 2.343079065625 := by
  intro x hx hn
  apply interval_tangent 2.3206882421875 0.0223908234375 0
    ![0.8694482, 1.4634148, 2.5049137, 0.6601561, 0.3150809]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.05584406905
    · log_certificate 1.09577669792
    · log_certificate 1.16947754487
    · log_certificate 1.04212276829
    · log_certificate 1.01988773371
  · cert_num

theorem leaf68 : GoodInterval 2.343079065625 2.3878607125 := by
  intro x hx hn
  apply interval_tangent 2.3654698890625 0.0223908234375 0
    ![0.9537591, 1.4737259, 2.5726406, 0.5709921, 0.863261]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06142245132
    · log_certificate 1.09648309196
    · log_certificate 1.17443835488
    · log_certificate 1.03633143046
    · log_certificate 1.05543585308
  · cert_num

theorem leaf69 : GoodInterval 2.3878607125 2.4102515359375 := by
  intro x hx hn
  apply interval_tangent 2.39905612421875 0.01119541171875 0
    ![1.0135882, 1.4813901, 2.6221331, 0.4968804, 1.1611365]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06539887813
    · log_certificate 1.09700844688
    · log_certificate 1.17807684756
    · log_certificate 1.03154226293
    · log_certificate 1.07526918109
  · cert_num

theorem leaf70 : GoodInterval 2.4102515359375 2.432642359375 := by
  intro x hx hn
  apply interval_tangent 2.42144694765625 0.01119541171875 0
    ![1.0520116, 1.4864671, 2.6545395, 0.4434297, 1.3291003]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06796046813
    · log_certificate 1.09735659661
    · log_certificate 1.18046534242
    · log_certificate 1.02810197157
    · log_certificate 1.08661653123
  · cert_num

theorem leaf71 : GoodInterval 2.432642359375 2.44383777109375 := by
  intro x hx hn
  apply interval_tangent 2.438240065234375 0.005597705859375 0
    ![1.0801138, 1.490258, 2.6785464, 0.4009386, 1.4433529]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.06983786879
    · log_certificate 1.09761662548
    · log_certificate 1.18223787896
    · log_certificate 1.02537526983
    · log_certificate 1.09440359879
  · cert_num

theorem leaf72 : GoodInterval 2.44383777109375 2.449435476953125 := by
  intro x hx hn
  apply interval_tangent 2.4466366240234375 0.0027988529296875 0
    ![1.0939451, 1.492148, 2.6904564, 0.3788514, 1.497331]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07076309667
    · log_certificate 1.0977462891
    · log_certificate 1.18311823489
    · log_certificate 1.02396076709
    · log_certificate 1.09810194789
  · cert_num

theorem leaf73 : GoodInterval 2.449435476953125 2.4550331828125 := by
  intro x hx hn
  apply interval_tangent 2.4522343298828125 0.0027988529296875 0
    ![1.1030867, 1.4934061, 2.6983622, 0.3637964, 1.5322687]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07137505197
    · log_certificate 1.09783260966
    · log_certificate 1.18370297285
    · log_certificate 1.02299773715
    · log_certificate 1.10050239003
  · cert_num

theorem leaf74 : GoodInterval 2.4550331828125 2.460630888671875 := by
  intro x hx hn
  apply interval_tangent 2.4578320357421875 0.0027988529296875 0
    ![1.1121662, 1.4946626, 2.706241, 0.348467, 1.5664206]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07198319637
    · log_certificate 1.09791882721
    · log_certificate 1.18428600133
    · log_certificate 1.02201808518
    · log_certificate 1.10285391426
  · cert_num

theorem leaf75 : GoodInterval 2.460630888671875 2.46622859453125 := by
  intro x hx hn
  apply interval_tangent 2.4634297416015625 0.0027988529296875 0
    ![1.1211844, 1.4959175, 2.714093, 0.3328541, 1.5998274]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07258757661
    · log_certificate 1.09800494173
    · log_certificate 1.18486733231
    · log_certificate 1.02102127997
    · log_certificate 1.1051589961
  · cert_num

theorem leaf76 : GoodInterval 2.46622859453125 2.47742400625 := by
  intro x hx hn
  apply interval_tangent 2.471826300390625 0.005597705859375 0
    ![1.1345987, 1.4977969, 2.7258212, 0.3088816, 1.6486219]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07348720439
    · log_certificate 1.09813392371
    · log_certificate 1.18573617327
    · log_certificate 1.01949264837
    · log_certificate 1.10853449558
  · cert_num

theorem leaf77 : GoodInterval 2.47742400625 2.522205653125 := by
  intro x hx hn
  apply interval_tangent 2.4998148296875 0.0223908234375 0
    ![1.1783701, 1.5040363, 2.7644919, 0.2237359, 1.8011599]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.07642797748
    · log_certificate 1.09856223827
    · log_certificate 1.18860546729
    · log_certificate 1.01408172011
    · log_certificate 1.11915338559
  · cert_num

theorem leaf78 : GoodInterval 2.522205653125 2.5669873 := by
  intro x hx hn
  apply interval_tangent 2.5445964765625 0.0223908234375 0
    ![1.2455862, 1.513939, 2.8250607, 0.0673084, 2.0190051]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.0809595701
    · log_certificate 1.09924236949
    · log_certificate 1.19311352005
    · log_certificate 1.00421563589
    · log_certificate 1.13449522774
  · cert_num

theorem leaf79 : GoodInterval 2.5669873 2.7461138875 := by
  intro x hx hn
  apply interval_tangent 2.65655059375 0.08956329375 0
    ![1.4005082, 1.538275, 2.9700109, (-0.5120104), 2.4685077]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1])))
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.09147693192
    · log_certificate 1.1009155893
    · log_certificate 1.20397150683
    · log_certificate 0.96850595255
    · log_certificate 1.16681956999
  · cert_num

theorem leaf80 : GoodInterval 2.7461138875 2.83567718125 := by
  intro x hx hn
  apply interval_crude 2.790895534375 0.044781646875 0
    ![1.6176174, 1.5760212, 3.1851774, (-1.5655014), 3.0241575]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.10638847815
    · log_certificate 1.10351586655
    · log_certificate 1.22027175921
    · log_certificate 0.90679049936
    · log_certificate 1.2080528441
  · cert_num

end FormalChemResearch.MoharMedians.D4
