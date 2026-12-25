module

public import FormalChemResearch.MoharMedians.D4.IntervalBounds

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

def GoodInterval (l u : ℝ) : Prop :=
  ∀ x ∈ Set.Icc l u, (∀ i, (pR i).eval x ≠ 0) → 0 ≤ net x

theorem leaf0 : GoodInterval (-4) (-2.8660254) := by
  intro x hx hn
  apply interval_crude (-3.4330127) 0.5669873 (-15.836145)
    ![2.5649494, 0.6931472, 3.7135721, 2.7080503, 5.1416637]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.17387393803
    · log_certificate 1.04427378369
    · log_certificate 1.26124364736
    · log_certificate 1.18441992944
    · log_certificate 1.37899362629
  · cert_num

theorem leaf1 : GoodInterval (-2.8660254) (-2.2990381) := by
  intro x hx hn
  apply interval_crude (-2.58253175) 0.28349365 (-15.836145)
    ![1.6513669, (-0.143841), 2.3604456, 1.8050256, 3.3340914]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.10872469485
    · log_certificate 0.99105022728
    · log_certificate 1.15896556155
    · log_certificate 1.11942381271
    · log_certificate 1.23168199684
  · cert_num

theorem leaf2 : GoodInterval (-2.2990381) (-2.01554445) := by
  intro x hx hn
  apply interval_tangent (-2.157291275) 0.141746825 (-15.836145)
    ![0.5031396, (-1.8496559), 0.7281967, 0.593988, 1.0621887]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 1.03194588121
    · log_certificate 0.89082837229
    · log_certificate 1.04656387072
    · log_certificate 1.0378219622
    · log_certificate 1.0686399805
  · cert_num

theorem leaf3 : GoodInterval (-2.01554445) (-1.98010774375) := by
  intro x hx hn
  apply interval_crude (-1.997826096875) 0.017718353125 (-15.836145)
    ![0.0605488, (-3.9174247), 0.0902781, 0.075074, 0.1347752]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 1.0037914695
    · log_certificate 0.78283052889
    · log_certificate 1.00565832946
    · log_certificate 1.00470315025
    · log_certificate 1.00845902707
  · cert_num

theorem leaf4 : GoodInterval (-1.98010774375) (-1.9446710375) := by
  intro x hx hn
  apply interval_crude (-1.962389390625) 0.017718353125 (-15.836145)
    ![(-0.0824834), (-2.8944587), (-0.1248638), (-0.1043228), (-0.1887064)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.9948580528
    · log_certificate 0.8345157447
    · log_certificate 0.99222638455
    · log_certificate 0.99350103521
    · log_certificate 0.98827512835
  · cert_num

theorem leaf5 : GoodInterval (-1.9446710375) (-1.90923433125) := by
  intro x hx hn
  apply interval_tangent (-1.926952684375) 0.017718353125 (-15.836145)
    ![(-0.3380682), (-2.6166478), (-0.5310183), (-0.4461319), (-0.8311897)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.97909239645
    · log_certificate 0.84913211904
    · log_certificate 0.9673560567
    · log_certificate 0.97250190584
    · log_certificate 0.94937694563
  · cert_num

theorem leaf6 : GoodInterval (-1.90923433125) (-1.891515978125) := by
  intro x hx hn
  apply interval_tangent (-1.9003751546875) 0.0088591765625 (-15.836145)
    ![(-0.4919617), (-2.3063436), (-0.7965369), (-0.6698196), (-1.293837)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96972029353
    · log_certificate 0.86576092642
    · log_certificate 0.95143533444
    · log_certificate 0.95900045945
    · log_certificate 0.92231836893
  · cert_num

theorem leaf7 : GoodInterval (-1.891515978125) (-1.8826568015625) := by
  intro x hx hn
  apply interval_tangent (-1.88708638984375) 0.00442958828125 (-15.836145)
    ![(-0.5778649), (-2.1811322), (-0.9549635), (-0.8025571), (-1.5999132)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96452786518
    · log_certificate 0.87256270219
    · log_certificate 0.94206103006
    · log_certificate 0.95107741235
    · log_certificate 0.90484232679
  · cert_num

theorem leaf8 : GoodInterval (-1.8826568015625) (-1.873797625) := by
  intro x hx hn
  apply interval_tangent (-1.87822721328125) 0.00442958828125 (-15.836145)
    ![(-0.6391563), (-2.1055983), (-1.0738203), (-0.9014891), (-1.8532048)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.96084010411
    · log_certificate 0.87669169473
    · log_certificate 0.93508881139
    · log_certificate 0.94521480659
    · log_certificate 0.8906308029
  · cert_num

theorem leaf9 : GoodInterval (-1.873797625) (-1.86936803671875) := by
  intro x hx hn
  apply interval_tangent (-1.871582830859375) 0.002214794140625 (-15.836145)
    ![(-0.6875184), (-2.0524711), (-1.1717182), (-0.9824168), (-2.0841478)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95794022363
    · log_certificate 0.87960754396
    · log_certificate 0.92938482751
    · log_certificate 0.94044599826
    · log_certificate 0.87786782515
  · cert_num

theorem leaf10 : GoodInterval (-1.86936803671875) (-1.8682606396484375) := by
  intro x hx hn
  apply interval_tangent (-1.86881433818359375) 0.00055369853515625 (-15.836145)
    ![(-0.7083277), (-2.0311416), (-1.215112), (-1.0180982), (-2.1951836)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95669515437
    · log_certificate 0.88078092522
    · log_certificate 0.92686764628
    · log_certificate 0.93835105821
    · log_certificate 0.8717967431
  · cert_num

theorem leaf11 : GoodInterval (-1.8682606396484375) (-1.867153242578125) := by
  intro x hx hn
  apply interval_tangent (-1.86770694111328125) 0.00055369853515625 (-15.836145)
    ![(-0.7167654), (-2.0227356), (-1.2329431), (-1.0327229), (-2.2426914)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95619076821
    · log_certificate 0.88124378707
    · log_certificate 0.92583527979
    · log_certificate 0.93749375616
    · log_certificate 0.86921201076
  · cert_num

theorem leaf12 : GoodInterval (-1.867153242578125) (-1.8660458455078125) := by
  intro x hx hn
  apply interval_tangent (-1.86659954404296875) 0.00055369853515625 (-15.836145)
    ![(-0.7252699), (-2.0143997), (-1.2510584), (-1.0475578), (-2.2922067)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95568265798
    · log_certificate 0.8817030292
    · log_certificate 0.92478763649
    · log_certificate 0.93662493237
    · log_certificate 0.86652621294
  · cert_num

theorem leaf13 : GoodInterval (-1.8660458455078125) (-1.8649384484375) := by
  intro x hx hn
  apply interval_tangent (-1.86549214697265625) 0.00055369853515625 (-15.836145)
    ![(-0.7338422), (-2.0061326), (-1.2694677), (-1.0626089), (-2.3439211)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95517077022
    · log_certificate 0.88215871736
    · log_certificate 0.92372420507
    · log_certificate 0.93574426943
    · log_certificate 0.86372999158
  · cert_num

theorem leaf14 : GoodInterval (-1.8649384484375) (-1.862723654296875) := by
  intro x hx hn
  apply interval_tangent (-1.8638310513671875) 0.0011073970703125 (-15.836145)
    ![(-0.7468303), (-1.9938588), (-1.2976559), (-1.0856055), (-2.4261071)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95439571899
    · log_certificate 0.88283569196
    · log_certificate 0.92209825509
    · log_certificate 0.93440030195
    · log_certificate 0.85930470974
  · cert_num

theorem leaf15 : GoodInterval (-1.862723654296875) (-1.86050886015625) := by
  intro x hx hn
  apply interval_tangent (-1.8616162572265625) 0.0011073970703125 (-15.836145)
    ![(-0.7643959), (-1.9777247), (-1.3363704), (-1.1170878), (-2.545757)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.9533485106
    · log_certificate 0.88372637592
    · log_certificate 0.91986979143
    · log_certificate 0.93256354268
    · log_certificate 0.85290269442
  · cert_num

theorem leaf16 : GoodInterval (-1.86050886015625) (-1.856079271875) := by
  intro x hx hn
  apply interval_tangent (-1.858294066015625) 0.002214794140625 (-15.836145)
    ![(-0.7912963), (-1.9540012), (-1.3970652), (-1.1661925), (-2.7530084)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.95174701623
    · log_certificate 0.88503766549
    · log_certificate 0.91638694451
    · log_certificate 0.9297058518
    · log_certificate 0.84192610906
  · cert_num

theorem leaf17 : GoodInterval (-1.856079271875) (-1.8472200953125) := by
  intro x hx hn
  apply interval_tangent (-1.85164968359375) 0.00442958828125 (-15.836145)
    ![(-0.8472159), (-1.9081787), (-1.5293691), (-1.2720509), (-3.3423646)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.94842649016
    · log_certificate 0.88757596338
    · log_certificate 0.90884058997
    · log_certificate 0.92357508184
    · log_certificate 0.81147817442
  · cert_num

theorem leaf18 : GoodInterval (-1.8472200953125) (-1.84279050703125) := by
  intro x hx hn
  apply interval_crude (-1.845005301171875) 0.002214794140625 (-15.836145)
    ![(-0.886193), (-1.850176), (-1.6272815), (-1.3492214), (-4.0659239)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.94611886993
    · log_certificate 0.89079941527
    · log_certificate 0.90329589999
    · log_certificate 0.91913126015
    · log_certificate 0.77559853465
  · cert_num

theorem leaf19 : GoodInterval (-1.84279050703125) (-1.83836091875) := by
  intro x hx hn
  apply interval_crude (-1.840575712890625) 0.002214794140625 (-15.836145)
    ![(-0.926652), (-1.8223893), (-1.7348211), (-1.4326844), (-4.0338749)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.94372945329
    · log_certificate 0.89234778289
    · log_certificate 0.89724500251
    · log_certificate 0.914349153
    · log_certificate 0.77715366404
  · cert_num

theorem leaf20 : GoodInterval (-1.83836091875) (-1.820642565625) := by
  intro x hx hn
  apply interval_tangent (-1.8295017421875) 0.0088591765625 (-15.836145)
    ![(-1.0582097), (-1.7690302), (-2.1421478), (-1.7339904), (-2.995011)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.93600158769
    · log_certificate 0.89532868035
    · log_certificate 0.87469131519
    · log_certificate 0.89729158756
    · log_certificate 0.82928766004
  · cert_num

theorem leaf21 : GoodInterval (-1.820642565625) (-1.8117833890625) := by
  intro x hx hn
  apply interval_tangent (-1.81621297734375) 0.00442958828125 (-15.836145)
    ![(-1.2085513), (-1.6939776), (-2.8141057), (-2.1641931), (-2.3580196)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.9272477805
    · log_certificate 0.89953834253
    · log_certificate 0.83871727629
    · log_certificate 0.87348696804
    · log_certificate 0.86296924571
  · cert_num

theorem leaf22 : GoodInterval (-1.8117833890625) (-1.8029242125) := by
  intro x hx hn
  apply interval_tangent (-1.80735380078125) 0.00442958828125 (-15.836145)
    ![(-1.3222768), (-1.6468999), (-3.7926411), (-2.6052919), (-2.106943)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.92068041571
    · log_certificate 0.90218900248
    · log_certificate 0.78895967423
    · log_certificate 0.84973499917
    · log_certificate 0.87661801737
  · cert_num

theorem leaf23 : GoodInterval (-1.8029242125) (-1.7940650359375) := by
  intro x hx hn
  apply interval_crude (-1.79849462421875) 0.00442958828125 (-15.836145)
    ![(-1.3841537), (-1.5801948), (-3.4274458), (-2.9288229), (-1.8410873)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.91712673859
    · log_certificate 0.90595814189
    · log_certificate 0.80717453094
    · log_certificate 0.83272532646
    · log_certificate 0.89130557206
  · cert_num

theorem leaf24 : GoodInterval (-1.7940650359375) (-1.78963544765625) := by
  intro x hx hn
  apply interval_crude (-1.791850241796875) 0.002214794140625 (-15.836145)
    ![(-1.5201944), (-1.5589132), (-2.9902805), (-4.3634491), (-1.7756763)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.90936188565
    · log_certificate 0.90716395857
    · log_certificate 0.82953288037
    · log_certificate 0.7613092954
    · log_certificate 0.89495685484
  · cert_num

theorem leaf25 : GoodInterval (-1.78963544765625) (-1.785205859375) := by
  intro x hx hn
  apply interval_crude (-1.787420653515625) 0.002214794140625 (-15.836145)
    ![(-1.5955594), (-1.5380751), (-2.6877347), (-3.581138), (-1.7149689)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.9050885792
    · log_certificate 0.9083462016
    · log_certificate 0.84536785179
    · log_certificate 0.79945812432
    · log_certificate 0.8983589614
  · cert_num

theorem leaf26 : GoodInterval (-1.785205859375) (-1.78077627109375) := by
  intro x hx hn
  apply interval_tangent (-1.782991065234375) 0.002214794140625 (-15.836145)
    ![(-1.7200503), (-1.5278167), (-2.5664361), (-3.2714384), (-1.6876834)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.89807369912
    · log_certificate 0.9089287745
    · log_certificate 0.85180107771
    · log_certificate 0.81508335068
    · log_certificate 0.89989227928
  · cert_num

theorem leaf27 : GoodInterval (-1.78077627109375) (-1.7763466828125) := by
  intro x hx hn
  apply interval_tangent (-1.778561476953125) 0.002214794140625 (-15.836145)
    ![(-1.812283), (-1.5076102), (-2.3611226), (-2.8445987), (-1.6358955)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.89291160684
    · log_certificate 0.91007739148
    · log_certificate 0.86280189984
    · log_certificate 0.83712036061
    · log_certificate 0.90280971895
  · cert_num

theorem leaf28 : GoodInterval (-1.7763466828125) (-1.774131888671875) := by
  intro x hx hn
  apply interval_tangent (-1.7752392857421875) 0.0011073970703125 (-15.836145)
    ![(-1.8873378), (-1.4927189), (-2.2318311), (-2.613383), (-1.6003979)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88873283428
    · log_certificate 0.91092480048
    · log_certificate 0.86980220499
    · log_certificate 0.84930540212
    · log_certificate 0.90481491613
  · cert_num

theorem leaf29 : GoodInterval (-1.774131888671875) (-1.7730244916015625) := by
  intro x hx hn
  apply interval_tangent (-1.77357819013671875) 0.00055369853515625 (-15.836145)
    ![(-1.9270322), (-1.4853556), (-2.1732722), (-2.515256), (-1.5836318)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88653070974
    · log_certificate 0.91134411024
    · log_certificate 0.87299145392
    · log_certificate 0.85453014421
    · log_certificate 0.90576355166
  · cert_num

theorem leaf30 : GoodInterval (-1.7730244916015625) (-1.77247079306640625) := by
  intro x hx hn
  apply interval_tangent (-1.772747642333984375) 0.000276849267578125 (-15.836145)
    ![(-1.9474719), (-1.4816941), (-2.1453069), (-2.4696064), (-1.5754817)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88539890647
    · log_certificate 0.91155268951
    · log_certificate 0.8745186299
    · log_certificate 0.8569716855
    · log_certificate 0.90622504816
  · cert_num

theorem leaf31 : GoodInterval (-1.77247079306640625) (-1.77191709453125) := by
  intro x hx hn
  apply interval_tangent (-1.772193943798828125) 0.000276849267578125 (-15.836145)
    ![(-1.9613287), (-1.4792606), (-2.1271163), (-2.4403002), (-1.5701324)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88463243869
    · log_certificate 0.91169134152
    · log_certificate 0.87551344647
    · log_certificate 0.85854278538
    · log_certificate 0.90652807817
  · cert_num

theorem leaf32 : GoodInterval (-1.77191709453125) (-1.77136339599609375) := by
  intro x hx hn
  apply interval_tangent (-1.771640245263671875) 0.000276849267578125 (-15.836145)
    ![(-1.9753759), (-1.476833), (-2.1092726), (-2.4118354), (-1.5648493)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88385611648
    · log_certificate 0.91182967838
    · log_certificate 0.87649039108
    · log_certificate 0.86007153538
    · log_certificate 0.9068274575
  · cert_num

theorem leaf33 : GoodInterval (-1.77136339599609375) (-1.7708096974609375) := by
  intro x hx hn
  apply interval_tangent (-1.771086546728515625) 0.000276849267578125 (-15.836145)
    ![(-1.9896187), (-1.4744112), (-2.0917631), (-2.384165), (-1.5596313)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88306967994
    · log_certificate 0.91196770565
    · log_certificate 0.87745009789
    · log_certificate 0.86156023
    · log_certificate 0.90712324483
  · cert_num

theorem leaf34 : GoodInterval (-1.7708096974609375) (-1.769702300390625) := by
  intro x hx hn
  apply interval_tangent (-1.77025599892578125) 0.00055369853515625 (-15.836145)
    ![(-2.011362), (-1.4707896), (-2.0660997), (-2.3440562), (-1.5519245)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.88187044192
    · log_certificate 0.9121741529
    · log_certificate 0.87885862425
    · log_certificate 0.86372269849
    · log_certificate 0.90756028867
  · cert_num

theorem leaf35 : GoodInterval (-1.769702300390625) (-1.76748750625) := by
  intro x hx hn
  apply interval_tangent (-1.7685949033203125) 0.0011073970703125 (-15.836145)
    ![(-2.0562882), (-1.4635854), (-2.0168022), (-2.2684043), (-1.5369333)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.87939772212
    · log_certificate 0.9125849632
    · log_certificate 0.88157064592
    · log_certificate 0.86781625999
    · log_certificate 0.90841102577
  · cert_num

theorem leaf36 : GoodInterval (-1.76748750625) (-1.76305791796875) := by
  intro x hx hn
  apply interval_tangent (-1.765272712109375) 0.002214794140625 (-15.836145)
    ![(-2.1525478), (-1.4493309), (-1.9254373), (-2.1325087), (-1.5085628)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.87412295057
    · log_certificate 0.91339835312
    · log_certificate 0.88661908464
    · log_certificate 0.87521842626
    · log_certificate 0.91002320936
  · cert_num

theorem leaf37 : GoodInterval (-1.76305791796875) (-1.7586283296875) := by
  intro x hx hn
  apply interval_tangent (-1.760843123828125) 0.002214794140625 (-15.836145)
    ![(-2.2969161), (-1.4306355), (-1.8162159), (-1.9762471), (-1.4738461)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.86627119931
    · log_certificate 0.91446624862
    · log_certificate 0.89269215056
    · log_certificate 0.88380799182
    · log_certificate 0.91199991578
  · cert_num

theorem leaf38 : GoodInterval (-1.7586283296875) (-1.749769153125) := by
  intro x hx hn
  apply interval_tangent (-1.75419874140625) 0.00442958828125 (-15.836145)
    ![(-2.5611845), (-1.4032319), (-1.6736184), (-1.7802972), (-1.4277858)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x)
  · intro i
    fin_cases i <;> cert_num
  · intro i
    fin_cases i
    · log_certificate 0.852080706
    · log_certificate 0.91603381985
    · log_certificate 0.90068368864
    · log_certificate 0.89469842302
    · log_certificate 0.91462913528
  · cert_num

theorem leaf39 : GoodInterval (-1.749769153125) (-1.7409099765625) := by
  intro x hx hn
  apply interval_crude (-1.74533956484375) 0.00442958828125 (-15.836145)
    ![(-2.7855995), (-1.3505796), (-1.441975), (-1.4768244), (-1.3523754)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.84021289838
    · log_certificate 0.9190532407
    · log_certificate 0.91381837885
    · log_certificate 0.91183016849
    · log_certificate 0.91895009425
  · cert_num

theorem leaf40 : GoodInterval (-1.7409099765625) (-1.7320508) := by
  intro x hx hn
  apply interval_crude (-1.73648038828125) 0.00442958828125 (-15.836145)
    ![(-3.4812948), (-1.3169578), (-1.3163414), (-1.3168113), (-1.3151884)]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_left x) hn
  · intro i
    fin_cases i
    · log_certificate 0.80446250089
    · log_certificate 0.92098653528
    · log_certificate 0.92102201697
    · log_certificate 0.9209949681
    · log_certificate 0.92108839051
  · cert_num

theorem leaf41 : GoodInterval (-1.7320508) (-0.2990381) := by
  intro x hx hn
  apply interval_crude (-1.01554445) 0.71650635 0
    ![1.3705051, 0.531194, 1.133026, 1.7295828, 2.2781862]
    (abs_sub_le_of_mem hx (by norm_num) (by norm_num))
    (by simpa [tailPenalty] using phi_lower_right (x := x) (split_bound.le.trans (by linarith [hx.1]))) hn
  · intro i
    fin_cases i
    · log_certificate 1.08943211901
    · log_certificate 1.03375688236
    · log_certificate 1.0733816925
    · log_certificate 1.114157958
    · log_certificate 1.15302236404
  · cert_num

end FormalChemResearch.MoharMedians.D4
