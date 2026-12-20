import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_0 : Nat := baseWord 23 0
theorem init23_0 : initialOK (boxAt 23 0) (cachedGrid 23 0) base23_0 = true ∧
    basicTree 23 0 base23_0 = true := by constructor <;> decide +kernel
theorem prep23_0 : Prepared 23 0 := Or.inr ⟨base23_0,init23_0⟩
theorem prep23_1 : Prepared 23 1 := Or.inl (by decide +kernel)
theorem prep23_2 : Prepared 23 2 := Or.inl (by decide +kernel)
theorem prep23_3 : Prepared 23 3 := Or.inl (by decide +kernel)
theorem prep23_4 : Prepared 23 4 := Or.inl (by decide +kernel)
theorem prep23_5 : Prepared 23 5 := Or.inl (by decide +kernel)
theorem prep23_6 : Prepared 23 6 := Or.inl (by decide +kernel)
theorem prep23_7 : Prepared 23 7 := Or.inl (by decide +kernel)
theorem prep23_8 : Prepared 23 8 := Or.inl (by decide +kernel)
theorem prep23_9 : Prepared 23 9 := Or.inl (by decide +kernel)
theorem prep23_10 : Prepared 23 10 := Or.inl (by decide +kernel)
theorem prep23_11 : Prepared 23 11 := Or.inl (by decide +kernel)
theorem prep23_12 : Prepared 23 12 := Or.inl (by decide +kernel)
theorem prep23_13 : Prepared 23 13 := Or.inl (by decide +kernel)
theorem prep23_14 : Prepared 23 14 := Or.inl (by decide +kernel)
theorem prep23_15 : Prepared 23 15 := Or.inl (by decide +kernel)
theorem prep23_16 : Prepared 23 16 := Or.inl (by decide +kernel)
theorem prep23_17 : Prepared 23 17 := Or.inl (by decide +kernel)
theorem prep23_18 : Prepared 23 18 := Or.inl (by decide +kernel)
theorem prep23_19 : Prepared 23 19 := Or.inl (by decide +kernel)
theorem prep23_20 : Prepared 23 20 := Or.inl (by decide +kernel)
theorem prep23_21 : Prepared 23 21 := Or.inl (by decide +kernel)
theorem prep23_22 : Prepared 23 22 := Or.inl (by decide +kernel)
theorem prep23_23 : Prepared 23 23 := Or.inl (by decide +kernel)
theorem prep23_24 : Prepared 23 24 := Or.inl (by decide +kernel)
theorem prep23_25 : Prepared 23 25 := Or.inl (by decide +kernel)
theorem prep23_26 : Prepared 23 26 := Or.inl (by decide +kernel)
theorem prep23_27 : Prepared 23 27 := Or.inl (by decide +kernel)
theorem prep23_28 : Prepared 23 28 := Or.inl (by decide +kernel)
theorem prep23_29 : Prepared 23 29 := Or.inl (by decide +kernel)
theorem prep23_30 : Prepared 23 30 := Or.inl (by decide +kernel)
theorem prep23_31 : Prepared 23 31 := Or.inl (by decide +kernel)
theorem prep23_32 : Prepared 23 32 := Or.inl (by decide +kernel)
theorem prep23_33 : Prepared 23 33 := Or.inl (by decide +kernel)
theorem prep23_34 : Prepared 23 34 := Or.inl (by decide +kernel)
theorem prep23_35 : Prepared 23 35 := Or.inl (by decide +kernel)
theorem prep23_36 : Prepared 23 36 := Or.inl (by decide +kernel)
theorem prep23_37 : Prepared 23 37 := Or.inl (by decide +kernel)
theorem prep23_38 : Prepared 23 38 := Or.inl (by decide +kernel)
theorem prep23_39 : Prepared 23 39 := Or.inl (by decide +kernel)
theorem prep23_40 : Prepared 23 40 := Or.inl (by decide +kernel)
theorem prep23_41 : Prepared 23 41 := Or.inl (by decide +kernel)
theorem prep23_42 : Prepared 23 42 := Or.inl (by decide +kernel)
theorem prep23_43 : Prepared 23 43 := Or.inl (by decide +kernel)
theorem prep23_44 : Prepared 23 44 := Or.inl (by decide +kernel)
theorem prep23_45 : Prepared 23 45 := Or.inl (by decide +kernel)
theorem prep23_46 : Prepared 23 46 := Or.inl (by decide +kernel)
theorem prep23_47 : Prepared 23 47 := Or.inl (by decide +kernel)
theorem prep23_48 : Prepared 23 48 := Or.inl (by decide +kernel)
theorem prep23_49 : Prepared 23 49 := Or.inl (by decide +kernel)

theorem prep23 : ∀ j < 50, Prepared 23 j := by
  have h : Segment (Prepared 23) 0 50 :=
    ⟨prep23_0, prep23_1, prep23_2, prep23_3, prep23_4,
     prep23_5, prep23_6, prep23_7, prep23_8, prep23_9,
     prep23_10, prep23_11, prep23_12, prep23_13, prep23_14,
     prep23_15, prep23_16, prep23_17, prep23_18, prep23_19,
     prep23_20, prep23_21, prep23_22, prep23_23, prep23_24,
     prep23_25, prep23_26, prep23_27, prep23_28, prep23_29,
     prep23_30, prep23_31, prep23_32, prep23_33, prep23_34,
     prep23_35, prep23_36, prep23_37, prep23_38, prep23_39,
     prep23_40, prep23_41, prep23_42, prep23_43, prep23_44,
     prep23_45, prep23_46, prep23_47, prep23_48, prep23_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr23_0_0 : Plan (.leaf .profile) (((((((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))))))))))))) :=
  .profile ⟨1180287109088319,2360574218176639,386234852947494240256,386234852947494240256,386234852947494240256,386234852947494240256,386234852947494240256,386234852947494240256⟩ ⟨0,4672360225141,738165136229515233095208114,738165136229515233095208114,738165136229515233095208114,738165136229515233095208114,738165136229515233095208114,738165136229515233095208114⟩ (by decide +kernel)
theorem pr23_0_1 : Plan (.leaf .profile) ((((((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))))))))))))) :=
  .profile ⟨1006094409005628,2014524998123828,386234853018447220132,386234853018447220132,386234853018447220132,386234853018447220132,386234853018447220132,386234853018447220132⟩ ⟨0,2336180112571,8867811644638822799572027582,8867811644638822799572027582,8867811644638822799572027582,8867811644638822799572027582,8867811644638822799572027582,8867811644638822799572027582⟩ (by decide +kernel)
theorem pr23_0_2 : Plan (.leaf .profile) (((((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))))))))))) :=
  .profile ⟨503047204502814,1007262499061914,386234856748998747522,386234856748998747522,386234856748998747522,386234856748998747522,386234856748998747522,386234856748998747522⟩ ⟨0,1168090056286,131908813932046610480134110923,131908813932046610480134110923,131908813932046610480134110923,131908813932046610480134110923,131908813932046610480134110923,131908813932046610480134110923⟩ (by decide +kernel)
theorem pr23_0_3 : Plan (.leaf .profile) ((((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))))))))))) :=
  .profile ⟨251523602251407,503631249530957,386238142034841057177,386238142034841057177,386238142034841057177,386238142034841057177,386238142034841057177,386238142034841057177⟩ ⟨0,584045028143,2059166236423040918769846842001,2059166236423040918769846842001,2059166236423040918769846842001,2059166236423040918769846842001,2059166236423040918769846842001,2059166236423040918769846842001⟩ (by decide +kernel)
theorem pr23_0_4 : Plan (.leaf .profile) (((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))))))))) :=
  .profile ⟨125761801125703,251815624765479,388738879830002569507,388738879830002569507,388738879830002569507,388738879830002569507,388738879830002569507,388738879830002569507⟩ ⟨0,292022514072,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152⟩ (by decide +kernel)
theorem pr23_0_5 : Plan (.leaf .profile) ((((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))))))))) :=
  .profile ⟨62880900562851,125907812382740,5877858124734921297043,5877858124734921297043,5877858124734921297043,5877858124734921297043,5877858124734921297043,5877858124734921297043⟩ ⟨0,146011257036,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152⟩ (by decide +kernel)
theorem pr23_0_6 : Plan (.leaf .profile) (((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))))))) :=
  .profile ⟨31440450281425,62953906191370,81598242264147183129154,81598242264147183129154,81598242264147183129154,81598242264147183129154,81598242264147183129154,81598242264147183129154⟩ ⟨0,73005628518,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152⟩ (by decide +kernel)
theorem pr23_0_7 : Plan (.leaf .profile) ((((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))))))) :=
  .profile ⟨15720225140712,31476953095685,1191471798353836877459765,1191471798353836877459765,1191471798353836877459765,1191471798353836877459765,1191471798353836877459765,1191471798353836877459765⟩ ⟨0,36502814259,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152⟩ (by decide +kernel)
theorem pr23_0_8 : Plan (.leaf .profile) (((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))))) :=
  .profile ⟨7860112570356,15738476547843,13439651119977835103889806,13439651119977835103889806,13439651119977835103889806,13439651119977835103889806,13439651119977835103889806,13439651119977835103889806⟩ ⟨0,18251407130,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152,3478031446324584616550991921152⟩ (by decide +kernel)
theorem pr23_0_9 : Plan (.leaf .profile) ((((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))))) :=
  .profile ⟨3930056285178,7869238273922,1424323963465204978503975930,403873111740071649445479418,256578664022350395156530170,205887620191083829521613818,164038553724382784335971322,138055284125402940649571322⟩ ⟨0,9125703565,4865830795655663187728433309873,4304787248775810710262979651761,-19344133717172460336560391952207,90717864661830551459447110527153,102755602014871439000835941886129,211257733724157719044721398409393⟩ (by decide +kernel)
theorem pr23_0_10 : Plan (.leaf .profile) (((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))))) :=
  .profile ⟨1965028142589,3934619136961,17199835127479255988995084657,4419219462773298285114544497,4577681949347594851001291121,2402979628110455595962978673,1809337697393201325189353841,1419556402810824719560069489⟩ ⟨0,4562851783,3545451203031018035552322497538,13285337750739323890967554993154,-33270304939018284197398297269246,67724300890177842812818890337282,-8603265295667817765285780345854,54152311418295937384876372569090⟩ (by decide +kernel)
theorem pr23_0_11 : Plan (.leaf .profile) ((((((boxAt 23 0).child true false).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))))) :=
  .profile ⟨982514071294,1967309568481,257820590867192882016769197927,66241424600332817489440458599,66706149796203319623615170407,27598115423808611296200542055,26481020090353770779950368615,15852232324217128054478260071⟩ ⟨0,2281425892,4865830793911699839517305730791,4305217887135450800312616875751,7967179658308461776321600943847,-4969707089374710831857041803545,8682930001216306202200399804135,15127990937229649276611730994919⟩ (by decide +kernel)
theorem pr23_0_12 : Plan (.leaf .profile) (((((boxAt 23 0).child true false).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0)))) :=
  .profile ⟨491257035647,983654784241,4015993904036120765223898925443,1047311660522389427286981429635,1028545452906162653674540059011,437825229057310201394305124739,393871385115705513746297735555,251107026681171193135534393731⟩ ⟨0,1140712946,4865830793911697562011523223879,2799528018262262097496015769927,11900645311888236970745536844103,-8593514946124900238533798522553,14963238319791392697818315624775,6372865538420092276067570684231⟩ (by decide +kernel)
theorem pr23_0_13 : Plan (.leaf .profile) ((((boxAt 23 0).child true false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true false base23_0))) :=
  .profile ⟨245628517823,491827392121,60112193900120137040878256204507,16097121668900721060333241445083,16454151685427574182090046647003,6119835247984637051716588219099,6569091235006250946285724707547,3745028138175607656143232117467⟩ ⟨0,570356473,4865830795891651963154666783567,4865695414116712984589633225551,4865742963448294086103854121807,18571556024766287499374500676431,-14389534519508484869921188445361,16864426357347773646736098755407⟩ (by decide +kernel)
theorem plan23_0 : Plan (treeAt 23 0) (boxAt 23 0) base23_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) pr23_0_0) pr23_0_1) pr23_0_2) pr23_0_3) pr23_0_4) pr23_0_5) pr23_0_6) pr23_0_7) pr23_0_8) pr23_0_9) pr23_0_10) pr23_0_11) pr23_0_12) pr23_0_13) (.simple _ _)) (.simple _ _))

end Stage8Universal.D128.Candidate
