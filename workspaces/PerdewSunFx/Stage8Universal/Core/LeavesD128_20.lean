import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_0 : Nat := baseWord 20 0
theorem init20_0 : initialOK (boxAt 20 0) (cachedGrid 20 0) base20_0 = true ∧
    basicTree 20 0 base20_0 = true := by constructor <;> decide +kernel
theorem prep20_0 : Prepared 20 0 := Or.inr ⟨base20_0,init20_0⟩
def base20_1 : Nat := baseWord 20 1
theorem init20_1 : initialOK (boxAt 20 1) (cachedGrid 20 1) base20_1 = true ∧
    basicTree 20 1 base20_1 = true := by constructor <;> decide +kernel
theorem prep20_1 : Prepared 20 1 := Or.inr ⟨base20_1,init20_1⟩
def base20_2 : Nat := baseWord 20 2
theorem init20_2 : initialOK (boxAt 20 2) (cachedGrid 20 2) base20_2 = true ∧
    basicTree 20 2 base20_2 = true := by constructor <;> decide +kernel
theorem prep20_2 : Prepared 20 2 := Or.inr ⟨base20_2,init20_2⟩
def base20_3 : Nat := baseWord 20 3
theorem init20_3 : initialOK (boxAt 20 3) (cachedGrid 20 3) base20_3 = true ∧
    basicTree 20 3 base20_3 = true := by constructor <;> decide +kernel
theorem prep20_3 : Prepared 20 3 := Or.inr ⟨base20_3,init20_3⟩
def base20_4 : Nat := baseWord 20 4
theorem init20_4 : initialOK (boxAt 20 4) (cachedGrid 20 4) base20_4 = true ∧
    basicTree 20 4 base20_4 = true := by constructor <;> decide +kernel
theorem prep20_4 : Prepared 20 4 := Or.inr ⟨base20_4,init20_4⟩
theorem prep20_5 : Prepared 20 5 := Or.inl (by decide +kernel)
theorem prep20_6 : Prepared 20 6 := Or.inl (by decide +kernel)
theorem prep20_7 : Prepared 20 7 := Or.inl (by decide +kernel)
theorem prep20_8 : Prepared 20 8 := Or.inl (by decide +kernel)
theorem prep20_9 : Prepared 20 9 := Or.inl (by decide +kernel)
theorem prep20_10 : Prepared 20 10 := Or.inl (by decide +kernel)
theorem prep20_11 : Prepared 20 11 := Or.inl (by decide +kernel)
theorem prep20_12 : Prepared 20 12 := Or.inl (by decide +kernel)
theorem prep20_13 : Prepared 20 13 := Or.inl (by decide +kernel)
theorem prep20_14 : Prepared 20 14 := Or.inl (by decide +kernel)
theorem prep20_15 : Prepared 20 15 := Or.inl (by decide +kernel)
theorem prep20_16 : Prepared 20 16 := Or.inl (by decide +kernel)
theorem prep20_17 : Prepared 20 17 := Or.inl (by decide +kernel)
theorem prep20_18 : Prepared 20 18 := Or.inl (by decide +kernel)
theorem prep20_19 : Prepared 20 19 := Or.inl (by decide +kernel)
theorem prep20_20 : Prepared 20 20 := Or.inl (by decide +kernel)
theorem prep20_21 : Prepared 20 21 := Or.inl (by decide +kernel)
theorem prep20_22 : Prepared 20 22 := Or.inl (by decide +kernel)
theorem prep20_23 : Prepared 20 23 := Or.inl (by decide +kernel)
theorem prep20_24 : Prepared 20 24 := Or.inl (by decide +kernel)
theorem prep20_25 : Prepared 20 25 := Or.inl (by decide +kernel)
theorem prep20_26 : Prepared 20 26 := Or.inl (by decide +kernel)
theorem prep20_27 : Prepared 20 27 := Or.inl (by decide +kernel)
theorem prep20_28 : Prepared 20 28 := Or.inl (by decide +kernel)
theorem prep20_29 : Prepared 20 29 := Or.inl (by decide +kernel)
theorem prep20_30 : Prepared 20 30 := Or.inl (by decide +kernel)
theorem prep20_31 : Prepared 20 31 := Or.inl (by decide +kernel)
theorem prep20_32 : Prepared 20 32 := Or.inl (by decide +kernel)
theorem prep20_33 : Prepared 20 33 := Or.inl (by decide +kernel)
theorem prep20_34 : Prepared 20 34 := Or.inl (by decide +kernel)
theorem prep20_35 : Prepared 20 35 := Or.inl (by decide +kernel)
theorem prep20_36 : Prepared 20 36 := Or.inl (by decide +kernel)
theorem prep20_37 : Prepared 20 37 := Or.inl (by decide +kernel)
theorem prep20_38 : Prepared 20 38 := Or.inl (by decide +kernel)
theorem prep20_39 : Prepared 20 39 := Or.inl (by decide +kernel)
theorem prep20_40 : Prepared 20 40 := Or.inl (by decide +kernel)
theorem prep20_41 : Prepared 20 41 := Or.inl (by decide +kernel)
theorem prep20_42 : Prepared 20 42 := Or.inl (by decide +kernel)
theorem prep20_43 : Prepared 20 43 := Or.inl (by decide +kernel)
theorem prep20_44 : Prepared 20 44 := Or.inl (by decide +kernel)
theorem prep20_45 : Prepared 20 45 := Or.inl (by decide +kernel)
theorem prep20_46 : Prepared 20 46 := Or.inl (by decide +kernel)
theorem prep20_47 : Prepared 20 47 := Or.inl (by decide +kernel)
theorem prep20_48 : Prepared 20 48 := Or.inl (by decide +kernel)
theorem prep20_49 : Prepared 20 49 := Or.inl (by decide +kernel)

theorem prep20 : ∀ j < 50, Prepared 20 j := by
  have h : Segment (Prepared 20) 0 50 :=
    ⟨prep20_0, prep20_1, prep20_2, prep20_3, prep20_4,
     prep20_5, prep20_6, prep20_7, prep20_8, prep20_9,
     prep20_10, prep20_11, prep20_12, prep20_13, prep20_14,
     prep20_15, prep20_16, prep20_17, prep20_18, prep20_19,
     prep20_20, prep20_21, prep20_22, prep20_23, prep20_24,
     prep20_25, prep20_26, prep20_27, prep20_28, prep20_29,
     prep20_30, prep20_31, prep20_32, prep20_33, prep20_34,
     prep20_35, prep20_36, prep20_37, prep20_38, prep20_39,
     prep20_40, prep20_41, prep20_42, prep20_43, prep20_44,
     prep20_45, prep20_46, prep20_47, prep20_48, prep20_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr20_0_0 : Plan (.leaf .profile) (((boxAt 20 0).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false base20_0)) :=
  .profile ⟨120765478424,243407129456,758995187487323224335591570647730,275735746551830681552846042147506,213802118523543360278601030675122,112168754401161587646909902203570,92008174462124148271686421555890,60656507742417864737619025832626⟩ ⟨1253283302,4382739213,6480783051988307055287940219288,-7302463708605079034804720828008,43990549933753288047160155505048,7066702964808058516627016450456,19866363132607796455497355559320,49986600647452979506287068119448⟩ (by decide +kernel)
theorem pr20_0_1 : Plan (.leaf .profile) ((((boxAt 20 0).child true true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true true base20_0))) :=
  .profile ⟨80510318949,121234521576,2324197190059516449560892297507726,1808045652046638336017525081174926,1402913547736528572652587061146510,1127160450956437631207784650175374,912373595246389275774078194348942,751897933315486003167218422838158⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem pr20_0_2 : Plan (.leaf .profile) ((((boxAt 20 0).child true true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide true true base20_0))) :=
  .profile ⟨80823014383,121703564728,2304505051720221589070868450654447,1789518202555371731829540121229551,1387788293166731346668604610066671,1113792762943682268347364510808303,901704042670184941407633292409071,742671449460693535458772683340015⟩ ⟨835522201,1722326455,11254118446630573428149020805048,-1303484060911672851972951619656,4628322843866496569640366393272,8523399969867703453479827687352,9624520857249102981595220953016,10265063224564841742255376058296⟩ (by decide +kernel)
theorem pr20_0_3 : Plan (.leaf .profile) (((((boxAt 20 0).child true true).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base20_0)))) :=
  .profile ⟨69008844813,80823014384,3109471270081792173610852446839875,2943304890760346430319652163757123,2774335954220295893416391326245955,2609893905156497503384891943756867,2452846579034138400770421082235971,2304505051657440253728547141526595⟩ ⟨984186545,1460913071,8989118130352925928026117960302,8970146423473577141109431661166,3404243035978214458069607707246,6320972650503161613941625778798,7538518175044257964029220680302,8517228075246605150004299887214⟩ (by decide +kernel)
theorem pr20_0_4 : Plan (.leaf .profile) (((((boxAt 20 0).child true true).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base20_0)))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨861163227,1252211204,10747405279052968051828603601871,5447849791526877325002606494671,10300108127151644971380557333455,11151633429070560038097082762191,1528507477905122851749787714511,6474928385672380156279532143567⟩ (by decide +kernel)
theorem pr20_0_5 : Plan (.leaf .profile) ((((boxAt 20 0).child true true).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true true base20_0))) :=
  .profile ⟨60617260787,81135709819,3651040350352751599745580427474850,3429701547698437668069164248037282,3125920060001802855614736395499426,2823712563018824301662466691659682,2540900031747458579776714428741538,2284934880966136833499782905952162⟩ ⟨626641651,1148217637,11974883650215983665422048854169,6563984148716488517983436177561,13128255512185655388739757310105,-4459039634696582017972295794535,18912632999277004506415443378329,4389677943659911520688886415513⟩ (by decide +kernel)
theorem plan20_0 : Plan (treeAt 20 0) (boxAt 20 0) base20_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) pr20_0_0) (.fork (.fork pr20_0_1 pr20_0_2) (.fork (.fork pr20_0_3 pr20_0_4) pr20_0_5)))

theorem pr20_1_0 : Plan (.leaf .profile) (boxAt 20 1) base20_1 :=
  .profile ⟨30163074039,60851782364,2007354442256309919732895678645033,2622661168895152184884002943845161,3643825932777339813708476756968233,4241772656824869866225926754190121,3945997457278028726757549557072681,3638285585195518365666696576811817⟩ ⟨313027179,1095684804,13718293143036928555368939579220,1037312704662209388388384827220,2207285336563645809418838009684,5377938841609912564199464953684,7211050347417793920854153553748,10918491799433300156684856780628⟩ (by decide +kernel)
theorem plan20_1 : Plan (treeAt 20 1) (boxAt 20 1) base20_1 :=
  pr20_1_0

theorem pr20_3_0 : Plan (.leaf .profile) (boxAt 20 3) base20_3 :=
  .profile ⟨15018198786,20233312539,610929193224050041945280410184826,702907945821121025796480002321530,748569541439282980662520515292282,822349018406639223695021843836026,951905562374983803066227154381946,1049851026739573194204315457318010⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan20_3 : Plan (treeAt 20 3) (boxAt 20 3) base20_3 :=
  pr20_3_0

theorem pr20_4_0 : Plan (.leaf .profile) (boxAt 20 4) base20_4 :=
  .profile ⟨11973214285,15134857677,378728334831015849257570894517283,416276264936875035542067139220515,442090636165540796836417650463779,521013778368772893976627114316835,564956614059523880296620804707363,621155092618495247446904132768803⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan20_4 : Plan (treeAt 20 4) (boxAt 20 4) base20_4 :=
  pr20_4_0

end Stage8Universal.D128.Candidate
