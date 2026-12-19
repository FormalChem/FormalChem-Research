import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_0 : Nat := baseWord 5 0
theorem init5_0 : initialOK (boxAt 5 0) (cachedGrid 5 0) base5_0 = true ∧
    basicTree 5 0 base5_0 = true := by constructor <;> decide +kernel
theorem prep5_0 : Prepared 5 0 := Or.inr ⟨base5_0,init5_0⟩
def base5_1 : Nat := baseWord 5 1
theorem init5_1 : initialOK (boxAt 5 1) (cachedGrid 5 1) base5_1 = true ∧
    basicTree 5 1 base5_1 = true := by constructor <;> decide +kernel
theorem prep5_1 : Prepared 5 1 := Or.inr ⟨base5_1,init5_1⟩
def base5_2 : Nat := baseWord 5 2
theorem init5_2 : initialOK (boxAt 5 2) (cachedGrid 5 2) base5_2 = true ∧
    basicTree 5 2 base5_2 = true := by constructor <;> decide +kernel
theorem prep5_2 : Prepared 5 2 := Or.inr ⟨base5_2,init5_2⟩
def base5_3 : Nat := baseWord 5 3
theorem init5_3 : initialOK (boxAt 5 3) (cachedGrid 5 3) base5_3 = true ∧
    basicTree 5 3 base5_3 = true := by constructor <;> decide +kernel
theorem prep5_3 : Prepared 5 3 := Or.inr ⟨base5_3,init5_3⟩
def base5_4 : Nat := baseWord 5 4
theorem init5_4 : initialOK (boxAt 5 4) (cachedGrid 5 4) base5_4 = true ∧
    basicTree 5 4 base5_4 = true := by constructor <;> decide +kernel
theorem prep5_4 : Prepared 5 4 := Or.inr ⟨base5_4,init5_4⟩
def base5_5 : Nat := baseWord 5 5
theorem init5_5 : initialOK (boxAt 5 5) (cachedGrid 5 5) base5_5 = true ∧
    basicTree 5 5 base5_5 = true := by constructor <;> decide +kernel
theorem prep5_5 : Prepared 5 5 := Or.inr ⟨base5_5,init5_5⟩
def base5_6 : Nat := baseWord 5 6
theorem init5_6 : initialOK (boxAt 5 6) (cachedGrid 5 6) base5_6 = true ∧
    basicTree 5 6 base5_6 = true := by constructor <;> decide +kernel
theorem prep5_6 : Prepared 5 6 := Or.inr ⟨base5_6,init5_6⟩
def base5_7 : Nat := baseWord 5 7
theorem init5_7 : initialOK (boxAt 5 7) (cachedGrid 5 7) base5_7 = true ∧
    basicTree 5 7 base5_7 = true := by constructor <;> decide +kernel
theorem prep5_7 : Prepared 5 7 := Or.inr ⟨base5_7,init5_7⟩
def base5_8 : Nat := baseWord 5 8
theorem init5_8 : initialOK (boxAt 5 8) (cachedGrid 5 8) base5_8 = true ∧
    basicTree 5 8 base5_8 = true := by constructor <;> decide +kernel
theorem prep5_8 : Prepared 5 8 := Or.inr ⟨base5_8,init5_8⟩
def base5_9 : Nat := baseWord 5 9
theorem init5_9 : initialOK (boxAt 5 9) (cachedGrid 5 9) base5_9 = true ∧
    basicTree 5 9 base5_9 = true := by constructor <;> decide +kernel
theorem prep5_9 : Prepared 5 9 := Or.inr ⟨base5_9,init5_9⟩
def base5_10 : Nat := baseWord 5 10
theorem init5_10 : initialOK (boxAt 5 10) (cachedGrid 5 10) base5_10 = true ∧
    basicTree 5 10 base5_10 = true := by constructor <;> decide +kernel
theorem prep5_10 : Prepared 5 10 := Or.inr ⟨base5_10,init5_10⟩
def base5_11 : Nat := baseWord 5 11
theorem init5_11 : initialOK (boxAt 5 11) (cachedGrid 5 11) base5_11 = true ∧
    basicTree 5 11 base5_11 = true := by constructor <;> decide +kernel
theorem prep5_11 : Prepared 5 11 := Or.inr ⟨base5_11,init5_11⟩
def base5_12 : Nat := baseWord 5 12
theorem init5_12 : initialOK (boxAt 5 12) (cachedGrid 5 12) base5_12 = true ∧
    basicTree 5 12 base5_12 = true := by constructor <;> decide +kernel
theorem prep5_12 : Prepared 5 12 := Or.inr ⟨base5_12,init5_12⟩
def base5_13 : Nat := baseWord 5 13
theorem init5_13 : initialOK (boxAt 5 13) (cachedGrid 5 13) base5_13 = true ∧
    basicTree 5 13 base5_13 = true := by constructor <;> decide +kernel
theorem prep5_13 : Prepared 5 13 := Or.inr ⟨base5_13,init5_13⟩
def base5_14 : Nat := baseWord 5 14
theorem init5_14 : initialOK (boxAt 5 14) (cachedGrid 5 14) base5_14 = true ∧
    basicTree 5 14 base5_14 = true := by constructor <;> decide +kernel
theorem prep5_14 : Prepared 5 14 := Or.inr ⟨base5_14,init5_14⟩
def base5_15 : Nat := baseWord 5 15
theorem init5_15 : initialOK (boxAt 5 15) (cachedGrid 5 15) base5_15 = true ∧
    basicTree 5 15 base5_15 = true := by constructor <;> decide +kernel
theorem prep5_15 : Prepared 5 15 := Or.inr ⟨base5_15,init5_15⟩
def base5_16 : Nat := baseWord 5 16
theorem init5_16 : initialOK (boxAt 5 16) (cachedGrid 5 16) base5_16 = true ∧
    basicTree 5 16 base5_16 = true := by constructor <;> decide +kernel
theorem prep5_16 : Prepared 5 16 := Or.inr ⟨base5_16,init5_16⟩
def base5_17 : Nat := baseWord 5 17
theorem init5_17 : initialOK (boxAt 5 17) (cachedGrid 5 17) base5_17 = true ∧
    basicTree 5 17 base5_17 = true := by constructor <;> decide +kernel
theorem prep5_17 : Prepared 5 17 := Or.inr ⟨base5_17,init5_17⟩
def base5_18 : Nat := baseWord 5 18
theorem init5_18 : initialOK (boxAt 5 18) (cachedGrid 5 18) base5_18 = true ∧
    basicTree 5 18 base5_18 = true := by constructor <;> decide +kernel
theorem prep5_18 : Prepared 5 18 := Or.inr ⟨base5_18,init5_18⟩
def base5_19 : Nat := baseWord 5 19
theorem init5_19 : initialOK (boxAt 5 19) (cachedGrid 5 19) base5_19 = true ∧
    basicTree 5 19 base5_19 = true := by constructor <;> decide +kernel
theorem prep5_19 : Prepared 5 19 := Or.inr ⟨base5_19,init5_19⟩
def base5_20 : Nat := baseWord 5 20
theorem init5_20 : initialOK (boxAt 5 20) (cachedGrid 5 20) base5_20 = true ∧
    basicTree 5 20 base5_20 = true := by constructor <;> decide +kernel
theorem prep5_20 : Prepared 5 20 := Or.inr ⟨base5_20,init5_20⟩
def base5_21 : Nat := baseWord 5 21
theorem init5_21 : initialOK (boxAt 5 21) (cachedGrid 5 21) base5_21 = true ∧
    basicTree 5 21 base5_21 = true := by constructor <;> decide +kernel
theorem prep5_21 : Prepared 5 21 := Or.inr ⟨base5_21,init5_21⟩
def base5_22 : Nat := baseWord 5 22
theorem init5_22 : initialOK (boxAt 5 22) (cachedGrid 5 22) base5_22 = true ∧
    basicTree 5 22 base5_22 = true := by constructor <;> decide +kernel
theorem prep5_22 : Prepared 5 22 := Or.inr ⟨base5_22,init5_22⟩
def base5_23 : Nat := baseWord 5 23
theorem init5_23 : initialOK (boxAt 5 23) (cachedGrid 5 23) base5_23 = true ∧
    basicTree 5 23 base5_23 = true := by constructor <;> decide +kernel
theorem prep5_23 : Prepared 5 23 := Or.inr ⟨base5_23,init5_23⟩
def base5_24 : Nat := baseWord 5 24
theorem init5_24 : initialOK (boxAt 5 24) (cachedGrid 5 24) base5_24 = true ∧
    basicTree 5 24 base5_24 = true := by constructor <;> decide +kernel
theorem prep5_24 : Prepared 5 24 := Or.inr ⟨base5_24,init5_24⟩
theorem prep5_25 : Prepared 5 25 := Or.inl (by decide +kernel)
theorem prep5_26 : Prepared 5 26 := Or.inl (by decide +kernel)
theorem prep5_27 : Prepared 5 27 := Or.inl (by decide +kernel)
theorem prep5_28 : Prepared 5 28 := Or.inl (by decide +kernel)
theorem prep5_29 : Prepared 5 29 := Or.inl (by decide +kernel)
theorem prep5_30 : Prepared 5 30 := Or.inl (by decide +kernel)
theorem prep5_31 : Prepared 5 31 := Or.inl (by decide +kernel)
theorem prep5_32 : Prepared 5 32 := Or.inl (by decide +kernel)
theorem prep5_33 : Prepared 5 33 := Or.inl (by decide +kernel)
theorem prep5_34 : Prepared 5 34 := Or.inl (by decide +kernel)
theorem prep5_35 : Prepared 5 35 := Or.inl (by decide +kernel)
theorem prep5_36 : Prepared 5 36 := Or.inl (by decide +kernel)
theorem prep5_37 : Prepared 5 37 := Or.inl (by decide +kernel)
theorem prep5_38 : Prepared 5 38 := Or.inl (by decide +kernel)
theorem prep5_39 : Prepared 5 39 := Or.inl (by decide +kernel)
theorem prep5_40 : Prepared 5 40 := Or.inl (by decide +kernel)
def base5_41 : Nat := baseWord 5 41
theorem init5_41 : initialOK (boxAt 5 41) (cachedGrid 5 41) base5_41 = true ∧
    basicTree 5 41 base5_41 = true := by constructor <;> decide +kernel
theorem prep5_41 : Prepared 5 41 := Or.inr ⟨base5_41,init5_41⟩
def base5_42 : Nat := baseWord 5 42
theorem init5_42 : initialOK (boxAt 5 42) (cachedGrid 5 42) base5_42 = true ∧
    basicTree 5 42 base5_42 = true := by constructor <;> decide +kernel
theorem prep5_42 : Prepared 5 42 := Or.inr ⟨base5_42,init5_42⟩
def base5_43 : Nat := baseWord 5 43
theorem init5_43 : initialOK (boxAt 5 43) (cachedGrid 5 43) base5_43 = true ∧
    basicTree 5 43 base5_43 = true := by constructor <;> decide +kernel
theorem prep5_43 : Prepared 5 43 := Or.inr ⟨base5_43,init5_43⟩
def base5_44 : Nat := baseWord 5 44
theorem init5_44 : initialOK (boxAt 5 44) (cachedGrid 5 44) base5_44 = true ∧
    basicTree 5 44 base5_44 = true := by constructor <;> decide +kernel
theorem prep5_44 : Prepared 5 44 := Or.inr ⟨base5_44,init5_44⟩
def base5_45 : Nat := baseWord 5 45
theorem init5_45 : initialOK (boxAt 5 45) (cachedGrid 5 45) base5_45 = true ∧
    basicTree 5 45 base5_45 = true := by constructor <;> decide +kernel
theorem prep5_45 : Prepared 5 45 := Or.inr ⟨base5_45,init5_45⟩
def base5_46 : Nat := baseWord 5 46
theorem init5_46 : initialOK (boxAt 5 46) (cachedGrid 5 46) base5_46 = true ∧
    basicTree 5 46 base5_46 = true := by constructor <;> decide +kernel
theorem prep5_46 : Prepared 5 46 := Or.inr ⟨base5_46,init5_46⟩
def base5_47 : Nat := baseWord 5 47
theorem init5_47 : initialOK (boxAt 5 47) (cachedGrid 5 47) base5_47 = true ∧
    basicTree 5 47 base5_47 = true := by constructor <;> decide +kernel
theorem prep5_47 : Prepared 5 47 := Or.inr ⟨base5_47,init5_47⟩
def base5_48 : Nat := baseWord 5 48
theorem init5_48 : initialOK (boxAt 5 48) (cachedGrid 5 48) base5_48 = true ∧
    basicTree 5 48 base5_48 = true := by constructor <;> decide +kernel
theorem prep5_48 : Prepared 5 48 := Or.inr ⟨base5_48,init5_48⟩
def base5_49 : Nat := baseWord 5 49
theorem init5_49 : initialOK (boxAt 5 49) (cachedGrid 5 49) base5_49 = true ∧
    basicTree 5 49 base5_49 = true := by constructor <;> decide +kernel
theorem prep5_49 : Prepared 5 49 := Or.inr ⟨base5_49,init5_49⟩

theorem prep5 : ∀ j < 50, Prepared 5 j := by
  have h : Segment (Prepared 5) 0 50 :=
    ⟨prep5_0, prep5_1, prep5_2, prep5_3, prep5_4,
     prep5_5, prep5_6, prep5_7, prep5_8, prep5_9,
     prep5_10, prep5_11, prep5_12, prep5_13, prep5_14,
     prep5_15, prep5_16, prep5_17, prep5_18, prep5_19,
     prep5_20, prep5_21, prep5_22, prep5_23, prep5_24,
     prep5_25, prep5_26, prep5_27, prep5_28, prep5_29,
     prep5_30, prep5_31, prep5_32, prep5_33, prep5_34,
     prep5_35, prep5_36, prep5_37, prep5_38, prep5_39,
     prep5_40, prep5_41, prep5_42, prep5_43, prep5_44,
     prep5_45, prep5_46, prep5_47, prep5_48, prep5_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr5_5_0 : Plan (.leaf .profile) ((((((boxAt 5 5).child true false).child true false).child false false).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))) :=
  .profile ⟨7843656479,8137183780,158344187562151353711794576262800,161205012920235943674670035863184,163877241348544379584513876002448,166287950909102375318491187218064,168483827739409249982593761379984,170549638487770873673244491220624⟩ ⟨3939633256,4151636605,40795206694303071593588670332928,38890583725458599589569229750272,49688176785561556955047015743488,47212872496468181663872538640384,49402639115009352429952460390400,47319208874980291423080875556864⟩ (by decide +kernel)
theorem pr5_5_1 : Plan (.leaf .profile) ((((((boxAt 5 5).child true false).child true false).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))) :=
  .profile ⟨7879266513,9004876015,160050597918715638086426523860992,170648757159056154961214357635072,178158748754626631650862446936064,180037251244914350528141425901568,197467367228495257595082161782784,207750214290159771323653968363520⟩ ⟨3861612405,4053292411,40943662303278973337620610277550,42008213887795174664680601280686,42234225181745936364410108371118,33353372622243826869435964580014,45586511849905275549601825808558,47176504619634995747493506441390⟩ (by decide +kernel)
theorem pr5_5_2 : Plan (.leaf .profile) ((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))))) :=
  .profile ⟨7747055398,7888954385,153902281747001267225694599871526,155166256971532602131113394011174,156480909753469104481100934118438,157835005512944326983425980333094,159201329231876455516524785925158,160495476433040728446358402333734⟩ ⟨3939633256,4151636605,40795206694303071593588670332928,38890583725458599589569229750272,49688176785561556955047015743488,47212872496468181663872538640384,49402639115009352429952460390400,47319208874980291423080875556864⟩ (by decide +kernel)
theorem pr5_5_3 : Plan (.leaf .profile) ((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))))) :=
  .profile ⟨7791795422,7934252290,155940947155429481496618052091904,157265231120562774586942921113600,158624802406373881237621622964224,159968476579750989387303613366272,161301511763943588455567195111424,162563185678972409097407751520256⟩ ⟨3903533521,3997506122,41576617236297123291395974621452,41558273837184313589774234544396,38882356297792266493645240264972,40320483174406555279215920539916,41923759969697076137045555013900,43489135911666268258264035748108⟩ (by decide +kernel)
theorem pr5_5_4 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true true).child false false).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3939633256,4151636605,40795206694303071593588670332928,38890583725458599589569229750272,49688176785561556955047015743488,47212872496468181663872538640384,49402639115009352429952460390400,47319208874980291423080875556864⟩ (by decide +kernel)
theorem pr5_5_5 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true true).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3924109229,3970643558,41335832571265789164764081586196,41117291169391333520917845934100,40202618853748880568571496398868,40401035337793133858414883667988,40807952308734148313729270972436,41402816053656913524911414870036⟩ (by decide +kernel)
theorem pr5_5_6 : Plan (.leaf .profile) (((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5)))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3900238895,3968575435,41574789989097974889821270904076,41602952925063419033216797052172,41421120036420897077735350013196,39851789743923528635878627020044,40452710676666435207611103251724,41274478287771919364107125591308⟩ (by decide +kernel)
theorem pr5_5_7 : Plan (.leaf .profile) ((((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3856043178,3948273546,40782204377288781956511410957218,41338628183121363949997750758306,41723042051053489591298345413538,41816564728236613553138504575906,41446269507634056925784053132194,40339038961883478452312223263650⟩ (by decide +kernel)
theorem pr5_5_8 : Plan (.leaf .profile) ((((((boxAt 5 5).child true false).child true false).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))))) :=
  .profile ⟨7741196248,8024848101,153642199492598566493073703156330,156151895975394789632201969613418,158856568771954119599335726627434,161755557142801884020543110494826,164067140958854665014442933336682,166363347207085445396598760913514⟩ ⟨3767651743,3952208217,37371971686092339820028016949455,38838201834012075839897902217423,40464207291696632067731976583375,41968355533512590740250055375055,42534737369159346964491616352463,40098112024301143295045911410895⟩ (by decide +kernel)
theorem pr5_5_9 : Plan (.leaf .profile) ((((boxAt 5 5).child true false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide true false base5_5))) :=
  .profile ⟨7829587683,8415922620,157654340025211933507226735108683,163439089838339485633734363472459,168516464544030480197864176378443,172212350303907292881001656246859,175819211620324080736809135006283,180003161134800459129969547305547⟩ ⟨3590868872,3960379465,32601299669894730913195518559970,33798315116548855575391372281570,35428788550844102066841675859682,38338705826070900266714221479650,45466530186678561364882214586082,39504502701718481376852934887138⟩ (by decide +kernel)
theorem pr5_5_10 : Plan (.leaf .profile) ((((boxAt 5 5).child true false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false base5_5))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3592811339,3944434614,32632883413866097465670779310019,33780761501134833036529361784771,35333382953553003697903379713987,38038152725924487579561583742915,44262058795090036981713795583939,40560663598744997406753326927811⟩ (by decide +kernel)
theorem pr5_5_11 : Plan (.leaf .profile) ((((boxAt 5 5).child true false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false base5_5))) :=
  .profile ⟨7466250421,8006370554,143290559626938650131138003525344,146946088370294960040798302166752,150562083159141130832888673525472,155122010107541537852688970473184,161878985677109056143682521456352,165304430216611905566008479768288⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr5_5_12 : Plan (.leaf .profile) ((((boxAt 5 5).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true base5_5))) :=
  .profile ⟨6974036445,7466250422,124173350863490329106992241164098,126978160313644404661089351614274,132453859255925024300664137301826,136595127135629597333691401092930,139959259398617966698424254971714,143290559660778604301086077075266⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr5_5_13 : Plan (.leaf .profile) (((((boxAt 5 5).child true true).child false false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true base5_5)))) :=
  .profile ⟨6677887584,7054587970,117260418138051100753825879905428,119434766198164860463660943889556,119182889003345905489191442142356,121077993794713340546896105657492,124572946074683988790007902065812,126727362747519925514536589808788⟩ ⟨3364808523,3594581520,31901254527036979939058214267097,30133513738010814612507878254809,30715516411205121581148569626841,31328589353310867751015277684953,31906383541942771122493187188953,32661880845147988130881263134937⟩ (by decide +kernel)
theorem pr5_5_14 : Plan (.leaf .profile) (((((boxAt 5 5).child true true).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true base5_5)))) :=
  .profile ⟨6755018529,7135139494,118927615248182812924516437151782,119949512487536510796645219782694,121170978874458686803785906999334,123867190181009690079813710729254,127123590295950830203303241535526,130466745304168877013475021901862⟩ ⟨3287677578,3514029996,30610490050067751528809538411125,32433013504494357387408393001589,30220049917634613664461343316597,30487734025346021142259020225141,30921137526780882365633805572725,31496323429241822295769027074677⟩ (by decide +kernel)
theorem pr5_5_15 : Plan (.leaf .profile) (((((boxAt 5 5).child true true).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5)))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3352926947,3592811340,32015757030583676088096113523091,30032290648304003586539828509075,30611382309605856627944921987475,31255050179710464385695364643219,31849778176818108500662943971731,32632883445679945416892143073683⟩ (by decide +kernel)
theorem pr5_5_16 : Plan (.leaf .profile) (((((boxAt 5 5).child true true).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5)))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3272375423,3508521769,29958194963341149067522854073007,32061129260731113725565731320495,33653522247213084855697938035375,27919854445951110600852459991727,30842438001712441826119186363055,31427212493593700453059285988015⟩ (by decide +kernel)
theorem pr5_5_17 : Plan (.leaf .profile) ((((((boxAt 5 5).child true true).child false true).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))) :=
  .profile ⟨6980358128,7215691018,124364929567979528075821346285160,125766206994813401998135901644392,127744935196683430161846781175400,129875285592251282767303724066408,131967298351649330110278500443752,133957376554006958027605519722088⟩ ⟨3280192474,3433478472,30299620701528494213709904287135,31608636603579157457129082262943,32585685488181938402047548790175,32509970128475372770898367550879,29795777538238539644076016866719,30841944556685917696327734072735⟩ (by decide +kernel)
theorem pr5_5_18 : Plan (.leaf .profile) ((((((boxAt 5 5).child true true).child false true).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))) :=
  .profile ⟨6832149474,7059162263,120330691974661715741446036902772,121275327311994131791711047897972,122353623623981583430118398874484,123672054021301856094560912003956,125433245482795614162137181705076,127153833226296440099591097013108⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_5_19 : Plan (.leaf .profile) ((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_5_20 : Plan (.leaf .profile) ((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))) :=
  .profile ⟨6983417222,7098564330,124456972069945789973367434960485,125157090436770883328581964848741,125991508752372918557633490640485,126911060926396753199481298542181,127880018512387808837798341828197,128873019640561060314228222516837⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_5_21 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false false).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))))) :=
  .profile ⟨6946151010,7002906864,123268122291364079511126283154395,123629276676501098588140954481627,124003111749444329640346005566427,124381258093573848737519895344091,124678711844753237755466132255707,125085623007520996051590561166299⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_5_22 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false false).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))))) :=
  .profile ⟨6753657011,6988082777,118909527455608244702051058057216,119524956966594624872849197760512,120789004600177147616909018005504,121304804898033017042873062785024,123154905893141183041837123764224,124623598330815270871524681187328⟩ ⟨3191263897,3227679352,27386339012269471273620639929217,27426859195084076226989260100481,27356650763138263203050218148737,27555336312371874151303212258177,27768019422508081128993048580993,28026358705187754242838013236097⟩ (by decide +kernel)
theorem pr5_5_23 : Plan (.leaf .profile) (((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5)))))))) :=
  .profile ⟨6928563156,7022396504,122722828145648718673928282052695,123287554060212203623744923899991,123901946069479135217322433058903,124549578848698752745519292225623,125006276296346994459166119434327,125777678493451684364410638702679⟩ ⟨3171981161,3225506263,27255675759701005896409099143638,27339460345757686808874106096086,27408445059528641494999256664534,27254490442661265788028739258838,27587937254643646856542596237782,27950949158046530829102019119574⟩ (by decide +kernel)
theorem pr5_5_24 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false true).child true false).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_5_25 : Plan (.leaf .profile) ((((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false true).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3186526981,3223309731,27358143325397992655701579656990,27403982071877320405468753948446,27337474200649091248052162785054,27459373047070942375947060375326,27641441550296933556979467546398,27878318012211494906016760327966⟩ (by decide +kernel)
theorem pr5_5_26 : Plan (.leaf .profile) (((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5)))))))) :=
  .profile ⟨6988082777,7879266513,124600982106189937106823560560640,130184305287657905830742242361344,143458191717983190709036799492096,142131776259319001899440403382272,151682478105072649569686391881728,160073405091516786864219110768640⟩ ⟨3167037340,3221089375,27215736740462664689772428569096,27305755227800348792675526814216,27381294813518552141633793075720,27440142714833226056739815205384,27309261627577811839817106369032,27808873819804212803335835134472⟩ (by decide +kernel)
theorem pr5_5_27 : Plan (.leaf .profile) ((((((((boxAt 5 5).child true true).child false true).child true true).child false true).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true base5_5))))))) :=
  .profile ⟨6947845892,7061375786,123322158304222950682903364399110,124047521301755016436487968944134,124677878297374545401856156921862,125491465773649222685075721318406,126372321420272785529998483812358,127303691611336637790281662099462⟩ ⟨3133415688,3206016622,26884878512268017832163762692721,27047611318827681218894006510193,27191132298150243818792398807665,27310848319561662274676588995185,27401363337859408317731627786865,27429675707351202731317230232177⟩ (by decide +kernel)
theorem plan5_5 : Plan (treeAt 5 5) (boxAt 5 5) base5_5 :=
  (.fork (.fork (.fork (.fork (.fork pr5_5_0 pr5_5_1) (.fork (.fork (.fork pr5_5_2 pr5_5_3) (.fork (.fork (.fork pr5_5_4 pr5_5_5) pr5_5_6) pr5_5_7)) pr5_5_8)) pr5_5_9) (.fork pr5_5_10 pr5_5_11)) (.fork (.fork pr5_5_12 (.fork pr5_5_13 pr5_5_14)) (.fork (.fork pr5_5_15 pr5_5_16) (.fork (.fork pr5_5_17 pr5_5_18) (.fork pr5_5_19 (.fork (.fork pr5_5_20 (.fork (.fork pr5_5_21 pr5_5_22) pr5_5_23)) (.fork (.fork (.fork pr5_5_24 pr5_5_25) pr5_5_26) pr5_5_27)))))))

theorem pr5_6_0 : Plan (.leaf .profile) (((((boxAt 5 6).child true false).child false false).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))) :=
  .profile ⟨6402072538,6755018530,107450661522781953405822697195860,109872913538612543233105166322004,112516487635874403263673448253780,115373483935005063408974449854804,118034414737491142733168977365332,118927005905953859457652220479828⟩ ⟨3225832716,3441939469,27962059022893947552686795836931,29438205232874832926767178763779,32640065019583680187008783928835,32910184143286354599500316855811,30020394318492792229116036435459,30852747980699187494907344506371⟩ (by decide +kernel)
theorem pr5_6_1 : Plan (.leaf .profile) ((((((boxAt 5 6).child true false).child false false).child true false).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))) :=
  .profile ⟨6612576524,6832149475,115133581622095213648860093009245,116687100873228909539029046709597,118093013163333572993188418735453,119169477839506133676055068593501,118945712134690835766945760857437,120330691995467521282414267518301⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_6_2 : Plan (.leaf .profile) (((((((boxAt 5 6).child true false).child false false).child true false).child false true).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3188860103,3293855340,27372362795067421643692473864469,27139057055902758642393699602709,27950486595823522811328459460885,29026572298292969152989689041173,30058331428503994241230680379669,30851759070168898607743158210837⟩ (by decide +kernel)
theorem pr5_6_3 : Plan (.leaf .profile) (((((((((boxAt 5 6).child true false).child false false).child true false).child false true).child true true).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_6_4 : Plan (.leaf .profile) (((((((((boxAt 5 6).child true false).child false false).child true false).child false true).child true true).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3184772446,3237226967,27347032744875440253544210372486,27414526052893893955741469906822,27274602653708113809426739107718,27596776470582723078228565563270,27963835525145530119526554802054,28392633523948763483679516268422⟩ (by decide +kernel)
theorem pr5_6_5 : Plan (.leaf .profile) ((((((((boxAt 5 6).child true false).child false false).child true false).child false true).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3151887490,3222130811,27078688368493389629015406732339,27215441662089643478713833415731,27330780962577335293986647368755,27420169287581071934190211359795,27249851119242487304810231292979,27840928398662909568431487771699⟩ (by decide +kernel)
theorem pr5_6_6 : Plan (.leaf .profile) (((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3196787294,3299777943,27407623967785933512552394354382,27391719296808769476621411905230,28294131870893943445369990508238,29363735398320249422581698490062,30345638574804708465072246714062,31067612487510168882957564604110⟩ (by decide +kernel)
theorem pr5_6_7 : Plan (.leaf .profile) (((((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true false).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_6_8 : Plan (.leaf .profile) ((((((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true false).child false true).child true false).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_6_9 : Plan (.leaf .profile) ((((((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true false).child false true).child true false).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3192864207,3227655149,27395258033843989938666230869545,27414686388370264145260446314025,27385695702504951660874486607401,27573816200417153345085313216041,27778801790201487450062159703593,28025500399788451619076991184425⟩ (by decide +kernel)
theorem pr5_6_10 : Plan (.leaf .profile) ((((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true false).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3160562767,3229458955,27159783129419273275813572640768,27283125176824720446899481477120,27384217268194469069492538310656,27160557220958601748262277873664,27585481300638560657495438655488,28090548412636644198934877569024⟩ (by decide +kernel)
theorem pr5_6_11 : Plan (.leaf .profile) ((((((boxAt 5 6).child true false).child false false).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6))))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3097881717,3233011822,26445772489621655632289798790885,26807069872649056780802170265317,27123224081103063881993868517093,27369504453125434420268933029605,26915558328168767505582991056613,28224629557409105759602121613029⟩ (by decide +kernel)
theorem pr5_6_12 : Plan (.leaf .profile) (((((boxAt 5 6).child true false).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base5_6)))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨3026869491,3225832717,25404362569270108748128134940412,26023064323692618861421544916732,26613184610443492839964636399356,27123475453993408574405825578748,27467140801849471736063712085756,27468940027780391722228208682748⟩ (by decide +kernel)
theorem pr5_6_13 : Plan (.leaf .profile) ((((((((boxAt 5 6).child true false).child false true).child true false).child false false).child true false).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6))))))) :=
  .profile ⟨6753657011,6988082777,118909527455608244702051058057216,119524956966594624872849197760512,120789004600177147616909018005504,121304804898033017042873062785024,123154905893141183041837123764224,124623598330815270871524681187328⟩ ⟨3200000000,3376828505,27413853559347941562017164296192,27575853971113068478565158223872,30241958835999469993384583626752,31765138471673621071446012854272,32698517199785899153177020727296,31624819370840261308256970866688⟩ (by decide +kernel)
theorem pr5_6_14 : Plan (.leaf .profile) ((((((((boxAt 5 6).child true false).child false true).child true false).child false false).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6))))))) :=
  .profile ⟨6688081021,6797502197,117546890046135678246113354164784,118144769487927467061131689830960,118647461614972130772734342834736,118832355784220337789569087810096,119221677382010848984023548537392,119640178540640262585076695411248⟩ ⟨3180598594,3252644846,27319192833218150044586455877556,27418674783985208905206762588084,27159834358302765829734582732724,27792731034490099613103419574196,28411048169404313929606711494580,29062694454689547811327374018484⟩ (by decide +kernel)
theorem pr5_6_15 : Plan (.leaf .profile) (((((((boxAt 5 6).child true false).child false true).child true false).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6)))))) :=
  .profile ⟨6725833270,6909280421,118450180467766592522995226640774,118791549267497997716904578646406,119719709278632476493917952672134,120332839912111157957784547623302,121145310928770814648556417450374,122164553284662592636883800686982⟩ ⟨3142846345,3249112107,26987227695814919639801726957460,27210117231302065282980376934292,27387924849028075804665828538260,26819123738616303921230400386964,27954835970189207304283534849940,28903867551283941203451930146708⟩ (by decide +kernel)
theorem pr5_6_16 : Plan (.leaf .profile) ((((((boxAt 5 6).child true false).child false true).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6))))) :=
  .profile ⟨6549962990,6763585519,112836622701964604087398656565805,114436586699801359490797686678061,116016173322227153366087415292461,117469647574902326732517947138605,118594967558608248194399671345709,119023876530520169875968839049773⟩ ⟨3077942264,3218350843,26170156310046770935280322987856,26570013555504798499808778110800,26932329813570881104818933319504,27232258845620550977231181039440,27434979789647012345195933976400,27457634956431300701217646167888⟩ (by decide +kernel)
theorem pr5_6_17 : Plan (.leaf .profile) (((((boxAt 5 6).child true false).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6)))) :=
  .profile ⟨6623908216,6986411366,115530264895363504060619633476055,118039822221079759269771596546519,119399375552513720184276394197463,119171158149656788982707749142999,122283928054748823477389483852247,124571053129544073625908167066071⟩ ⟨3003997039,3210546634,25045709145614200262982911951199,25697647957552508784101056610655,26336342697261388939820854182239,26913331993591120224194794127711,27341295341642399616419096985951,27449618430830578002021662097759⟩ (by decide +kernel)
theorem pr5_6_18 : Plan (.leaf .profile) ((((boxAt 5 6).child true false).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false base5_6))) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ (by decide +kernel)
theorem pr5_6_19 : Plan (.leaf .profile) ((boxAt 5 6).child true true) (Core.Bisect.divide true true base5_6) :=
  .profile ⟨5628047509,6753657011,84183370892002519929685991751680,83383275148859100024165472665600,107343016343151185868649622667264,95275075148443330816383467388928,115961318263274842201045367521280,118916340303716536954010506100736⟩ ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ (by decide +kernel)
theorem plan5_6 : Plan (treeAt 5 6) (boxAt 5 6) base5_6 :=
  (.fork (.fork (.fork (.fork pr5_6_0 (.fork pr5_6_1 (.fork pr5_6_2 (.fork (.fork pr5_6_3 pr5_6_4) pr5_6_5)))) (.fork (.fork (.fork pr5_6_6 (.fork (.fork pr5_6_7 (.fork pr5_6_8 pr5_6_9)) pr5_6_10)) pr5_6_11) pr5_6_12)) (.fork (.fork (.fork (.fork (.fork pr5_6_13 pr5_6_14) pr5_6_15) pr5_6_16) pr5_6_17) pr5_6_18)) pr5_6_19)

theorem pr5_7_0 : Plan (.leaf .profile) (boxAt 5 7) base5_7 :=
  .profile ⟨4957129756,5959430980,65204628779124155801606634065516,69250067178313450335518143008364,74293132154334858216588056448620,69936897686835144815739239386732,86057613761912668076824941284972,93271162081450169479227161431660⟩ ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ (by decide +kernel)
theorem plan5_7 : Plan (treeAt 5 7) (boxAt 5 7) base5_7 :=
  pr5_7_0

theorem pr5_8_0 : Plan (.leaf .profile) ((boxAt 5 8).child true false) (Core.Bisect.divide true false base5_8) :=
  .profile ⟨4502438007,5386277031,51832254388393720759473441603584,58277423149778253705969408147456,68676998285581875435062092103680,59678007962088320916543089147904,75217145067085034447383868473344,75490918212792242305981464182784⟩ ⟨2181935483,2555020633,13749023208219129991191218399617,14613503509072219654601317329281,16006530806611628163530404702593,17157634652296673065070114941313,18135128699001144673539961170305,19038280569607524028445669239169⟩ (by decide +kernel)
theorem pr5_8_1 : Plan (.leaf .profile) (((boxAt 5 8).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true base5_8)) :=
  .profile ⟨4378898339,4757526882,49957627273650298933333354717852,48729021761220510566501583528604,52800162781180234951018800587420,56199572950122963073816991474332,58804903843504300796853541773980,60844779467234059091052461662876⟩ ⟨2155832320,2396774194,13366217283559906017999440576512,14056655860482386422149414912000,14574050390151521554225302601728,15472008269453275936441730334720,16227760783339921718165458911232,16934369850551181174184666464256⟩ (by decide +kernel)
theorem pr5_8_2 : Plan (.leaf .profile) (((boxAt 5 8).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true base5_8)) :=
  .profile ⟨4480052652,4864946237,51045357979000549434875752865139,53636560576680664514616318352755,57339211701474878323343798689139,59935203595960394494980719500659,61764015163093627076549184707955,63357335414770433793246151171443⟩ ⟨2054678007,2289354839,12094126319247010338378364595169,12591717328797344817771768556513,13203612579764487147368899521505,13925347806042630882602847153121,14703615395630165347362441374689,15087524454669166362363807771617⟩ (by decide +kernel)
theorem plan5_8 : Plan (treeAt 5 8) (boxAt 5 8) base5_8 :=
  (.fork pr5_8_0 (.fork pr5_8_1 pr5_8_2))

theorem pr5_9_0 : Plan (.leaf .profile) ((boxAt 5 9).child true false) (Core.Bisect.divide true false base5_9) :=
  .profile ⟨4133231386,4581206967,47952712726354877974639245544324,40845025491306136238470999329668,56507716598307648228212398377860,47281692166867969776203221453700,49206032829852577316221257534340,54873419876827821742850311211908⟩ ⟨1939405524,2256986635,11140203966576455546995952657216,11528685076992896066601072272192,12083606727386645782994696086336,12885800108728934592318938358592,13926732503998836961915430839104,14766332085400151271489706992448⟩ (by decide +kernel)
theorem pr5_9_1 : Plan (.leaf .profile) ((boxAt 5 9).child true true) (Core.Bisect.divide true true base5_9) :=
  .profile ⟨3913665158,4324190003,41515830212528354460858489191515,30607239769920218333787137195099,67001002084398197902765166378075,33229246274600759425290977360987,47951312457054951653869003160667,49325007502388586851351757536347⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_9 : Plan (treeAt 5 9) (boxAt 5 9) base5_9 :=
  (.fork pr5_9_0 pr5_9_1)

theorem pr5_10_0 : Plan (.leaf .profile) (((boxAt 5 10).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false base5_10)) :=
  .profile ⟨3712103004,4004072399,35366730643630807750162349063264,37223004252063561179416117410912,39799538645354163367835465448544,43005827425758331601373581048928,35713302078425420333169045699680,44032133254746677458748845096032⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem pr5_10_1 : Plan (.leaf .profile) (((boxAt 5 10).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false base5_10)) :=
  .profile ⟨3797854077,4094479639,38600150038976015565410693761960,41036236099704877612592045968296,43409147603223785768228242803624,29899246775235618287287440198568,47661222222240007631010190543784,48164130616001190815053267291048⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem pr5_10_2 : Plan (.leaf .profile) ((boxAt 5 10).child true true) (Core.Bisect.divide true true base5_10) :=
  .profile ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_10 : Plan (treeAt 5 10) (boxAt 5 10) base5_10 :=
  (.fork (.fork pr5_10_0 pr5_10_1) pr5_10_2)

theorem pr5_11_0 : Plan (.leaf .profile) ((boxAt 5 11).child true false) (Core.Bisect.divide true false base5_11) :=
  .profile ⟨3361523513,3693387756,31947785828410806509873942395294,29234642801105199225535072729502,31661399802357316105294900001182,31924802620204230083235414440350,32901682571312767091341796997534,34801462538530660176693575448990⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem pr5_11_1 : Plan (.leaf .profile) ((boxAt 5 11).child true true) (Core.Bisect.divide true true base5_11) :=
  .profile ⟨3208160237,3516828605,27501070864724211818852554646804,28512212338934616316916515480852,35694928458372342947892291446036,28030733038136788450911422784788,30738446997786876655647102870804,31532093816046422587004620383508⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_11 : Plan (treeAt 5 11) (boxAt 5 11) base5_11 :=
  (.fork pr5_11_0 pr5_11_1)

theorem pr5_12_0 : Plan (.leaf .profile) (boxAt 5 12) base5_12 :=
  .profile ⟨2933125339,3356379822,23928631919941063209233968323034,25243906422670604460547621050842,26659125138274791717800998656474,27964535855086496887812011907546,25729234307828212305603221576154,31997517264173740150299239700954⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_12 : Plan (treeAt 5 12) (boxAt 5 12) base5_12 :=
  pr5_12_0

theorem pr5_13_0 : Plan (.leaf .profile) (boxAt 5 13) base5_13 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_13 : Plan (treeAt 5 13) (boxAt 5 13) base5_13 :=
  pr5_13_0

theorem pr5_14_0 : Plan (.leaf .profile) (boxAt 5 14) base5_14 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan5_14 : Plan (treeAt 5 14) (boxAt 5 14) base5_14 :=
  pr5_14_0

theorem pr5_15_0 : Plan (.leaf .profile) (boxAt 5 15) base5_15 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨1080511182,1281771133,10798718582654217988695943057128,4676676327900799752351509679848,6249396279560468009209080090344,6182395560031166874869455687400,6359388346992986630485523599080,6671298942602034548345650056936⟩ (by decide +kernel)
theorem plan5_15 : Plan (treeAt 5 15) (boxAt 5 15) base5_15 :=
  pr5_15_0

theorem pr5_16_0 : Plan (.leaf .profile) ((boxAt 5 16).child false false) (Core.Bisect.divide false false base5_16) :=
  .profile ⟨2138350474,2355963792,13120266928933227763659939319946,13720796202385547823800784064650,14397727509023478317879406956682,14791373033681911654109054832778,15657742501874235379991563014282,16322786140550200741357181538442⟩ ⟨1052759098,1186900959,10371925650922014246787369922040,10875074270824695034159254990328,11216259543080815436462197042680,1965986146048836956579101666808,6438411548231187073080479968760,6364030715338482997944159563256⟩ (by decide +kernel)
theorem pr5_16_1 : Plan (.leaf .profile) ((boxAt 5 16).child false true) (Core.Bisect.divide false true base5_16) :=
  .profile ⟨2187747231,2409158680,13836357883642011833003991523803,14320599918516997838293190205915,15073686456080837376840698061275,15791793234499205280143353471451,16474801980389681980741868741083,17114652176044578582215160652251⟩ ⟨1003362341,1133706071,9349763524139145190629603064170,9877269207381332772942352791914,10500500226027584341310487705962,11011150326211258112790652565866,11205854813312015371486390958442,5265024125250796520552972466538⟩ (by decide +kernel)
theorem plan5_16 : Plan (treeAt 5 16) (boxAt 5 16) base5_16 :=
  (.fork pr5_16_0 pr5_16_1)

theorem pr5_17_0 : Plan (.leaf .profile) (boxAt 5 17) base5_17 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ (by decide +kernel)
theorem plan5_17 : Plan (treeAt 5 17) (boxAt 5 17) base5_17 :=
  pr5_17_0

theorem pr5_18_0 : Plan (.leaf .profile) (boxAt 5 18) base5_18 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ (by decide +kernel)
theorem plan5_18 : Plan (treeAt 5 18) (boxAt 5 18) base5_18 :=
  pr5_18_0

theorem pr5_19_0 : Plan (.leaf .profile) (boxAt 5 19) base5_19 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨813567476,956734484,13365842213989852959176296361023,13510315697014657763773161532479,7550184248489059682527056358463,8532300171810177734823555230783,8378337944223550053387516111935,8626007411740584326780938218559⟩ (by decide +kernel)
theorem plan5_19 : Plan (treeAt 5 19) (boxAt 5 19) base5_19 :=
  pr5_19_0

theorem pr5_20_0 : Plan (.leaf .profile) (boxAt 5 20) base5_20 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨760854893,893673323,11653187721746321969896152866498,12726895161006289318443161722562,14025384429620356937577691324098,14680006707834894849437068664514,7841406480065865452810491371202,9170077803062244946337815043778⟩ (by decide +kernel)
theorem plan5_20 : Plan (treeAt 5 20) (boxAt 5 20) base5_20 :=
  pr5_20_0

theorem pr5_21_0 : Plan (.leaf .profile) (boxAt 5 21) base5_21 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_21 : Plan (treeAt 5 21) (boxAt 5 21) base5_21 :=
  pr5_21_0

theorem pr5_22_0 : Plan (.leaf .profile) (boxAt 5 22) base5_22 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_22 : Plan (treeAt 5 22) (boxAt 5 22) base5_22 :=
  pr5_22_0

theorem pr5_23_0 : Plan (.leaf .profile) (boxAt 5 23) base5_23 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_23 : Plan (treeAt 5 23) (boxAt 5 23) base5_23 :=
  pr5_23_0

theorem pr5_24_0 : Plan (.leaf .profile) (boxAt 5 24) base5_24 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_24 : Plan (treeAt 5 24) (boxAt 5 24) base5_24 :=
  pr5_24_0

theorem pr5_42_0 : Plan (.leaf .profile) (((((boxAt 5 42).child false false).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false base5_42)))) :=
  .profile ⟨829685106,854586818,13139675795165325650630403523117,12958522036694768078163947389485,12678096164315321341182940381741,11945283350721311623838561829421,11604940678631581972764553740845,11222423218836036237277644030509⟩ ⟨418056081,435444564,9096673806985754967363667372615,9039287616013584453825706338887,9325188792455253177165639592519,9484358309683050630291571616327,9613706399803374909812164536903,9714674575208270255209891768903⟩ (by decide +kernel)
theorem pr5_42_1 : Plan (.leaf .profile) ((((boxAt 5 42).child false false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false base5_42))) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr5_42_2 : Plan (.leaf .profile) (((((boxAt 5 42).child false false).child true true).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false base5_42)))) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨415928676,433317159,9024085016800532104059771551684,9130357049826150201392545529796,9053439015421188214479897886660,9390105702763712078824710209476,9533697589060665323355597569988,9648641517890603326073487359940⟩ (by decide +kernel)
theorem pr5_42_3 : Plan (.leaf .profile) (((((boxAt 5 42).child false false).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false base5_42)))) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr5_42_4 : Plan (.leaf .profile) (((((boxAt 5 42).child false true).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true base5_42)))) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨406170733,423384302,8872664571567373103814050852052,8877878451622493685408616164564,8922539380285157754195882028244,9011939576743453670844912643284,9151831962263071673503941143764,9180727920491298124626266434772⟩ (by decide +kernel)
theorem pr5_42_5 : Plan (.leaf .profile) (((((boxAt 5 42).child false true).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true base5_42)))) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan5_42 : Plan (treeAt 5 42) (boxAt 5 42) base5_42 :=
  (.fork (.fork (.fork (.fork (.simple _ _) pr5_42_0) (.simple _ _)) (.fork pr5_42_1 (.fork pr5_42_2 pr5_42_3))) (.fork (.simple _ _) (.fork (.fork pr5_42_4 (.simple _ _)) (.fork (.simple _ _) pr5_42_5))))

theorem pr5_43_0 : Plan (.leaf .profile) ((boxAt 5 43).child false false) (Core.Bisect.divide false false base5_43) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr5_43_1 : Plan (.leaf .profile) (((boxAt 5 43).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true base5_43)) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨410624384,446405526,8906742577536110161508660914463,8757293874914135969683535800607,9379199232069262216146587199775,9688043888798502180882559248671,9849648794619851942551020349727,9927915214931454564698276997407⟩ (by decide +kernel)
theorem pr5_43_2 : Plan (.leaf .profile) (((boxAt 5 43).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true base5_43)) :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan5_43 : Plan (treeAt 5 43) (boxAt 5 43) base5_43 :=
  (.fork pr5_43_0 (.fork pr5_43_1 pr5_43_2))

theorem pr5_44_0 : Plan (.leaf .profile) (boxAt 5 44) base5_44 :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan5_44 : Plan (treeAt 5 44) (boxAt 5 44) base5_44 :=
  pr5_44_0

theorem pr5_45_0 : Plan (.leaf .profile) (boxAt 5 45) base5_45 :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan5_45 : Plan (treeAt 5 45) (boxAt 5 45) base5_45 :=
  pr5_45_0

theorem pr5_46_0 : Plan (.leaf .profile) (boxAt 5 46) base5_46 :=
  .profile ⟨1074160281,1200560526,10721016374167016828584243522445,11058109411816906696822016469901,3449038629090970467604959095693,6491141259152528166103099403149,6357805731871610937485526592397,6340733899280313108123871374221⟩ ⟨504020266,591470562,11995338608177098175878192255309,14045863795049441644881376006477,17550330142086305062024301597005,22060740870248514147405762744653,14624431764489669584006534746445,14460616230928007339312409301325⟩ (by decide +kernel)
theorem plan5_46 : Plan (treeAt 5 46) (boxAt 5 46) base5_46 :=
  pr5_46_0

theorem pr5_47_0 : Plan (.leaf .profile) (boxAt 5 47) base5_47 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨538453146,631494262,17381737637247351156538202248302,20139365964950263769598046622830,14239458772770064999989279839342,13868689686893909290776001893486,12621416055020345091177575732334,11733332451271121073397537559662⟩ (by decide +kernel)
theorem plan5_47 : Plan (treeAt 5 47) (boxAt 5 47) base5_47 :=
  pr5_47_0

theorem pr5_48_0 : Plan (.leaf .profile) (boxAt 5 48) base5_48 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_48 : Plan (treeAt 5 48) (boxAt 5 48) base5_48 :=
  pr5_48_0

theorem pr5_49_0 : Plan (.leaf .profile) (boxAt 5 49) base5_49 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan5_49 : Plan (treeAt 5 49) (boxAt 5 49) base5_49 :=
  pr5_49_0

end Stage8Universal.D128.Candidate
