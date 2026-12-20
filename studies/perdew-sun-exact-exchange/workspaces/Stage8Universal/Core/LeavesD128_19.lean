import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_0 : Nat := baseWord 19 0
theorem init19_0 : initialOK (boxAt 19 0) (cachedGrid 19 0) base19_0 = true ∧
    basicTree 19 0 base19_0 = true := by constructor <;> decide +kernel
theorem prep19_0 : Prepared 19 0 := Or.inr ⟨base19_0,init19_0⟩
def base19_1 : Nat := baseWord 19 1
theorem init19_1 : initialOK (boxAt 19 1) (cachedGrid 19 1) base19_1 = true ∧
    basicTree 19 1 base19_1 = true := by constructor <;> decide +kernel
theorem prep19_1 : Prepared 19 1 := Or.inr ⟨base19_1,init19_1⟩
def base19_2 : Nat := baseWord 19 2
theorem init19_2 : initialOK (boxAt 19 2) (cachedGrid 19 2) base19_2 = true ∧
    basicTree 19 2 base19_2 = true := by constructor <;> decide +kernel
theorem prep19_2 : Prepared 19 2 := Or.inr ⟨base19_2,init19_2⟩
def base19_3 : Nat := baseWord 19 3
theorem init19_3 : initialOK (boxAt 19 3) (cachedGrid 19 3) base19_3 = true ∧
    basicTree 19 3 base19_3 = true := by constructor <;> decide +kernel
theorem prep19_3 : Prepared 19 3 := Or.inr ⟨base19_3,init19_3⟩
def base19_4 : Nat := baseWord 19 4
theorem init19_4 : initialOK (boxAt 19 4) (cachedGrid 19 4) base19_4 = true ∧
    basicTree 19 4 base19_4 = true := by constructor <;> decide +kernel
theorem prep19_4 : Prepared 19 4 := Or.inr ⟨base19_4,init19_4⟩
def base19_5 : Nat := baseWord 19 5
theorem init19_5 : initialOK (boxAt 19 5) (cachedGrid 19 5) base19_5 = true ∧
    basicTree 19 5 base19_5 = true := by constructor <;> decide +kernel
theorem prep19_5 : Prepared 19 5 := Or.inr ⟨base19_5,init19_5⟩
def base19_6 : Nat := baseWord 19 6
theorem init19_6 : initialOK (boxAt 19 6) (cachedGrid 19 6) base19_6 = true ∧
    basicTree 19 6 base19_6 = true := by constructor <;> decide +kernel
theorem prep19_6 : Prepared 19 6 := Or.inr ⟨base19_6,init19_6⟩
def base19_7 : Nat := baseWord 19 7
theorem init19_7 : initialOK (boxAt 19 7) (cachedGrid 19 7) base19_7 = true ∧
    basicTree 19 7 base19_7 = true := by constructor <;> decide +kernel
theorem prep19_7 : Prepared 19 7 := Or.inr ⟨base19_7,init19_7⟩
theorem prep19_8 : Prepared 19 8 := Or.inl (by decide +kernel)
theorem prep19_9 : Prepared 19 9 := Or.inl (by decide +kernel)
theorem prep19_10 : Prepared 19 10 := Or.inl (by decide +kernel)
theorem prep19_11 : Prepared 19 11 := Or.inl (by decide +kernel)
theorem prep19_12 : Prepared 19 12 := Or.inl (by decide +kernel)
theorem prep19_13 : Prepared 19 13 := Or.inl (by decide +kernel)
theorem prep19_14 : Prepared 19 14 := Or.inl (by decide +kernel)
theorem prep19_15 : Prepared 19 15 := Or.inl (by decide +kernel)
theorem prep19_16 : Prepared 19 16 := Or.inl (by decide +kernel)
theorem prep19_17 : Prepared 19 17 := Or.inl (by decide +kernel)
theorem prep19_18 : Prepared 19 18 := Or.inl (by decide +kernel)
theorem prep19_19 : Prepared 19 19 := Or.inl (by decide +kernel)
theorem prep19_20 : Prepared 19 20 := Or.inl (by decide +kernel)
theorem prep19_21 : Prepared 19 21 := Or.inl (by decide +kernel)
theorem prep19_22 : Prepared 19 22 := Or.inl (by decide +kernel)
theorem prep19_23 : Prepared 19 23 := Or.inl (by decide +kernel)
theorem prep19_24 : Prepared 19 24 := Or.inl (by decide +kernel)
theorem prep19_25 : Prepared 19 25 := Or.inl (by decide +kernel)
theorem prep19_26 : Prepared 19 26 := Or.inl (by decide +kernel)
theorem prep19_27 : Prepared 19 27 := Or.inl (by decide +kernel)
theorem prep19_28 : Prepared 19 28 := Or.inl (by decide +kernel)
theorem prep19_29 : Prepared 19 29 := Or.inl (by decide +kernel)
theorem prep19_30 : Prepared 19 30 := Or.inl (by decide +kernel)
theorem prep19_31 : Prepared 19 31 := Or.inl (by decide +kernel)
theorem prep19_32 : Prepared 19 32 := Or.inl (by decide +kernel)
theorem prep19_33 : Prepared 19 33 := Or.inl (by decide +kernel)
theorem prep19_34 : Prepared 19 34 := Or.inl (by decide +kernel)
theorem prep19_35 : Prepared 19 35 := Or.inl (by decide +kernel)
theorem prep19_36 : Prepared 19 36 := Or.inl (by decide +kernel)
theorem prep19_37 : Prepared 19 37 := Or.inl (by decide +kernel)
theorem prep19_38 : Prepared 19 38 := Or.inl (by decide +kernel)
theorem prep19_39 : Prepared 19 39 := Or.inl (by decide +kernel)
theorem prep19_40 : Prepared 19 40 := Or.inl (by decide +kernel)
theorem prep19_41 : Prepared 19 41 := Or.inl (by decide +kernel)
theorem prep19_42 : Prepared 19 42 := Or.inl (by decide +kernel)
theorem prep19_43 : Prepared 19 43 := Or.inl (by decide +kernel)
theorem prep19_44 : Prepared 19 44 := Or.inl (by decide +kernel)
theorem prep19_45 : Prepared 19 45 := Or.inl (by decide +kernel)
theorem prep19_46 : Prepared 19 46 := Or.inl (by decide +kernel)
theorem prep19_47 : Prepared 19 47 := Or.inl (by decide +kernel)
theorem prep19_48 : Prepared 19 48 := Or.inl (by decide +kernel)
theorem prep19_49 : Prepared 19 49 := Or.inl (by decide +kernel)

theorem prep19 : ∀ j < 50, Prepared 19 j := by
  have h : Segment (Prepared 19) 0 50 :=
    ⟨prep19_0, prep19_1, prep19_2, prep19_3, prep19_4,
     prep19_5, prep19_6, prep19_7, prep19_8, prep19_9,
     prep19_10, prep19_11, prep19_12, prep19_13, prep19_14,
     prep19_15, prep19_16, prep19_17, prep19_18, prep19_19,
     prep19_20, prep19_21, prep19_22, prep19_23, prep19_24,
     prep19_25, prep19_26, prep19_27, prep19_28, prep19_29,
     prep19_30, prep19_31, prep19_32, prep19_33, prep19_34,
     prep19_35, prep19_36, prep19_37, prep19_38, prep19_39,
     prep19_40, prep19_41, prep19_42, prep19_43, prep19_44,
     prep19_45, prep19_46, prep19_47, prep19_48, prep19_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr19_0_0 : Plan (.leaf .profile) (((((boxAt 19 0).child true false).child true true).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true true (Core.Bisect.divide true false base19_0)))) :=
  .profile ⟨120170731707,161020637899,773315884664654691843308122692012,606125106933396191296493595548076,491006550494246140380292845296044,405159036278774110132533395610028,339440138658360032570431696951724,287711898600082415367129988225452⟩ ⟨2191369606,3714821764,13597914171246287604167635807400,20112926761790529702392180681896,13027455265129090755439768022184,29747987241556272629100924021928,25628323049077226197685279829160,35453780594311710501572262931624⟩ (by decide +kernel)
theorem pr19_0_1 : Plan (.leaf .profile) (((boxAt 19 0).child true true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide true true base19_0)) :=
  .profile ⟨79717323327,120765478425,2374673032932963381764763636064799,1846914858798730217385756644991519,1427175932430398781205376681763359,1146234625094788540569637849784863,925043161957702176078985893896735,761257145187566862810419335389727⟩ ⟨1460913070,3380863040,8517228064981703918966357680774,-1579872198558965472190473117050,25246778412995691945927517201030,14705208912206032245759862956678,20340880226896670221525082497670,31461803888982898796347782914694⟩ (by decide +kernel)
theorem pr19_0_2 : Plan (.leaf .profile) (((boxAt 19 0).child true true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true true base19_0)) :=
  .profile ⟨59787992495,80510318950,3694381155126845029014881840312168,3484977051929330747150620281450344,3181159203487269645606567066644328,2874377410387164530545847581978472,2585963820217225163698235202514792,2324197189996347453768159008305000⟩ ⟨1095684803,2253908693,7456745560757642910898603517910,2087977880038868848720942819286,16350906333945040771116816230358,6976464119798658244822713853910,11288975149955864995246013245398,14729447236155978670034172078038⟩ (by decide +kernel)
theorem plan19_0 : Plan (treeAt 19 0) (boxAt 19 0) base19_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.fork (.coarse _ _) (.fork (.coarse _ _) pr19_0_0))) (.fork pr19_0_1 pr19_0_2))

theorem pr19_1_0 : Plan (.leaf .profile) ((((boxAt 19 1).child true false).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false base19_1))) :=
  .profile ⟨47812453113,60085365854,3810781800915275297638131214720740,3920107857060583144327175946510052,3949421048319288896734569067585252,3901140495106814376494435430440676,3806696427058970402799582738521828,3678974756659735408735825249574628⟩ ⟨1114028507,1690431520,7079148096330838484336857283612,4994482785235058285335860706332,7277655253715882007123533724700,8906132277396267271513977355292,9672092539887431102934435462172,10142858492443820426878605556764⟩ (by decide +kernel)
theorem pr19_1_1 : Plan (.leaf .profile) (((((boxAt 19 1).child true false).child false false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base19_1)))) :=
  .profile ⟨39833750000,47931357840,3145134538350650823056863004529383,3329988504437998164970073591976679,3500041711123650943884567187886823,3640962758335907249651750218306279,3745913372415771186239050333623015,3816002740160705408878714526962407⟩ ⟨1027187500,1351837960,9851106517180198440035105494590,6733378603081999641340236650046,5879084990752206604360398788158,6054141240122939966816639637054,6643119559969432900996901492286,7335607184584858217837783537214⟩ (by decide +kernel)
theorem pr19_1_2 : Plan (.leaf .profile) ((((((boxAt 19 1).child true false).child false false).child true true).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false base19_1))))) :=
  .profile ⟨43568019093,48050262566,3527563741688343826391112484688120,3606177661757989142718222477070584,3675978955292746087928824540729592,3735099409321625659688661589725432,3783407243054276660617945044259064,3821073730852791699158499941191928⟩ ⟨1012615069,1232933234,9541072896008537172054074678250,10468007357162946053296359693290,11541644098237464130736403733482,1020792030187702018183421713386,6236404410257400937105286454250,6388843051528654186124543220714⟩ (by decide +kernel)
theorem pr19_1_3 : Plan (.leaf .profile) (((boxAt 19 1).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false base19_1)) :=
  .profile ⟨40031875000,60382739213,3167661871852493993954786388918542,3627702445744099457877701607997710,3994193100578677821049913816301838,4007952639861268427839809210728718,3880450169764074013234901510701326,3663287404020416298693694705811726⟩ ⟨730000000,1393058162,10614491711422899437276027174933,-880961974624955117963532287979,18373028616842395501932382797845,201939317099340503580303966229,6320422192434836093733933432853,7785962918290327701674360061973⟩ (by decide +kernel)
theorem pr19_1_4 : Plan (.leaf .profile) ((boxAt 19 1).child true true) (Core.Bisect.divide true true base19_1) :=
  .profile ⟨29865979381,40230000000,1972739166494992720976226519695140,2208780569293610571680856776458020,2437605791136607709840515295166244,2696109093807801826252564540505892,2957352824566073988577848726994724,3189998183023211004825964784205604⟩ ⟨547328959,1126250000,18452271830413381451596161406887,1762329274089149720819877336999,2713657863428205537665107941287,5431566165111744100211484055463,12389909540933588097649175222183,6856495804247299143835694192551⟩ (by decide +kernel)
theorem plan19_1 : Plan (treeAt 19 1) (boxAt 19 1) base19_1 :=
  (.fork (.fork (.fork pr19_1_0 (.fork pr19_1_1 (.fork pr19_1_2 (.coarse _ _)))) pr19_1_3) pr19_1_4)

theorem pr19_2_0 : Plan (.leaf .profile) (boxAt 19 2) base19_2 :=
  .profile ⟨19879600748,30163074040,1015465432043864441174236613468968,1015465432043864441174236613468968,1015465432043864441174236613468968,1015465432043864441174236613468968,1015465432043864441174236613468968,1015465432043864441174236613468968⟩ ⟨364316905,844423618,4576029197647082207260568453120,4576029197647082207260568453120,4576029197647082207260568453120,4576029197647082207260568453120,4576029197647082207260568453120,4576029197647082207260568453120⟩ (by decide +kernel)
theorem plan19_2 : Plan (treeAt 19 2) (boxAt 19 2) base19_2 :=
  pr19_2_0

theorem pr19_3_0 : Plan (.leaf .profile) (boxAt 19 3) base19_3 :=
  .profile ⟨14870275314,20077354960,597494815891742403867536964905462,694941786007976409556262556199414,739788787252133568968431624186358,808713994377918915647804567382518,933831877799640763180799984069110,1034945981987818233762318321379830⟩ ⟨272515165,562071117,15118190837678135783798920484276,14309703922589443552547392492980,8085270814789947104498813015476,2262931483763950487585429689780,-1113756823772525119068507695692,18258927980447337292852117935540⟩ (by decide +kernel)
theorem plan19_3 : Plan (treeAt 19 3) (boxAt 19 3) base19_3 :=
  pr19_3_0

theorem pr19_4_0 : Plan (.leaf .profile) (boxAt 19 4) base19_4 :=
  .profile ⟨11855282738,15018198787,371690742259035079234986027504611,409630947702662334097158790173667,431997889182696601738579955143651,509519455921188962107377747743715,555601971363561713757345032426467,611525754617036522917722037670883⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan19_4 : Plan (treeAt 19 4) (boxAt 19 4) base19_4 :=
  pr19_4_0

theorem pr19_5_0 : Plan (.leaf .profile) (boxAt 19 5) base19_5 :=
  .profile ⟨9841568869,11973214286,249058863892742800096518355538529,272002719998575945106939012436577,292255959143259828985694665298529,312989234895281791249753044144737,360183360072133000179572431639137,376790687362317013446428980400737⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan19_5 : Plan (treeAt 19 5) (boxAt 19 5) base19_5 :=
  pr19_5_0

theorem pr19_6_0 : Plan (.leaf .profile) (boxAt 19 6) base19_6 :=
  .profile ⟨8394889357,9939468808,179259832443642494855702966313374,190077297139405957237871812944286,202561041150494584942726186934686,220668410608882199459736842805662,237844818409198450442700434579870,254302058539208732678931390013854⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan19_6 : Plan (treeAt 19 6) (boxAt 19 6) base19_6 :=
  pr19_6_0

end Stage8Universal.D128.Candidate
