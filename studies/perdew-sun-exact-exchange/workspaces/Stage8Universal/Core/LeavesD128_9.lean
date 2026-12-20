import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_0 : Nat := baseWord 9 0
theorem init9_0 : initialOK (boxAt 9 0) (cachedGrid 9 0) base9_0 = true ∧
    basicTree 9 0 base9_0 = true := by constructor <;> decide +kernel
theorem prep9_0 : Prepared 9 0 := Or.inr ⟨base9_0,init9_0⟩
def base9_1 : Nat := baseWord 9 1
theorem init9_1 : initialOK (boxAt 9 1) (cachedGrid 9 1) base9_1 = true ∧
    basicTree 9 1 base9_1 = true := by constructor <;> decide +kernel
theorem prep9_1 : Prepared 9 1 := Or.inr ⟨base9_1,init9_1⟩
def base9_2 : Nat := baseWord 9 2
theorem init9_2 : initialOK (boxAt 9 2) (cachedGrid 9 2) base9_2 = true ∧
    basicTree 9 2 base9_2 = true := by constructor <;> decide +kernel
theorem prep9_2 : Prepared 9 2 := Or.inr ⟨base9_2,init9_2⟩
def base9_3 : Nat := baseWord 9 3
theorem init9_3 : initialOK (boxAt 9 3) (cachedGrid 9 3) base9_3 = true ∧
    basicTree 9 3 base9_3 = true := by constructor <;> decide +kernel
theorem prep9_3 : Prepared 9 3 := Or.inr ⟨base9_3,init9_3⟩
def base9_4 : Nat := baseWord 9 4
theorem init9_4 : initialOK (boxAt 9 4) (cachedGrid 9 4) base9_4 = true ∧
    basicTree 9 4 base9_4 = true := by constructor <;> decide +kernel
theorem prep9_4 : Prepared 9 4 := Or.inr ⟨base9_4,init9_4⟩
def base9_5 : Nat := baseWord 9 5
theorem init9_5 : initialOK (boxAt 9 5) (cachedGrid 9 5) base9_5 = true ∧
    basicTree 9 5 base9_5 = true := by constructor <;> decide +kernel
theorem prep9_5 : Prepared 9 5 := Or.inr ⟨base9_5,init9_5⟩
def base9_6 : Nat := baseWord 9 6
theorem init9_6 : initialOK (boxAt 9 6) (cachedGrid 9 6) base9_6 = true ∧
    basicTree 9 6 base9_6 = true := by constructor <;> decide +kernel
theorem prep9_6 : Prepared 9 6 := Or.inr ⟨base9_6,init9_6⟩
def base9_7 : Nat := baseWord 9 7
theorem init9_7 : initialOK (boxAt 9 7) (cachedGrid 9 7) base9_7 = true ∧
    basicTree 9 7 base9_7 = true := by constructor <;> decide +kernel
theorem prep9_7 : Prepared 9 7 := Or.inr ⟨base9_7,init9_7⟩
def base9_8 : Nat := baseWord 9 8
theorem init9_8 : initialOK (boxAt 9 8) (cachedGrid 9 8) base9_8 = true ∧
    basicTree 9 8 base9_8 = true := by constructor <;> decide +kernel
theorem prep9_8 : Prepared 9 8 := Or.inr ⟨base9_8,init9_8⟩
def base9_9 : Nat := baseWord 9 9
theorem init9_9 : initialOK (boxAt 9 9) (cachedGrid 9 9) base9_9 = true ∧
    basicTree 9 9 base9_9 = true := by constructor <;> decide +kernel
theorem prep9_9 : Prepared 9 9 := Or.inr ⟨base9_9,init9_9⟩
def base9_10 : Nat := baseWord 9 10
theorem init9_10 : initialOK (boxAt 9 10) (cachedGrid 9 10) base9_10 = true ∧
    basicTree 9 10 base9_10 = true := by constructor <;> decide +kernel
theorem prep9_10 : Prepared 9 10 := Or.inr ⟨base9_10,init9_10⟩
def base9_11 : Nat := baseWord 9 11
theorem init9_11 : initialOK (boxAt 9 11) (cachedGrid 9 11) base9_11 = true ∧
    basicTree 9 11 base9_11 = true := by constructor <;> decide +kernel
theorem prep9_11 : Prepared 9 11 := Or.inr ⟨base9_11,init9_11⟩
def base9_12 : Nat := baseWord 9 12
theorem init9_12 : initialOK (boxAt 9 12) (cachedGrid 9 12) base9_12 = true ∧
    basicTree 9 12 base9_12 = true := by constructor <;> decide +kernel
theorem prep9_12 : Prepared 9 12 := Or.inr ⟨base9_12,init9_12⟩
def base9_13 : Nat := baseWord 9 13
theorem init9_13 : initialOK (boxAt 9 13) (cachedGrid 9 13) base9_13 = true ∧
    basicTree 9 13 base9_13 = true := by constructor <;> decide +kernel
theorem prep9_13 : Prepared 9 13 := Or.inr ⟨base9_13,init9_13⟩
def base9_14 : Nat := baseWord 9 14
theorem init9_14 : initialOK (boxAt 9 14) (cachedGrid 9 14) base9_14 = true ∧
    basicTree 9 14 base9_14 = true := by constructor <;> decide +kernel
theorem prep9_14 : Prepared 9 14 := Or.inr ⟨base9_14,init9_14⟩
def base9_15 : Nat := baseWord 9 15
theorem init9_15 : initialOK (boxAt 9 15) (cachedGrid 9 15) base9_15 = true ∧
    basicTree 9 15 base9_15 = true := by constructor <;> decide +kernel
theorem prep9_15 : Prepared 9 15 := Or.inr ⟨base9_15,init9_15⟩
def base9_16 : Nat := baseWord 9 16
theorem init9_16 : initialOK (boxAt 9 16) (cachedGrid 9 16) base9_16 = true ∧
    basicTree 9 16 base9_16 = true := by constructor <;> decide +kernel
theorem prep9_16 : Prepared 9 16 := Or.inr ⟨base9_16,init9_16⟩
def base9_17 : Nat := baseWord 9 17
theorem init9_17 : initialOK (boxAt 9 17) (cachedGrid 9 17) base9_17 = true ∧
    basicTree 9 17 base9_17 = true := by constructor <;> decide +kernel
theorem prep9_17 : Prepared 9 17 := Or.inr ⟨base9_17,init9_17⟩
def base9_18 : Nat := baseWord 9 18
theorem init9_18 : initialOK (boxAt 9 18) (cachedGrid 9 18) base9_18 = true ∧
    basicTree 9 18 base9_18 = true := by constructor <;> decide +kernel
theorem prep9_18 : Prepared 9 18 := Or.inr ⟨base9_18,init9_18⟩
def base9_19 : Nat := baseWord 9 19
theorem init9_19 : initialOK (boxAt 9 19) (cachedGrid 9 19) base9_19 = true ∧
    basicTree 9 19 base9_19 = true := by constructor <;> decide +kernel
theorem prep9_19 : Prepared 9 19 := Or.inr ⟨base9_19,init9_19⟩
def base9_20 : Nat := baseWord 9 20
theorem init9_20 : initialOK (boxAt 9 20) (cachedGrid 9 20) base9_20 = true ∧
    basicTree 9 20 base9_20 = true := by constructor <;> decide +kernel
theorem prep9_20 : Prepared 9 20 := Or.inr ⟨base9_20,init9_20⟩
def base9_21 : Nat := baseWord 9 21
theorem init9_21 : initialOK (boxAt 9 21) (cachedGrid 9 21) base9_21 = true ∧
    basicTree 9 21 base9_21 = true := by constructor <;> decide +kernel
theorem prep9_21 : Prepared 9 21 := Or.inr ⟨base9_21,init9_21⟩
def base9_22 : Nat := baseWord 9 22
theorem init9_22 : initialOK (boxAt 9 22) (cachedGrid 9 22) base9_22 = true ∧
    basicTree 9 22 base9_22 = true := by constructor <;> decide +kernel
theorem prep9_22 : Prepared 9 22 := Or.inr ⟨base9_22,init9_22⟩
def base9_23 : Nat := baseWord 9 23
theorem init9_23 : initialOK (boxAt 9 23) (cachedGrid 9 23) base9_23 = true ∧
    basicTree 9 23 base9_23 = true := by constructor <;> decide +kernel
theorem prep9_23 : Prepared 9 23 := Or.inr ⟨base9_23,init9_23⟩
def base9_24 : Nat := baseWord 9 24
theorem init9_24 : initialOK (boxAt 9 24) (cachedGrid 9 24) base9_24 = true ∧
    basicTree 9 24 base9_24 = true := by constructor <;> decide +kernel
theorem prep9_24 : Prepared 9 24 := Or.inr ⟨base9_24,init9_24⟩
theorem prep9_25 : Prepared 9 25 := Or.inl (by decide +kernel)
theorem prep9_26 : Prepared 9 26 := Or.inl (by decide +kernel)
theorem prep9_27 : Prepared 9 27 := Or.inl (by decide +kernel)
theorem prep9_28 : Prepared 9 28 := Or.inl (by decide +kernel)
theorem prep9_29 : Prepared 9 29 := Or.inl (by decide +kernel)
theorem prep9_30 : Prepared 9 30 := Or.inl (by decide +kernel)
theorem prep9_31 : Prepared 9 31 := Or.inl (by decide +kernel)
theorem prep9_32 : Prepared 9 32 := Or.inl (by decide +kernel)
theorem prep9_33 : Prepared 9 33 := Or.inl (by decide +kernel)
theorem prep9_34 : Prepared 9 34 := Or.inl (by decide +kernel)
theorem prep9_35 : Prepared 9 35 := Or.inl (by decide +kernel)
theorem prep9_36 : Prepared 9 36 := Or.inl (by decide +kernel)
theorem prep9_37 : Prepared 9 37 := Or.inl (by decide +kernel)
theorem prep9_38 : Prepared 9 38 := Or.inl (by decide +kernel)
theorem prep9_39 : Prepared 9 39 := Or.inl (by decide +kernel)
theorem prep9_40 : Prepared 9 40 := Or.inl (by decide +kernel)
theorem prep9_41 : Prepared 9 41 := Or.inl (by decide +kernel)
theorem prep9_42 : Prepared 9 42 := Or.inl (by decide +kernel)
theorem prep9_43 : Prepared 9 43 := Or.inl (by decide +kernel)
def base9_44 : Nat := baseWord 9 44
theorem init9_44 : initialOK (boxAt 9 44) (cachedGrid 9 44) base9_44 = true ∧
    basicTree 9 44 base9_44 = true := by constructor <;> decide +kernel
theorem prep9_44 : Prepared 9 44 := Or.inr ⟨base9_44,init9_44⟩
def base9_45 : Nat := baseWord 9 45
theorem init9_45 : initialOK (boxAt 9 45) (cachedGrid 9 45) base9_45 = true ∧
    basicTree 9 45 base9_45 = true := by constructor <;> decide +kernel
theorem prep9_45 : Prepared 9 45 := Or.inr ⟨base9_45,init9_45⟩
def base9_46 : Nat := baseWord 9 46
theorem init9_46 : initialOK (boxAt 9 46) (cachedGrid 9 46) base9_46 = true ∧
    basicTree 9 46 base9_46 = true := by constructor <;> decide +kernel
theorem prep9_46 : Prepared 9 46 := Or.inr ⟨base9_46,init9_46⟩
def base9_47 : Nat := baseWord 9 47
theorem init9_47 : initialOK (boxAt 9 47) (cachedGrid 9 47) base9_47 = true ∧
    basicTree 9 47 base9_47 = true := by constructor <;> decide +kernel
theorem prep9_47 : Prepared 9 47 := Or.inr ⟨base9_47,init9_47⟩
def base9_48 : Nat := baseWord 9 48
theorem init9_48 : initialOK (boxAt 9 48) (cachedGrid 9 48) base9_48 = true ∧
    basicTree 9 48 base9_48 = true := by constructor <;> decide +kernel
theorem prep9_48 : Prepared 9 48 := Or.inr ⟨base9_48,init9_48⟩
def base9_49 : Nat := baseWord 9 49
theorem init9_49 : initialOK (boxAt 9 49) (cachedGrid 9 49) base9_49 = true ∧
    basicTree 9 49 base9_49 = true := by constructor <;> decide +kernel
theorem prep9_49 : Prepared 9 49 := Or.inr ⟨base9_49,init9_49⟩

theorem prep9 : ∀ j < 50, Prepared 9 j := by
  have h : Segment (Prepared 9) 0 50 :=
    ⟨prep9_0, prep9_1, prep9_2, prep9_3, prep9_4,
     prep9_5, prep9_6, prep9_7, prep9_8, prep9_9,
     prep9_10, prep9_11, prep9_12, prep9_13, prep9_14,
     prep9_15, prep9_16, prep9_17, prep9_18, prep9_19,
     prep9_20, prep9_21, prep9_22, prep9_23, prep9_24,
     prep9_25, prep9_26, prep9_27, prep9_28, prep9_29,
     prep9_30, prep9_31, prep9_32, prep9_33, prep9_34,
     prep9_35, prep9_36, prep9_37, prep9_38, prep9_39,
     prep9_40, prep9_41, prep9_42, prep9_43, prep9_44,
     prep9_45, prep9_46, prep9_47, prep9_48, prep9_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr9_13_0 : Plan (.leaf .profile) (boxAt 9 13) base9_13 :=
  .profile ⟨3171257634,3569180684,27249985969111186992555725097285,24015231780158664186549145372997,42238645765527453077923480668485,23143418910723792438971970029893,31067182453231700648801039485253,32263371239516734273425730636101⟩ ⟨804686526,993624526,13250200538068446384422184275062,14012845325061084562129049078902,5499443466394657602134765194358,8032482667726221751121573039222,8445891919228703654749960916086,9158929884658501075651946073206⟩ (by decide +kernel)
theorem plan9_13 : Plan (treeAt 9 13) (boxAt 9 13) base9_13 :=
  pr9_13_0

theorem pr9_14_0 : Plan (.leaf .profile) (boxAt 9 14) base9_14 :=
  .profile ⟨2926164462,3279571233,23820755824612565598875247624434,24913210893657985223020338135282,26082250258959634195820764381426,27216224800445740503336930427122,25341869794144668955089965072626,30273040607610375205851157676274⟩ ⟨742495687,913000125,10974174688054491223992673674313,12085856783289556054797292840009,14020417581311908331531526906953,13045981340484473184752484918345,7797603124340938422712676557897,8722132445670563854762231374921⟩ (by decide +kernel)
theorem plan9_14 : Plan (treeAt 9 14) (boxAt 9 14) base9_14 :=
  pr9_14_0

theorem pr9_15_0 : Plan (.leaf .profile) (boxAt 9 15) base9_15 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan9_15 : Plan (treeAt 9 15) (boxAt 9 15) base9_15 :=
  pr9_15_0

theorem pr9_16_0 : Plan (.leaf .profile) (boxAt 9 16) base9_16 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan9_16 : Plan (treeAt 9 16) (boxAt 9 16) base9_16 :=
  pr9_16_0

theorem pr9_17_0 : Plan (.leaf .profile) (boxAt 9 17) base9_17 :=
  .profile ⟨2251219003,3200000000,14689453774653343342593891631104,17619452896481368398534105104384,21180127133931551391802753810432,19891854829589481970718642012160,26561948077792254858493423517696,27431168298756494466800926326784⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan9_17 : Plan (treeAt 9 17) (boxAt 9 17) base9_17 :=
  pr9_17_0

theorem pr9_18_0 : Plan (.leaf .profile) (boxAt 9 18) base9_18 :=
  .profile ⟨2184135977,2421944036,13782012265509547409155884324565,14310388457078879489622900741845,15121217449112839463114559461077,15894143978316074510599631673045,16621559098089274404417312659157,17297939367632499037346159400661⟩ ⟨554210661,674245214,18771557080168360121710711408811,15006260220155882537453157615787,13059602396498573274540771379371,11679667796692627113966059653291,10772233511496016904227970091179,10379370003049486697698153990315⟩ (by decide +kernel)
theorem plan9_18 : Plan (treeAt 9 18) (boxAt 9 18) base9_18 :=
  pr9_18_0

theorem pr9_19_0 : Plan (.leaf .profile) ((boxAt 9 19).child false false) (Core.Bisect.divide false false base9_19) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨552521850,628809340,18748450105508898450726693499657,16848751159723422397397852091145,14978159399460826432166559871753,13639130299879236687925223748361,12627193219126864437112978141961,11864493471956679408886515626761⟩ (by decide +kernel)
theorem pr9_19_1 : Plan (.leaf .profile) ((boxAt 9 19).child false true) (Core.Bisect.divide false true base9_19) :=
  .profile ⟨2075014032,2258734656,12318261421888224325321551721262,12738567190486010223682917970734,13227524064107215554109043585838,13778765679477189811459495244590,14366108086270463586085365035822,14776146840304087006138598896430⟩ ⟨517681019,591510001,13920453812769382573607053728160,16300856840119016676140459006368,19308229875129713389695010118048,21686995930693330796918480345504,12835583828245755964269351180704,14456915929863548690278287448480⟩ (by decide +kernel)
theorem plan9_19 : Plan (treeAt 9 19) (boxAt 9 19) base9_19 :=
  (.fork pr9_19_0 pr9_19_1)

theorem pr9_20_0 : Plan (.leaf .profile) (boxAt 9 20) base9_20 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨484139482,587362682,10415546293923358863241853040871,11325187764336292927317599353063,13895580345331086606298918451431,19834996060605966745427618592999,20836076582033182674376932489447,11578832963279450986822615988455⟩ (by decide +kernel)
theorem plan9_20 : Plan (treeAt 9 20) (boxAt 9 20) base9_20 :=
  pr9_20_0

theorem pr9_21_0 : Plan (.leaf .profile) (boxAt 9 21) base9_21 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan9_21 : Plan (treeAt 9 21) (boxAt 9 21) base9_21 :=
  pr9_21_0

theorem pr9_22_0 : Plan (.leaf .profile) (boxAt 9 22) base9_22 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan9_22 : Plan (treeAt 9 22) (boxAt 9 22) base9_22 :=
  pr9_22_0

theorem pr9_45_0 : Plan (.leaf .profile) (((boxAt 9 45).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false base9_45)) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr9_45_1 : Plan (.leaf .profile) (((boxAt 9 45).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false base9_45)) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr9_45_2 : Plan (.leaf .profile) ((((boxAt 9 45).child false true).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true base9_45))) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan9_45 : Plan (treeAt 9 45) (boxAt 9 45) base9_45 :=
  (.fork (.fork pr9_45_0 pr9_45_1) (.fork (.simple _ _) (.fork pr9_45_2 (.simple _ _))))

theorem pr9_46_0 : Plan (.leaf .profile) ((boxAt 9 46).child false false) (Core.Bisect.divide false false base9_46) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr9_46_1 : Plan (.leaf .profile) ((((boxAt 9 46).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true base9_46))) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr9_46_2 : Plan (.leaf .profile) ((((boxAt 9 46).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true base9_46))) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr9_46_3 : Plan (.leaf .profile) (((boxAt 9 46).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true base9_46)) :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan9_46 : Plan (treeAt 9 46) (boxAt 9 46) base9_46 :=
  (.fork pr9_46_0 (.fork (.fork pr9_46_1 pr9_46_2) pr9_46_3))

theorem pr9_47_0 : Plan (.leaf .profile) (boxAt 9 47) base9_47 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan9_47 : Plan (treeAt 9 47) (boxAt 9 47) base9_47 :=
  pr9_47_0

theorem pr9_48_0 : Plan (.leaf .profile) (boxAt 9 48) base9_48 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨365807712,442989357,10365430944481156740012799565856,9410636245807962407697599832096,8644656188330426428193495195680,7955672255034577045904607813664,9637928704638492509164064350240,9882428750187180118971156668448⟩ (by decide +kernel)
theorem plan9_48 : Plan (treeAt 9 48) (boxAt 9 48) base9_48 :=
  pr9_48_0

theorem pr9_49_0 : Plan (.leaf .profile) (boxAt 9 49) base9_49 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨390435397,447082520,9139624444004312841161341751423,8764880327326314399225343201407,8539540896113830527370263875711,9242981487467335923161703469183,9820882658919061781936971534463,9935025413229038747971455635583⟩ (by decide +kernel)
theorem plan9_49 : Plan (treeAt 9 49) (boxAt 9 49) base9_49 :=
  pr9_49_0

end Stage8Universal.D128.Candidate
