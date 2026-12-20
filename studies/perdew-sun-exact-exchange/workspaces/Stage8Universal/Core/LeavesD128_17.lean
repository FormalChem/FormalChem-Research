import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_0 : Nat := baseWord 17 0
theorem init17_0 : initialOK (boxAt 17 0) (cachedGrid 17 0) base17_0 = true ∧
    basicTree 17 0 base17_0 = true := by constructor <;> decide +kernel
theorem prep17_0 : Prepared 17 0 := Or.inr ⟨base17_0,init17_0⟩
def base17_1 : Nat := baseWord 17 1
theorem init17_1 : initialOK (boxAt 17 1) (cachedGrid 17 1) base17_1 = true ∧
    basicTree 17 1 base17_1 = true := by constructor <;> decide +kernel
theorem prep17_1 : Prepared 17 1 := Or.inr ⟨base17_1,init17_1⟩
def base17_2 : Nat := baseWord 17 2
theorem init17_2 : initialOK (boxAt 17 2) (cachedGrid 17 2) base17_2 = true ∧
    basicTree 17 2 base17_2 = true := by constructor <;> decide +kernel
theorem prep17_2 : Prepared 17 2 := Or.inr ⟨base17_2,init17_2⟩
def base17_3 : Nat := baseWord 17 3
theorem init17_3 : initialOK (boxAt 17 3) (cachedGrid 17 3) base17_3 = true ∧
    basicTree 17 3 base17_3 = true := by constructor <;> decide +kernel
theorem prep17_3 : Prepared 17 3 := Or.inr ⟨base17_3,init17_3⟩
def base17_4 : Nat := baseWord 17 4
theorem init17_4 : initialOK (boxAt 17 4) (cachedGrid 17 4) base17_4 = true ∧
    basicTree 17 4 base17_4 = true := by constructor <;> decide +kernel
theorem prep17_4 : Prepared 17 4 := Or.inr ⟨base17_4,init17_4⟩
def base17_5 : Nat := baseWord 17 5
theorem init17_5 : initialOK (boxAt 17 5) (cachedGrid 17 5) base17_5 = true ∧
    basicTree 17 5 base17_5 = true := by constructor <;> decide +kernel
theorem prep17_5 : Prepared 17 5 := Or.inr ⟨base17_5,init17_5⟩
def base17_6 : Nat := baseWord 17 6
theorem init17_6 : initialOK (boxAt 17 6) (cachedGrid 17 6) base17_6 = true ∧
    basicTree 17 6 base17_6 = true := by constructor <;> decide +kernel
theorem prep17_6 : Prepared 17 6 := Or.inr ⟨base17_6,init17_6⟩
def base17_7 : Nat := baseWord 17 7
theorem init17_7 : initialOK (boxAt 17 7) (cachedGrid 17 7) base17_7 = true ∧
    basicTree 17 7 base17_7 = true := by constructor <;> decide +kernel
theorem prep17_7 : Prepared 17 7 := Or.inr ⟨base17_7,init17_7⟩
def base17_8 : Nat := baseWord 17 8
theorem init17_8 : initialOK (boxAt 17 8) (cachedGrid 17 8) base17_8 = true ∧
    basicTree 17 8 base17_8 = true := by constructor <;> decide +kernel
theorem prep17_8 : Prepared 17 8 := Or.inr ⟨base17_8,init17_8⟩
def base17_9 : Nat := baseWord 17 9
theorem init17_9 : initialOK (boxAt 17 9) (cachedGrid 17 9) base17_9 = true ∧
    basicTree 17 9 base17_9 = true := by constructor <;> decide +kernel
theorem prep17_9 : Prepared 17 9 := Or.inr ⟨base17_9,init17_9⟩
def base17_10 : Nat := baseWord 17 10
theorem init17_10 : initialOK (boxAt 17 10) (cachedGrid 17 10) base17_10 = true ∧
    basicTree 17 10 base17_10 = true := by constructor <;> decide +kernel
theorem prep17_10 : Prepared 17 10 := Or.inr ⟨base17_10,init17_10⟩
def base17_11 : Nat := baseWord 17 11
theorem init17_11 : initialOK (boxAt 17 11) (cachedGrid 17 11) base17_11 = true ∧
    basicTree 17 11 base17_11 = true := by constructor <;> decide +kernel
theorem prep17_11 : Prepared 17 11 := Or.inr ⟨base17_11,init17_11⟩
def base17_12 : Nat := baseWord 17 12
theorem init17_12 : initialOK (boxAt 17 12) (cachedGrid 17 12) base17_12 = true ∧
    basicTree 17 12 base17_12 = true := by constructor <;> decide +kernel
theorem prep17_12 : Prepared 17 12 := Or.inr ⟨base17_12,init17_12⟩
def base17_13 : Nat := baseWord 17 13
theorem init17_13 : initialOK (boxAt 17 13) (cachedGrid 17 13) base17_13 = true ∧
    basicTree 17 13 base17_13 = true := by constructor <;> decide +kernel
theorem prep17_13 : Prepared 17 13 := Or.inr ⟨base17_13,init17_13⟩
theorem prep17_14 : Prepared 17 14 := Or.inl (by decide +kernel)
theorem prep17_15 : Prepared 17 15 := Or.inl (by decide +kernel)
theorem prep17_16 : Prepared 17 16 := Or.inl (by decide +kernel)
theorem prep17_17 : Prepared 17 17 := Or.inl (by decide +kernel)
theorem prep17_18 : Prepared 17 18 := Or.inl (by decide +kernel)
theorem prep17_19 : Prepared 17 19 := Or.inl (by decide +kernel)
theorem prep17_20 : Prepared 17 20 := Or.inl (by decide +kernel)
theorem prep17_21 : Prepared 17 21 := Or.inl (by decide +kernel)
theorem prep17_22 : Prepared 17 22 := Or.inl (by decide +kernel)
theorem prep17_23 : Prepared 17 23 := Or.inl (by decide +kernel)
theorem prep17_24 : Prepared 17 24 := Or.inl (by decide +kernel)
theorem prep17_25 : Prepared 17 25 := Or.inl (by decide +kernel)
theorem prep17_26 : Prepared 17 26 := Or.inl (by decide +kernel)
theorem prep17_27 : Prepared 17 27 := Or.inl (by decide +kernel)
theorem prep17_28 : Prepared 17 28 := Or.inl (by decide +kernel)
theorem prep17_29 : Prepared 17 29 := Or.inl (by decide +kernel)
theorem prep17_30 : Prepared 17 30 := Or.inl (by decide +kernel)
theorem prep17_31 : Prepared 17 31 := Or.inl (by decide +kernel)
theorem prep17_32 : Prepared 17 32 := Or.inl (by decide +kernel)
theorem prep17_33 : Prepared 17 33 := Or.inl (by decide +kernel)
theorem prep17_34 : Prepared 17 34 := Or.inl (by decide +kernel)
theorem prep17_35 : Prepared 17 35 := Or.inl (by decide +kernel)
theorem prep17_36 : Prepared 17 36 := Or.inl (by decide +kernel)
theorem prep17_37 : Prepared 17 37 := Or.inl (by decide +kernel)
theorem prep17_38 : Prepared 17 38 := Or.inl (by decide +kernel)
theorem prep17_39 : Prepared 17 39 := Or.inl (by decide +kernel)
theorem prep17_40 : Prepared 17 40 := Or.inl (by decide +kernel)
theorem prep17_41 : Prepared 17 41 := Or.inl (by decide +kernel)
theorem prep17_42 : Prepared 17 42 := Or.inl (by decide +kernel)
theorem prep17_43 : Prepared 17 43 := Or.inl (by decide +kernel)
theorem prep17_44 : Prepared 17 44 := Or.inl (by decide +kernel)
theorem prep17_45 : Prepared 17 45 := Or.inl (by decide +kernel)
theorem prep17_46 : Prepared 17 46 := Or.inl (by decide +kernel)
theorem prep17_47 : Prepared 17 47 := Or.inl (by decide +kernel)
theorem prep17_48 : Prepared 17 48 := Or.inl (by decide +kernel)
theorem prep17_49 : Prepared 17 49 := Or.inl (by decide +kernel)

theorem prep17 : ∀ j < 50, Prepared 17 j := by
  have h : Segment (Prepared 17) 0 50 :=
    ⟨prep17_0, prep17_1, prep17_2, prep17_3, prep17_4,
     prep17_5, prep17_6, prep17_7, prep17_8, prep17_9,
     prep17_10, prep17_11, prep17_12, prep17_13, prep17_14,
     prep17_15, prep17_16, prep17_17, prep17_18, prep17_19,
     prep17_20, prep17_21, prep17_22, prep17_23, prep17_24,
     prep17_25, prep17_26, prep17_27, prep17_28, prep17_29,
     prep17_30, prep17_31, prep17_32, prep17_33, prep17_34,
     prep17_35, prep17_36, prep17_37, prep17_38, prep17_39,
     prep17_40, prep17_41, prep17_42, prep17_43, prep17_44,
     prep17_45, prep17_46, prep17_47, prep17_48, prep17_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr17_0_0 : Plan (.leaf .profile) ((((boxAt 17 0).child true true).child true false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide true true base17_0))) :=
  .profile ⟨93169230769,118138836773,1631150550088933293172784009197056,1400269528684536675823085668152832,1210048441049337675537933471462912,1054628738284013258787627770983936,924904163386802125514162894419456,816217819178583776528186361394688⟩ ⟨3854409005,6495309569,35824695451151442853904074641161,49234435779024784749799980109577,53599649475560921535289321557769,65329870540307670635998399663881,91191863602039946410768753200905,110792312563388897084821001441033⟩ (by decide +kernel)
theorem pr17_0_1 : Plan (.leaf .profile) (((((boxAt 17 0).child true true).child true false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true true base17_0)))) :=
  .profile ⟨77641025641,93840150094,2510290733209731285641802396962458,2294995408730167475245655658303130,2093336020985388625466076282195610,1911291961218252211448324687629978,1747366901764040733176129336872602,1600427016798434858779621213310618⟩ ⟨3771106941,5196247655,37509763978171790359112589308538,36672013049405567503662400205434,47161735290214155286950236189306,54727570522112587453685008495226,62613837804064108600628102361722,71270620637747357447119235248762⟩ (by decide +kernel)
theorem pr17_0_2 : Plan (.leaf .profile) ((((((boxAt 17 0).child true true).child true false).child true true).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true true base17_0))))) :=
  .profile ⟨85309227358,94511069419,2035944498779608350934300396818321,1931290976737313283004876393484177,1832456864867756875257575050252177,1739437646352273208653350124851089,1652187566856966036793593300455313,1570278792690907421428392353271697⟩ ⟨3504008186,4525328331,31371986219548918330687194497032,33840385358335670904836117856264,34428861742268670784416562380808,42859476347825338774707901661192,44784100030435787787483790540808,52689480235137523337597189980168⟩ (by decide +kernel)
theorem pr17_0_3 : Plan (.leaf .profile) (((((((boxAt 17 0).child true true).child true false).child true true).child false true).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true true base17_0)))))) :=
  .profile ⟨72775002326,90048760153,2843947878562286439389203705888768,2601443830803884296519727269806080,2365393228213154038056392136327168,2150183433845640768499189878358016,1955864818284777560751427408625664,1781841795654271521796997039259648⟩ ⟨3491557223,4113934846,31227474968880138727224403457108,32606482903033235673507973461076,35795735701274391365947632809044,31759444429786032183284676326484,38438964571207274494594488628308,48201216767502938950406389003348⟩ (by decide +kernel)
theorem pr17_0_4 : Plan (.leaf .profile) (((((((boxAt 17 0).child true true).child true false).child true true).child false true).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide true true base17_0)))))) :=
  .profile ⟨72775002326,90048760153,2843947878562286439389203705888768,2601443830803884296519727269806080,2365393228213154038056392136327168,2150183433845640768499189878358016,1955864818284777560751427408625664,1781841795654271521796997039259648⟩ ⟨3212007504,3808971517,27573340661554821018945875349224,30093123566579276930856690388712,27775369487629351570228514655976,28128635067512757692266695102184,34206414303200060966531291156200,39054699938863357681789418868456⟩ (by decide +kernel)
theorem pr17_0_5 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨72775002326,90048760153,2843947878562286439389203705888768,2601443830803884296519727269806080,2365393228213154038056392136327168,2150183433845640768499189878358016,1955864818284777560751427408625664,1781841795654271521796997039259648⟩ ⟨3888630393,4330206379,41493693634194485582666178436754,23286952656531657183229979336338,72922267340829398237036606856850,30984772004505189109923989888658,48058784506410499455171379011218,49421749694939037301475002752658⟩ (by decide +kernel)
theorem pr17_0_6 : Plan (.leaf .profile) ((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false false).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))) :=
  .profile ⟨72775002326,90048760153,2843947878562286439389203705888768,2601443830803884296519727269806080,2365393228213154038056392136327168,2150183433845640768499189878358016,1955864818284777560751427408625664,1781841795654271521796997039259648⟩ ⟨3943935547,4156998124,40652126538865117598963486713214,39711188258921874159113405490558,50056690610469288600918453413246,47101791882425934913565787448702,49591450091917277516921038202238,47001626488720191562848944022910⟩ (by decide +kernel)
theorem pr17_0_7 : Plan (.leaf .profile) ((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false false).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))) :=
  .profile ⟨71668639053,73205459295,2921813131728672248224680218148528,2900122571353847951375811291070128,2878495549634852321969294903819952,2856759780488322298505370976599728,2835326985681570580350585603833520,2813759259967578906540878011252400⟩ ⟨3868090633,4075488357,41113536271363490739937298348503,42134197609065398180453609896407,32238763864614567124433414126039,44348284095519213023992487082455,46956210227910445005319074478551,47876354999838022574357909338583⟩ (by decide +kernel)
theorem pr17_0_8 : Plan (.leaf .profile) (((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0)))))))) :=
  .profile ⟨71797662000,74803752346,2912712370857357773250421208579009,2870262538334241832575886724103105,2828035956838052201763541447015361,2785948684794196996493365704063937,2744134010227265728538687410731969,2702651006915279587308115444562881⟩ ⟨3739067686,4022814259,36283839433594796075146001406677,38335187706135053906021916760789,40988730904795438663148712123093,43761940193546281642580422056661,34338312658530936282593606654677,45469018627275727296859978750677⟩ (by decide +kernel)
theorem pr17_0_9 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨72775002326,90048760153,2843947878562286439389203705888768,2601443830803884296519727269806080,2365393228213154038056392136327168,2150183433845640768499189878358016,1955864818284777560751427408625664,1781841795654271521796997039259648⟩ ⟨3620262664,4050656661,33109434922648718326680131459742,34705606148655150092435038395038,37202392111219278942158048713374,42239526203741825724676112636574,33666226216351165701876144134814,47063898328963282321382713318046⟩ (by decide +kernel)
theorem pr17_0_10 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true false).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨71926684947,75072120076,2903615047952583211838565239809573,2859225318762251710958945162290725,2815073281838769150085428998891045,2771099225260062950491370686834213,2727440012234933183926926319085093,2684160950033021317252223295874597⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr17_0_11 : Plan (.leaf .profile) ((((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true false).child false false).child true false).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3895148753,3997113581,41552942455873882010771611409032,41684819873541718063332860844680,41384000128239434935095640414856,37855493062155142731021871176328,41757311787308371497445888842376,43456435432092378193090527845000⟩ (by decide +kernel)
theorem pr17_0_12 : Plan (.leaf .profile) ((((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true false).child false false).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3858402067,3959045833,40852214826211311629143738173377,41439680773954043561977860081601,41811335066780263934131814549441,41809094257844590894407478691777,41162121479402661612205005883329,39628498892181518908667188496321⟩ (by decide +kernel)
theorem pr17_0_13 : Plan (.leaf .profile) (((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true false).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0)))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr17_0_14 : Plan (.leaf .profile) ((((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true false).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr17_0_15 : Plan (.leaf .profile) (((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0)))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr17_0_16 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3376828505,3939633256,31577962204215542727552381485056,28160627203452830502035975569408,37287904403709833064432701276160,26922971134482199774341745344512,45866400437516588361436452880384,40810202689765389762335789285376⟩ (by decide +kernel)
theorem pr17_0_17 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨69262733652,72184730842,3091611935845773552923324392250856,3050475973332574669751674021715432,3009191422105815628243868722503144,2967867232161178349330437062630888,2926591668354776446313557347376616,2885431877779345497838377473514984⟩ ⟨3352095059,3739067687,32018395836565365726901571799817,28459353096875866048829800434441,32475089224340401764763645889289,31808642828342419221843419450121,33486217539509365077998442760969,36283839469742338117730928020233⟩ (by decide +kernel)
theorem pr17_0_18 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true false).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3232377378,3600583699,28200144180711012809303816307438,31029108871049581414963835470574,28651007997463343587950070235886,30778671248813540233303927718638,31519957502880448370081983267566,32761808331566513191069157851886⟩ (by decide +kernel)
theorem pr17_0_19 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false false).child true false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3352267581,3711605468,32017903764616628010400976054899,28759317090517737022035210381939,31946110259420398337662141704819,31885515085885122662325113694835,33072392832089141769640346495603,35350935471606897047494636448371⟩ (by decide +kernel)
theorem pr17_0_20 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false false).child true false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3240525328,3583619073,28529751662251581743087747444887,31427424886822968069920727085207,28949276320601169722776201048215,30655262718458075855093993156759,31403872970896032325054776062103,32485478729681541069589130358935⟩ (by decide +kernel)
theorem pr17_0_21 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false false).child true true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3142823639,3464165104,26986989549157502837155684599509,27661111004481657205588425623253,23201933228367255664992761333461,42488065780252905530340518840021,25833104442438151303839818893013,30968050685587500520877339363029⟩ (by decide +kernel)
theorem pr17_0_22 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false false).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3037992495,3352345216,25576320072367854048801494698789,26542184364153599451275243326245,27414406736177623049100906498853,23649067468144726867986124409637,32206971349803882061352024181541,32017672931598173101233347005221⟩ (by decide +kernel)
theorem pr17_0_23 : Plan (.leaf .profile) ((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3128705440,3471991424,26831292918731462663229947259241,27623788334655390851805695977833,21886624026579508064743857334633,44101939080142300594881170516329,24830292862418167608192709699945,31031739594845322726473164925289⟩ (by decide +kernel)
theorem pr17_0_24 : Plan (.leaf .profile) ((((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false true).child true false).child false true).child true false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3178753962,3352184401,27306269752326385068638551573256,26384687180813711568292892279560,28882158223113267268542726308616,30761170166915347339436669698824,32117180145362584525443723592456,32018144607810791430973430596360⟩ (by decide +kernel)
theorem pr17_0_25 : Plan (.leaf .profile) ((((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false true).child true false).child false true).child true false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3120916089,3292280890,26739327263445179293770629543391,27152775846232992127258865202655,27472011866649712933706196612575,26065587079594049831408438113759,29473869529657254370690185065951,30791740729857273101124131648991⟩ (by decide +kernel)
theorem pr17_0_26 : Plan (.leaf .profile) (((((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false true).child true false).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true false (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0)))))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨3016885553,3236591836,25248474816514052307869932773936,25937179459340741504793643901488,26600115101160133684537043771952,27173018043205169114060441313840,27540125711603550518967318929968,27461256368626148606972056101424⟩ (by decide +kernel)
theorem pr17_0_27 : Plan (.leaf .profile) (((((((boxAt 17 0).child true true).child true true).child false false).child true true).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0)))))) :=
  .profile ⟨56093543248,72039008123,3846214209641033809953304048828416,3749886084934466958198888885911552,3568042981289041645505022407999488,3348309902049744921672956088680448,3120428151838895039845516261195776,2895698304396339222301165572063232⟩ ⟨2828330206,3240525329,22383824746474502347408943681717,23522967838942171478782888972469,24819706836756555784232090538165,26288128334775576056698303221941,27621844910745881604478721134773,27470751776331337938153493565621⟩ (by decide +kernel)
theorem pr17_0_28 : Plan (.leaf .profile) ((((boxAt 17 0).child true true).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true (Core.Bisect.divide true true base17_0))) :=
  .profile ⟨58650093808,78759224516,3748913566107160683943661241786102,3567160317325847490981885126008566,3282360676334919706255796372397814,2984258318767825329863880667717366,2699025351442399925128200927207158,2436652225129773315382927057641206⟩ ⟨2409005628,3771106942,17112440468303315179469860407403,21049469516504485920709336533099,13879931586609303913287085361259,42658928539228302497699858647147,18517704345700065236442511738987,37509764018202605302319528708203⟩ (by decide +kernel)
theorem plan17_0 : Plan (treeAt 17 0) (boxAt 17 0) base17_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.fork (.fork pr17_0_0 (.fork pr17_0_1 (.fork pr17_0_2 (.fork pr17_0_3 pr17_0_4)))) (.fork (.fork (.fork (.fork (.fork pr17_0_5 (.fork (.fork pr17_0_6 pr17_0_7) pr17_0_8)) (.fork pr17_0_9 pr17_0_10)) (.fork (.fork (.fork (.fork (.fork (.fork pr17_0_11 pr17_0_12) pr17_0_13) pr17_0_14) pr17_0_15) pr17_0_16) (.fork pr17_0_17 pr17_0_18))) (.fork (.fork (.fork pr17_0_19 pr17_0_20) (.fork pr17_0_21 pr17_0_22)) (.fork (.fork pr17_0_23 (.fork (.fork pr17_0_24 pr17_0_25) pr17_0_26)) pr17_0_27))) pr17_0_28)))

theorem pr17_1_0 : Plan (.leaf .profile) ((boxAt 17 1).child true false) (Core.Bisect.divide true false base17_1) :=
  .profile ⟨38796250000,59069418387,3024507737740213810567425573043923,3500425921332942756549427464027859,3933914924053514037682863408463571,4012357849263672615924443438169811,3921398917114862172359708093759187,3729477722353103376544310870458067⟩ ⟨1605000000,3247654785,9712826168894725673414269197858,-615053365733638651603282174430,29633565589723571194630895427106,6200519079532330139894141541922,28329061243704423445380941602338,27466017941399491391571127819810⟩ (by decide +kernel)
theorem pr17_1_1 : Plan (.leaf .profile) ((boxAt 17 1).child true true) (Core.Bisect.divide true true base17_1) :=
  .profile ⟨29088097469,39355000000,1887241491845521048357830486064662,2115389798065856895202764515114518,2347994144865078554352484999953942,2587100658673711979914229983411734,2854041224909746550850272224017942,3088718531783155029829073332272662⟩ ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ (by decide +kernel)
theorem plan17_1 : Plan (treeAt 17 1) (boxAt 17 1) base17_1 :=
  (.fork pr17_1_0 pr17_1_1)

theorem pr17_2_0 : Plan (.leaf .profile) ((boxAt 17 2).child true false) (Core.Bisect.divide true false base17_2) :=
  .profile ⟨23248689138,29507029054,1311397191778455675560924361235224,1412026069635879607756317799455512,1521403793276004477558808459844376,1656880981260608145671192310422296,1794106631289974648315671072185112,1933900169025505483042509829151512⟩ ⟨961797752,1622305530,8674684157618165195086703419766,9781275666688044276001628283254,451437724758734005603798147446,7720352110588918412807944331638,9067804517820823436522718028150,9814901874766757392376295121270⟩ (by decide +kernel)
theorem pr17_2_1 : Plan (.leaf .profile) ((((boxAt 17 2).child true true).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false (Core.Bisect.divide true true base17_2))) :=
  .profile ⟨21127978216,23416104869,1134866937050433194343589918630604,1175952164093268888227903925215948,1214318266174797167138080703734476,1252052052654399410180130833523404,1287562497530394931898313613337292,1324971793411298275520027633214156⟩ ⟨1026208304,1296629214,9830227977448389728650924974539,10983927141870928016489541591499,3069207986139099868798340882891,6058997054866306506334357217739,6325404262450323014501148713419,6793355816480507471742802649547⟩ (by decide +kernel)
theorem pr17_2_2 : Plan (.leaf .profile) ((((boxAt 17 2).child true true).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false (Core.Bisect.divide true true base17_2))) :=
  .profile ⟨19361821584,21280122533,962975094917753589252801188331520,1001980973938482112367287276142592,1041105519195675548702800657514496,1078980172940835433348584135720960,1114502395615350972998068094369792,1148420880006119325179038811553792⟩ ⟨940424204,1178352621,8541975765845019821298572270365,8605959933106960544077744380701,10102007931774749664658211674909,11370681134761493118730768947997,4115740054339729695469024516893,6393764795195782176332536290077⟩ (by decide +kernel)
theorem pr17_2_3 : Plan (.leaf .profile) (((boxAt 17 2).child true true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide true true base17_2)) :=
  .profile ⟨19501247660,23583520600,977161542099473328856643495315308,1059625691929248897790837649622892,1144592279486560753783358780393324,1204826850686038926247410745526124,1274382380942741461842987266131820,1337143820957904645207229317039980⟩ ⟨800998128,1129213484,13166466084280260311140302191391,6172042350287033823882860165919,7512769082903659566085006031647,8412481173630800802154082335519,12539985702028199222927788997407,6571251422327272909770882415391⟩ (by decide +kernel)
theorem plan17_2 : Plan (treeAt 17 2) (boxAt 17 2) base17_2 :=
  (.fork pr17_2_0 (.fork (.fork pr17_2_1 pr17_2_2) pr17_2_3))

theorem pr17_3_0 : Plan (.leaf .profile) (boxAt 17 3) base17_3 :=
  .profile ⟨14482967802,19640673737,559847495817543268893752089467539,668254542915736384260590215453331,726034942984187320105092970535571,767280221616494448606346370177683,891470966544397208032670993963667,989089648939789291193957881567891⟩ ⟨599160055,1079850281,13784795234644657791672724663018,5880415798663470648136865065706,8293904540931816208525945121514,4837566866547970047228596628202,9439530529212564267077290339050,10791311151588088657845116381930⟩ (by decide +kernel)
theorem plan17_3 : Plan (treeAt 17 3) (boxAt 17 3) base17_3 :=
  pr17_3_0

theorem pr17_4_0 : Plan (.leaf .profile) (boxAt 17 4) base17_4 :=
  .profile ⟨11546502976,14691553897,351901135446073403922620391066836,397514395591577657210375521406164,405531122133176069395468190977236,479783710947841570747136489524436,528396860430234553123702968126676,583978816600480952707135524539604⟩ ⟨477678571,807746151,10191450950016381537520773310006,11910597582854457807261341132342,12876989026529736936022197741110,2451177662936736657614339647030,12280736999735351481349224343094,13304952117155534095526405154358⟩ (by decide +kernel)
theorem plan17_4 : Plan (treeAt 17 4) (boxAt 17 4) base17_4 :=
  pr17_4_0

theorem pr17_5_0 : Plan (.leaf .profile) (boxAt 17 5) base17_5 :=
  .profile ⟨9585237801,11712797620,235233671762943854805481698896453,257938094313685679220989365594693,283289312303378748553370772187717,293191814947140373249860687899205,337209573061635727671494303820357,363115375136393797540206471293509⟩ ⟨396541074,643973215,2307965355802261525413957504034,30094307529867091769318517804066,-33111791064455596380137712219102,36096226649731048947640735927330,8474551295669065006160236809250,11199768482123453157826916289570⟩ (by decide +kernel)
theorem plan17_5 : Plan (treeAt 17 5) (boxAt 17 5) base17_5 :=
  pr17_5_0

theorem pr17_8_0 : Plan (.leaf .profile) (boxAt 17 8) base17_8 :=
  .profile ⟨6285338193,7217790005,103668871156032676112969582707396,104792071187598643847811393848004,125177252293940904953405157606084,113126617500560213145070365508292,126175351501102394834965525365444,134046044791633437372375669867204⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan17_8 : Plan (treeAt 17 8) (boxAt 17 8) base17_8 :=
  pr17_8_0

theorem pr17_9_0 : Plan (.leaf .profile) (boxAt 17 9) base17_9 :=
  .profile ⟨5617556561,6375860673,84112863777430023152252147398279,83060165690568730581988158142087,93901701549646305385967649224327,97436394976235721249113366787719,101499635442457432975412001437319,106563387306353513014914956326535⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan17_9 : Plan (treeAt 17 9) (boxAt 17 9) base17_9 :=
  pr17_9_0

theorem pr17_10_0 : Plan (.leaf .profile) ((boxAt 17 10).child false false) (Core.Bisect.divide false false base17_10) :=
  .profile ⟨5067265306,5658009050,67644970735887205326443827043090,70577580562402026177829492366098,74496592231036880775617396218642,79615208406318995642030211341074,69564323121404013256394005945106,84241172280281853061954047449874⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr17_10_1 : Plan (.leaf .profile) (((boxAt 17 10).child false true).child false false) (Core.Bisect.divide false false (Core.Bisect.divide false true base17_10)) :=
  .profile ⟨5103755102,5678235295,68588572398389211825654517334271,69991861764142965528110710522111,79169470443525296468344793596159,74736101487493485331066825081087,72711378526532110782587730264319,84445865412234661997998047101183⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr17_10_2 : Plan (.leaf .profile) (((boxAt 17 10).child false true).child false true) (Core.Bisect.divide false true (Core.Bisect.divide false true base17_10)) :=
  .profile ⟨5122000000,5698461539,69088258123442620362984901713415,67813003544504671532199568612871,86977726374761953403574780567047,61615194500346667167350541131271,82667661630983540431500062629383,84762915503451364822231485390343⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan17_10 : Plan (treeAt 17 10) (boxAt 17 10) base17_10 :=
  (.fork pr17_10_0 (.fork pr17_10_1 pr17_10_2))

theorem pr17_11_0 : Plan (.leaf .profile) (((boxAt 17 11).child false false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide false false base17_11)) :=
  .profile ⟨4502438007,5386277031,51832254388393720759473441603584,58277423149778253705969408147456,68676998285581875435062092103680,59678007962088320916543089147904,75217145067085034447383868473344,75490918212792242305981464182784⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr17_11_1 : Plan (.leaf .profile) (((boxAt 17 11).child false false).child false true) (Core.Bisect.divide false true (Core.Bisect.divide false false base17_11)) :=
  .profile ⟨4502438007,5386277031,51832254388393720759473441603584,58277423149778253705969408147456,68676998285581875435062092103680,59678007962088320916543089147904,75217145067085034447383868473344,75490918212792242305981464182784⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem pr17_11_2 : Plan (.leaf .profile) ((boxAt 17 11).child false true) (Core.Bisect.divide false true base17_11) :=
  .profile ⟨4502438007,5386277031,51832254388393720759473441603584,58277423149778253705969408147456,68676998285581875435062092103680,59678007962088320916543089147904,75217145067085034447383868473344,75490918212792242305981464182784⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan17_11 : Plan (treeAt 17 11) (boxAt 17 11) base17_11 :=
  (.fork (.fork pr17_11_0 pr17_11_1) pr17_11_2)

theorem pr17_12_0 : Plan (.leaf .profile) (((boxAt 17 12).child false false).child false false) (Core.Bisect.divide false false (Core.Bisect.divide false false base17_12)) :=
  .profile ⟨4210119370,4621476262,46677039362606042977231148417024,47968184383603339683886488616960,53825675731924036168669963747328,45398734972315115584468499300352,53332118451266344243589564858368,56423323659775740862001573789696⟩ ⟨0,422103562,4865830795891653030025441050624,4865730603937783507909729058816,4865730603937783507909729058816,33737019597198194607438904164352,4865730603937783507909729058816,9278428805522828039794263588864⟩ (by decide +kernel)
theorem plan17_12 : Plan (treeAt 17 12) (boxAt 17 12) base17_12 :=
  (.fork (.fork pr17_12_0 (.simple _ _)) (.simple _ _))

end Stage8Universal.D128.Candidate
