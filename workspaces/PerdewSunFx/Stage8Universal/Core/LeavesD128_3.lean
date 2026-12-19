import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_0 : Nat := baseWord 3 0
theorem init3_0 : initialOK (boxAt 3 0) (cachedGrid 3 0) base3_0 = true ∧
    basicTree 3 0 base3_0 = true := by constructor <;> decide +kernel
theorem prep3_0 : Prepared 3 0 := Or.inr ⟨base3_0,init3_0⟩
def base3_1 : Nat := baseWord 3 1
theorem init3_1 : initialOK (boxAt 3 1) (cachedGrid 3 1) base3_1 = true ∧
    basicTree 3 1 base3_1 = true := by constructor <;> decide +kernel
theorem prep3_1 : Prepared 3 1 := Or.inr ⟨base3_1,init3_1⟩
def base3_2 : Nat := baseWord 3 2
theorem init3_2 : initialOK (boxAt 3 2) (cachedGrid 3 2) base3_2 = true ∧
    basicTree 3 2 base3_2 = true := by constructor <;> decide +kernel
theorem prep3_2 : Prepared 3 2 := Or.inr ⟨base3_2,init3_2⟩
def base3_3 : Nat := baseWord 3 3
theorem init3_3 : initialOK (boxAt 3 3) (cachedGrid 3 3) base3_3 = true ∧
    basicTree 3 3 base3_3 = true := by constructor <;> decide +kernel
theorem prep3_3 : Prepared 3 3 := Or.inr ⟨base3_3,init3_3⟩
def base3_4 : Nat := baseWord 3 4
theorem init3_4 : initialOK (boxAt 3 4) (cachedGrid 3 4) base3_4 = true ∧
    basicTree 3 4 base3_4 = true := by constructor <;> decide +kernel
theorem prep3_4 : Prepared 3 4 := Or.inr ⟨base3_4,init3_4⟩
def base3_5 : Nat := baseWord 3 5
theorem init3_5 : initialOK (boxAt 3 5) (cachedGrid 3 5) base3_5 = true ∧
    basicTree 3 5 base3_5 = true := by constructor <;> decide +kernel
theorem prep3_5 : Prepared 3 5 := Or.inr ⟨base3_5,init3_5⟩
def base3_6 : Nat := baseWord 3 6
theorem init3_6 : initialOK (boxAt 3 6) (cachedGrid 3 6) base3_6 = true ∧
    basicTree 3 6 base3_6 = true := by constructor <;> decide +kernel
theorem prep3_6 : Prepared 3 6 := Or.inr ⟨base3_6,init3_6⟩
def base3_7 : Nat := baseWord 3 7
theorem init3_7 : initialOK (boxAt 3 7) (cachedGrid 3 7) base3_7 = true ∧
    basicTree 3 7 base3_7 = true := by constructor <;> decide +kernel
theorem prep3_7 : Prepared 3 7 := Or.inr ⟨base3_7,init3_7⟩
def base3_8 : Nat := baseWord 3 8
theorem init3_8 : initialOK (boxAt 3 8) (cachedGrid 3 8) base3_8 = true ∧
    basicTree 3 8 base3_8 = true := by constructor <;> decide +kernel
theorem prep3_8 : Prepared 3 8 := Or.inr ⟨base3_8,init3_8⟩
def base3_9 : Nat := baseWord 3 9
theorem init3_9 : initialOK (boxAt 3 9) (cachedGrid 3 9) base3_9 = true ∧
    basicTree 3 9 base3_9 = true := by constructor <;> decide +kernel
theorem prep3_9 : Prepared 3 9 := Or.inr ⟨base3_9,init3_9⟩
def base3_10 : Nat := baseWord 3 10
theorem init3_10 : initialOK (boxAt 3 10) (cachedGrid 3 10) base3_10 = true ∧
    basicTree 3 10 base3_10 = true := by constructor <;> decide +kernel
theorem prep3_10 : Prepared 3 10 := Or.inr ⟨base3_10,init3_10⟩
def base3_11 : Nat := baseWord 3 11
theorem init3_11 : initialOK (boxAt 3 11) (cachedGrid 3 11) base3_11 = true ∧
    basicTree 3 11 base3_11 = true := by constructor <;> decide +kernel
theorem prep3_11 : Prepared 3 11 := Or.inr ⟨base3_11,init3_11⟩
def base3_12 : Nat := baseWord 3 12
theorem init3_12 : initialOK (boxAt 3 12) (cachedGrid 3 12) base3_12 = true ∧
    basicTree 3 12 base3_12 = true := by constructor <;> decide +kernel
theorem prep3_12 : Prepared 3 12 := Or.inr ⟨base3_12,init3_12⟩
def base3_13 : Nat := baseWord 3 13
theorem init3_13 : initialOK (boxAt 3 13) (cachedGrid 3 13) base3_13 = true ∧
    basicTree 3 13 base3_13 = true := by constructor <;> decide +kernel
theorem prep3_13 : Prepared 3 13 := Or.inr ⟨base3_13,init3_13⟩
def base3_14 : Nat := baseWord 3 14
theorem init3_14 : initialOK (boxAt 3 14) (cachedGrid 3 14) base3_14 = true ∧
    basicTree 3 14 base3_14 = true := by constructor <;> decide +kernel
theorem prep3_14 : Prepared 3 14 := Or.inr ⟨base3_14,init3_14⟩
def base3_15 : Nat := baseWord 3 15
theorem init3_15 : initialOK (boxAt 3 15) (cachedGrid 3 15) base3_15 = true ∧
    basicTree 3 15 base3_15 = true := by constructor <;> decide +kernel
theorem prep3_15 : Prepared 3 15 := Or.inr ⟨base3_15,init3_15⟩
def base3_16 : Nat := baseWord 3 16
theorem init3_16 : initialOK (boxAt 3 16) (cachedGrid 3 16) base3_16 = true ∧
    basicTree 3 16 base3_16 = true := by constructor <;> decide +kernel
theorem prep3_16 : Prepared 3 16 := Or.inr ⟨base3_16,init3_16⟩
def base3_17 : Nat := baseWord 3 17
theorem init3_17 : initialOK (boxAt 3 17) (cachedGrid 3 17) base3_17 = true ∧
    basicTree 3 17 base3_17 = true := by constructor <;> decide +kernel
theorem prep3_17 : Prepared 3 17 := Or.inr ⟨base3_17,init3_17⟩
def base3_18 : Nat := baseWord 3 18
theorem init3_18 : initialOK (boxAt 3 18) (cachedGrid 3 18) base3_18 = true ∧
    basicTree 3 18 base3_18 = true := by constructor <;> decide +kernel
theorem prep3_18 : Prepared 3 18 := Or.inr ⟨base3_18,init3_18⟩
def base3_19 : Nat := baseWord 3 19
theorem init3_19 : initialOK (boxAt 3 19) (cachedGrid 3 19) base3_19 = true ∧
    basicTree 3 19 base3_19 = true := by constructor <;> decide +kernel
theorem prep3_19 : Prepared 3 19 := Or.inr ⟨base3_19,init3_19⟩
def base3_20 : Nat := baseWord 3 20
theorem init3_20 : initialOK (boxAt 3 20) (cachedGrid 3 20) base3_20 = true ∧
    basicTree 3 20 base3_20 = true := by constructor <;> decide +kernel
theorem prep3_20 : Prepared 3 20 := Or.inr ⟨base3_20,init3_20⟩
def base3_21 : Nat := baseWord 3 21
theorem init3_21 : initialOK (boxAt 3 21) (cachedGrid 3 21) base3_21 = true ∧
    basicTree 3 21 base3_21 = true := by constructor <;> decide +kernel
theorem prep3_21 : Prepared 3 21 := Or.inr ⟨base3_21,init3_21⟩
def base3_22 : Nat := baseWord 3 22
theorem init3_22 : initialOK (boxAt 3 22) (cachedGrid 3 22) base3_22 = true ∧
    basicTree 3 22 base3_22 = true := by constructor <;> decide +kernel
theorem prep3_22 : Prepared 3 22 := Or.inr ⟨base3_22,init3_22⟩
def base3_23 : Nat := baseWord 3 23
theorem init3_23 : initialOK (boxAt 3 23) (cachedGrid 3 23) base3_23 = true ∧
    basicTree 3 23 base3_23 = true := by constructor <;> decide +kernel
theorem prep3_23 : Prepared 3 23 := Or.inr ⟨base3_23,init3_23⟩
def base3_24 : Nat := baseWord 3 24
theorem init3_24 : initialOK (boxAt 3 24) (cachedGrid 3 24) base3_24 = true ∧
    basicTree 3 24 base3_24 = true := by constructor <;> decide +kernel
theorem prep3_24 : Prepared 3 24 := Or.inr ⟨base3_24,init3_24⟩
theorem prep3_25 : Prepared 3 25 := Or.inl (by decide +kernel)
theorem prep3_26 : Prepared 3 26 := Or.inl (by decide +kernel)
theorem prep3_27 : Prepared 3 27 := Or.inl (by decide +kernel)
theorem prep3_28 : Prepared 3 28 := Or.inl (by decide +kernel)
theorem prep3_29 : Prepared 3 29 := Or.inl (by decide +kernel)
theorem prep3_30 : Prepared 3 30 := Or.inl (by decide +kernel)
theorem prep3_31 : Prepared 3 31 := Or.inl (by decide +kernel)
theorem prep3_32 : Prepared 3 32 := Or.inl (by decide +kernel)
theorem prep3_33 : Prepared 3 33 := Or.inl (by decide +kernel)
theorem prep3_34 : Prepared 3 34 := Or.inl (by decide +kernel)
theorem prep3_35 : Prepared 3 35 := Or.inl (by decide +kernel)
theorem prep3_36 : Prepared 3 36 := Or.inl (by decide +kernel)
theorem prep3_37 : Prepared 3 37 := Or.inl (by decide +kernel)
theorem prep3_38 : Prepared 3 38 := Or.inl (by decide +kernel)
theorem prep3_39 : Prepared 3 39 := Or.inl (by decide +kernel)
def base3_40 : Nat := baseWord 3 40
theorem init3_40 : initialOK (boxAt 3 40) (cachedGrid 3 40) base3_40 = true ∧
    basicTree 3 40 base3_40 = true := by constructor <;> decide +kernel
theorem prep3_40 : Prepared 3 40 := Or.inr ⟨base3_40,init3_40⟩
def base3_41 : Nat := baseWord 3 41
theorem init3_41 : initialOK (boxAt 3 41) (cachedGrid 3 41) base3_41 = true ∧
    basicTree 3 41 base3_41 = true := by constructor <;> decide +kernel
theorem prep3_41 : Prepared 3 41 := Or.inr ⟨base3_41,init3_41⟩
def base3_42 : Nat := baseWord 3 42
theorem init3_42 : initialOK (boxAt 3 42) (cachedGrid 3 42) base3_42 = true ∧
    basicTree 3 42 base3_42 = true := by constructor <;> decide +kernel
theorem prep3_42 : Prepared 3 42 := Or.inr ⟨base3_42,init3_42⟩
def base3_43 : Nat := baseWord 3 43
theorem init3_43 : initialOK (boxAt 3 43) (cachedGrid 3 43) base3_43 = true ∧
    basicTree 3 43 base3_43 = true := by constructor <;> decide +kernel
theorem prep3_43 : Prepared 3 43 := Or.inr ⟨base3_43,init3_43⟩
def base3_44 : Nat := baseWord 3 44
theorem init3_44 : initialOK (boxAt 3 44) (cachedGrid 3 44) base3_44 = true ∧
    basicTree 3 44 base3_44 = true := by constructor <;> decide +kernel
theorem prep3_44 : Prepared 3 44 := Or.inr ⟨base3_44,init3_44⟩
def base3_45 : Nat := baseWord 3 45
theorem init3_45 : initialOK (boxAt 3 45) (cachedGrid 3 45) base3_45 = true ∧
    basicTree 3 45 base3_45 = true := by constructor <;> decide +kernel
theorem prep3_45 : Prepared 3 45 := Or.inr ⟨base3_45,init3_45⟩
def base3_46 : Nat := baseWord 3 46
theorem init3_46 : initialOK (boxAt 3 46) (cachedGrid 3 46) base3_46 = true ∧
    basicTree 3 46 base3_46 = true := by constructor <;> decide +kernel
theorem prep3_46 : Prepared 3 46 := Or.inr ⟨base3_46,init3_46⟩
def base3_47 : Nat := baseWord 3 47
theorem init3_47 : initialOK (boxAt 3 47) (cachedGrid 3 47) base3_47 = true ∧
    basicTree 3 47 base3_47 = true := by constructor <;> decide +kernel
theorem prep3_47 : Prepared 3 47 := Or.inr ⟨base3_47,init3_47⟩
def base3_48 : Nat := baseWord 3 48
theorem init3_48 : initialOK (boxAt 3 48) (cachedGrid 3 48) base3_48 = true ∧
    basicTree 3 48 base3_48 = true := by constructor <;> decide +kernel
theorem prep3_48 : Prepared 3 48 := Or.inr ⟨base3_48,init3_48⟩
def base3_49 : Nat := baseWord 3 49
theorem init3_49 : initialOK (boxAt 3 49) (cachedGrid 3 49) base3_49 = true ∧
    basicTree 3 49 base3_49 = true := by constructor <;> decide +kernel
theorem prep3_49 : Prepared 3 49 := Or.inr ⟨base3_49,init3_49⟩

theorem prep3 : ∀ j < 50, Prepared 3 j := by
  have h : Segment (Prepared 3) 0 50 :=
    ⟨prep3_0, prep3_1, prep3_2, prep3_3, prep3_4,
     prep3_5, prep3_6, prep3_7, prep3_8, prep3_9,
     prep3_10, prep3_11, prep3_12, prep3_13, prep3_14,
     prep3_15, prep3_16, prep3_17, prep3_18, prep3_19,
     prep3_20, prep3_21, prep3_22, prep3_23, prep3_24,
     prep3_25, prep3_26, prep3_27, prep3_28, prep3_29,
     prep3_30, prep3_31, prep3_32, prep3_33, prep3_34,
     prep3_35, prep3_36, prep3_37, prep3_38, prep3_39,
     prep3_40, prep3_41, prep3_42, prep3_43, prep3_44,
     prep3_45, prep3_46, prep3_47, prep3_48, prep3_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr3_42_0 : Plan (.leaf .profile) (((boxAt 3 42).child false false).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false false base3_42)) :=
  .profile ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr3_42_1 : Plan (.leaf .profile) (((boxAt 3 42).child false false).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false false base3_42)) :=
  .profile ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr3_42_2 : Plan (.leaf .profile) (((boxAt 3 42).child false true).child true false) (Core.Bisect.divide true false (Core.Bisect.divide false true base3_42)) :=
  .profile ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem pr3_42_3 : Plan (.leaf .profile) (((boxAt 3 42).child false true).child true true) (Core.Bisect.divide true true (Core.Bisect.divide false true base3_42)) :=
  .profile ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ ⟨422103562,562804750,9164473559595155869042441453568,10635372967184823064631130980352,10782580555714906740170566926336,4751775358010109085358093238272,22578105119591228108160060358656,18149455804199198897964150947840⟩ (by decide +kernel)
theorem plan3_42 : Plan (treeAt 3 42) (boxAt 3 42) base3_42 :=
  (.fork (.fork pr3_42_0 pr3_42_1) (.fork pr3_42_2 pr3_42_3))

theorem pr3_43_0 : Plan (.leaf .profile) (boxAt 3 43) base3_43 :=
  .profile ⟨791745007,894042470,12888416814578077958298366733388,13590068785262314715241734827084,13888298160687008623775555611724,10442506606339644564008737533004,9795234874639502085702211431500,9158527025816297601366897552460⟩ ⟨492376923,573042948,10892045486597303823896543576067,12060971735947097176719419064323,14439005318661208006057824436227,18459295969388314981722536361987,22332898999974745812600433754115,14824835197147285887985783226371⟩ (by decide +kernel)
theorem plan3_43 : Plan (treeAt 3 43) (boxAt 3 43) base3_43 :=
  pr3_43_0

theorem pr3_44_0 : Plan (.leaf .profile) (boxAt 3 44) base3_44 :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨527954600,613479149,15658245315291553254623257152264,18610730400546508873747258264328,21445658275572521482632065829640,12129150976119822033081973459720,13844603966401624947066627279624,12738881830157677285397609171720⟩ (by decide +kernel)
theorem plan3_44 : Plan (treeAt 3 44) (boxAt 3 44) base3_44 :=
  pr3_44_0

theorem pr3_45_0 : Plan (.leaf .profile) (boxAt 3 45) base3_45 :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan3_45 : Plan (treeAt 3 45) (boxAt 3 45) base3_45 :=
  pr3_45_0

theorem pr3_46_0 : Plan (.leaf .profile) (boxAt 3 46) base3_46 :=
  .profile ⟨844207125,1125609501,12099190477454995960512242515968,6898056518451095778462644830208,7977231108250406855376476569600,9274322750446494050152836235264,11632360901134830006990947745792,10780130496978142216220026339328⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan3_46 : Plan (treeAt 3 46) (boxAt 3 46) base3_46 :=
  pr3_46_0

theorem pr3_47_0 : Plan (.leaf .profile) (boxAt 3 47) base3_47 :=
  .profile ⟨1038217909,1167343632,10083467274134044816712626464755,10618015568967380832371260647411,11078736831623628077824002353139,11247862416188353817700562233331,552990674540217057417710659571,6450710861728996757630853703667⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan3_47 : Plan (treeAt 3 47) (boxAt 3 47) base3_47 :=
  pr3_47_0

theorem pr3_48_0 : Plan (.leaf .profile) (boxAt 3 48) base3_48 :=
  .profile ⟨1108472160,1245934025,7183729696530556333087108631146,6645737367106460074601677326954,6364497703056123567986059512426,6270624063829470959434059483754,6310429553990806631284504267370,6442810898108036843666626579050⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan3_48 : Plan (treeAt 3 48) (boxAt 3 48) base3_48 :=
  pr3_48_0

theorem pr3_49_0 : Plan (.leaf .profile) (boxAt 3 49) base3_49 :=
  .profile ⟨1125609501,2251219003,6886953056894279696447745032192,3478031446324584616550991921152,15593461240049835444540782149632,7258822894440129303032681725952,11338444842969296093597449322496,14814520842393325651419388182528⟩ ⟨562804750,844207125,17973709643836172019866626162688,9116411044527763513867855986688,11813508517271299072858687275008,4576029197647082207260568453120,17429537678951912119094269181952,12228403738430924419361635565568⟩ (by decide +kernel)
theorem plan3_49 : Plan (treeAt 3 49) (boxAt 3 49) base3_49 :=
  pr3_49_0

end Stage8Universal.D128.Candidate
