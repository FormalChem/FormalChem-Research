import Stage8Universal.Core.ProfileCheck

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base22_0 : Nat := baseWord 22 0
theorem init22_0 : initialOK (boxAt 22 0) (cachedGrid 22 0) base22_0 = true ∧
    basicTree 22 0 base22_0 = true := by constructor <;> decide +kernel
theorem prep22_0 : Prepared 22 0 := Or.inr ⟨base22_0,init22_0⟩
theorem prep22_1 : Prepared 22 1 := Or.inl (by decide +kernel)
theorem prep22_2 : Prepared 22 2 := Or.inl (by decide +kernel)
theorem prep22_3 : Prepared 22 3 := Or.inl (by decide +kernel)
theorem prep22_4 : Prepared 22 4 := Or.inl (by decide +kernel)
theorem prep22_5 : Prepared 22 5 := Or.inl (by decide +kernel)
theorem prep22_6 : Prepared 22 6 := Or.inl (by decide +kernel)
theorem prep22_7 : Prepared 22 7 := Or.inl (by decide +kernel)
theorem prep22_8 : Prepared 22 8 := Or.inl (by decide +kernel)
theorem prep22_9 : Prepared 22 9 := Or.inl (by decide +kernel)
theorem prep22_10 : Prepared 22 10 := Or.inl (by decide +kernel)
theorem prep22_11 : Prepared 22 11 := Or.inl (by decide +kernel)
theorem prep22_12 : Prepared 22 12 := Or.inl (by decide +kernel)
theorem prep22_13 : Prepared 22 13 := Or.inl (by decide +kernel)
theorem prep22_14 : Prepared 22 14 := Or.inl (by decide +kernel)
theorem prep22_15 : Prepared 22 15 := Or.inl (by decide +kernel)
theorem prep22_16 : Prepared 22 16 := Or.inl (by decide +kernel)
theorem prep22_17 : Prepared 22 17 := Or.inl (by decide +kernel)
theorem prep22_18 : Prepared 22 18 := Or.inl (by decide +kernel)
theorem prep22_19 : Prepared 22 19 := Or.inl (by decide +kernel)
theorem prep22_20 : Prepared 22 20 := Or.inl (by decide +kernel)
theorem prep22_21 : Prepared 22 21 := Or.inl (by decide +kernel)
theorem prep22_22 : Prepared 22 22 := Or.inl (by decide +kernel)
theorem prep22_23 : Prepared 22 23 := Or.inl (by decide +kernel)
theorem prep22_24 : Prepared 22 24 := Or.inl (by decide +kernel)
theorem prep22_25 : Prepared 22 25 := Or.inl (by decide +kernel)
theorem prep22_26 : Prepared 22 26 := Or.inl (by decide +kernel)
theorem prep22_27 : Prepared 22 27 := Or.inl (by decide +kernel)
theorem prep22_28 : Prepared 22 28 := Or.inl (by decide +kernel)
theorem prep22_29 : Prepared 22 29 := Or.inl (by decide +kernel)
theorem prep22_30 : Prepared 22 30 := Or.inl (by decide +kernel)
theorem prep22_31 : Prepared 22 31 := Or.inl (by decide +kernel)
theorem prep22_32 : Prepared 22 32 := Or.inl (by decide +kernel)
theorem prep22_33 : Prepared 22 33 := Or.inl (by decide +kernel)
theorem prep22_34 : Prepared 22 34 := Or.inl (by decide +kernel)
theorem prep22_35 : Prepared 22 35 := Or.inl (by decide +kernel)
theorem prep22_36 : Prepared 22 36 := Or.inl (by decide +kernel)
theorem prep22_37 : Prepared 22 37 := Or.inl (by decide +kernel)
theorem prep22_38 : Prepared 22 38 := Or.inl (by decide +kernel)
theorem prep22_39 : Prepared 22 39 := Or.inl (by decide +kernel)
theorem prep22_40 : Prepared 22 40 := Or.inl (by decide +kernel)
theorem prep22_41 : Prepared 22 41 := Or.inl (by decide +kernel)
theorem prep22_42 : Prepared 22 42 := Or.inl (by decide +kernel)
theorem prep22_43 : Prepared 22 43 := Or.inl (by decide +kernel)
theorem prep22_44 : Prepared 22 44 := Or.inl (by decide +kernel)
theorem prep22_45 : Prepared 22 45 := Or.inl (by decide +kernel)
theorem prep22_46 : Prepared 22 46 := Or.inl (by decide +kernel)
theorem prep22_47 : Prepared 22 47 := Or.inl (by decide +kernel)
theorem prep22_48 : Prepared 22 48 := Or.inl (by decide +kernel)
theorem prep22_49 : Prepared 22 49 := Or.inl (by decide +kernel)

theorem prep22 : ∀ j < 50, Prepared 22 j := by
  have h : Segment (Prepared 22) 0 50 :=
    ⟨prep22_0, prep22_1, prep22_2, prep22_3, prep22_4,
     prep22_5, prep22_6, prep22_7, prep22_8, prep22_9,
     prep22_10, prep22_11, prep22_12, prep22_13, prep22_14,
     prep22_15, prep22_16, prep22_17, prep22_18, prep22_19,
     prep22_20, prep22_21, prep22_22, prep22_23, prep22_24,
     prep22_25, prep22_26, prep22_27, prep22_28, prep22_29,
     prep22_30, prep22_31, prep22_32, prep22_33, prep22_34,
     prep22_35, prep22_36, prep22_37, prep22_38, prep22_39,
     prep22_40, prep22_41, prep22_42, prep22_43, prep22_44,
     prep22_45, prep22_46, prep22_47, prep22_48, prep22_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128

namespace Stage8Universal.D128.Candidate
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr22_0_0 : Plan (.leaf .profile) ((boxAt 22 0).child true true) (Core.Bisect.divide true true base22_0) :=
  .profile ⟨61193245778,122814258912,3619347773569181040378365264011965,2894702063614114034911845696938685,1676766866386426919641782975210173,1355906967035448070403769512239805,937820430949839322027622527935165,721338732143290404601219698926269⟩ ⟨71294559,570356473,5827284697198822145228527189514,9320490872106323714668469501450,21421954005687432840852753169930,3367158659314152841928324759050,-8664941010948792854382597292534,16864426357347774301687986863626⟩ (by decide +kernel)
theorem plan22_0 : Plan (treeAt 22 0) (boxAt 22 0) base22_0 :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) pr22_0_0)

end Stage8Universal.D128.Candidate
