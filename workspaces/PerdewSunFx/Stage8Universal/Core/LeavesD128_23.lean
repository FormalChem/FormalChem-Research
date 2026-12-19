import Stage8Universal.Core.BaseWord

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
