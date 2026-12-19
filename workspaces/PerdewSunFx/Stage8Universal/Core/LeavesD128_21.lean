import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base21_0 : Nat := baseWord 21 0
theorem init21_0 : initialOK (boxAt 21 0) (cachedGrid 21 0) base21_0 = true ∧
    basicTree 21 0 base21_0 = true := by constructor <;> decide +kernel
theorem prep21_0 : Prepared 21 0 := Or.inr ⟨base21_0,init21_0⟩
def base21_1 : Nat := baseWord 21 1
theorem init21_1 : initialOK (boxAt 21 1) (cachedGrid 21 1) base21_1 = true ∧
    basicTree 21 1 base21_1 = true := by constructor <;> decide +kernel
theorem prep21_1 : Prepared 21 1 := Or.inr ⟨base21_1,init21_1⟩
def base21_2 : Nat := baseWord 21 2
theorem init21_2 : initialOK (boxAt 21 2) (cachedGrid 21 2) base21_2 = true ∧
    basicTree 21 2 base21_2 = true := by constructor <;> decide +kernel
theorem prep21_2 : Prepared 21 2 := Or.inr ⟨base21_2,init21_2⟩
theorem prep21_3 : Prepared 21 3 := Or.inl (by decide +kernel)
theorem prep21_4 : Prepared 21 4 := Or.inl (by decide +kernel)
theorem prep21_5 : Prepared 21 5 := Or.inl (by decide +kernel)
theorem prep21_6 : Prepared 21 6 := Or.inl (by decide +kernel)
theorem prep21_7 : Prepared 21 7 := Or.inl (by decide +kernel)
theorem prep21_8 : Prepared 21 8 := Or.inl (by decide +kernel)
theorem prep21_9 : Prepared 21 9 := Or.inl (by decide +kernel)
theorem prep21_10 : Prepared 21 10 := Or.inl (by decide +kernel)
theorem prep21_11 : Prepared 21 11 := Or.inl (by decide +kernel)
theorem prep21_12 : Prepared 21 12 := Or.inl (by decide +kernel)
theorem prep21_13 : Prepared 21 13 := Or.inl (by decide +kernel)
theorem prep21_14 : Prepared 21 14 := Or.inl (by decide +kernel)
theorem prep21_15 : Prepared 21 15 := Or.inl (by decide +kernel)
theorem prep21_16 : Prepared 21 16 := Or.inl (by decide +kernel)
theorem prep21_17 : Prepared 21 17 := Or.inl (by decide +kernel)
theorem prep21_18 : Prepared 21 18 := Or.inl (by decide +kernel)
theorem prep21_19 : Prepared 21 19 := Or.inl (by decide +kernel)
theorem prep21_20 : Prepared 21 20 := Or.inl (by decide +kernel)
theorem prep21_21 : Prepared 21 21 := Or.inl (by decide +kernel)
theorem prep21_22 : Prepared 21 22 := Or.inl (by decide +kernel)
theorem prep21_23 : Prepared 21 23 := Or.inl (by decide +kernel)
theorem prep21_24 : Prepared 21 24 := Or.inl (by decide +kernel)
theorem prep21_25 : Prepared 21 25 := Or.inl (by decide +kernel)
theorem prep21_26 : Prepared 21 26 := Or.inl (by decide +kernel)
theorem prep21_27 : Prepared 21 27 := Or.inl (by decide +kernel)
theorem prep21_28 : Prepared 21 28 := Or.inl (by decide +kernel)
theorem prep21_29 : Prepared 21 29 := Or.inl (by decide +kernel)
theorem prep21_30 : Prepared 21 30 := Or.inl (by decide +kernel)
theorem prep21_31 : Prepared 21 31 := Or.inl (by decide +kernel)
theorem prep21_32 : Prepared 21 32 := Or.inl (by decide +kernel)
theorem prep21_33 : Prepared 21 33 := Or.inl (by decide +kernel)
theorem prep21_34 : Prepared 21 34 := Or.inl (by decide +kernel)
theorem prep21_35 : Prepared 21 35 := Or.inl (by decide +kernel)
theorem prep21_36 : Prepared 21 36 := Or.inl (by decide +kernel)
theorem prep21_37 : Prepared 21 37 := Or.inl (by decide +kernel)
theorem prep21_38 : Prepared 21 38 := Or.inl (by decide +kernel)
theorem prep21_39 : Prepared 21 39 := Or.inl (by decide +kernel)
theorem prep21_40 : Prepared 21 40 := Or.inl (by decide +kernel)
theorem prep21_41 : Prepared 21 41 := Or.inl (by decide +kernel)
theorem prep21_42 : Prepared 21 42 := Or.inl (by decide +kernel)
theorem prep21_43 : Prepared 21 43 := Or.inl (by decide +kernel)
theorem prep21_44 : Prepared 21 44 := Or.inl (by decide +kernel)
theorem prep21_45 : Prepared 21 45 := Or.inl (by decide +kernel)
theorem prep21_46 : Prepared 21 46 := Or.inl (by decide +kernel)
theorem prep21_47 : Prepared 21 47 := Or.inl (by decide +kernel)
theorem prep21_48 : Prepared 21 48 := Or.inl (by decide +kernel)
theorem prep21_49 : Prepared 21 49 := Or.inl (by decide +kernel)

theorem prep21 : ∀ j < 50, Prepared 21 j := by
  have h : Segment (Prepared 21) 0 50 :=
    ⟨prep21_0, prep21_1, prep21_2, prep21_3, prep21_4,
     prep21_5, prep21_6, prep21_7, prep21_8, prep21_9,
     prep21_10, prep21_11, prep21_12, prep21_13, prep21_14,
     prep21_15, prep21_16, prep21_17, prep21_18, prep21_19,
     prep21_20, prep21_21, prep21_22, prep21_23, prep21_24,
     prep21_25, prep21_26, prep21_27, prep21_28, prep21_29,
     prep21_30, prep21_31, prep21_32, prep21_33, prep21_34,
     prep21_35, prep21_36, prep21_37, prep21_38, prep21_39,
     prep21_40, prep21_41, prep21_42, prep21_43, prep21_44,
     prep21_45, prep21_46, prep21_47, prep21_48, prep21_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
