import Stage8Universal.Core.BaseWord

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
