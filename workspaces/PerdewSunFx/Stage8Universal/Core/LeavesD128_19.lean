import Stage8Universal.Core.BaseWord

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
