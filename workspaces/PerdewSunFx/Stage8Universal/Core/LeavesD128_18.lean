import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_0 : Nat := baseWord 18 0
theorem init18_0 : initialOK (boxAt 18 0) (cachedGrid 18 0) base18_0 = true ∧
    basicTree 18 0 base18_0 = true := by constructor <;> decide +kernel
theorem prep18_0 : Prepared 18 0 := Or.inr ⟨base18_0,init18_0⟩
def base18_1 : Nat := baseWord 18 1
theorem init18_1 : initialOK (boxAt 18 1) (cachedGrid 18 1) base18_1 = true ∧
    basicTree 18 1 base18_1 = true := by constructor <;> decide +kernel
theorem prep18_1 : Prepared 18 1 := Or.inr ⟨base18_1,init18_1⟩
def base18_2 : Nat := baseWord 18 2
theorem init18_2 : initialOK (boxAt 18 2) (cachedGrid 18 2) base18_2 = true ∧
    basicTree 18 2 base18_2 = true := by constructor <;> decide +kernel
theorem prep18_2 : Prepared 18 2 := Or.inr ⟨base18_2,init18_2⟩
def base18_3 : Nat := baseWord 18 3
theorem init18_3 : initialOK (boxAt 18 3) (cachedGrid 18 3) base18_3 = true ∧
    basicTree 18 3 base18_3 = true := by constructor <;> decide +kernel
theorem prep18_3 : Prepared 18 3 := Or.inr ⟨base18_3,init18_3⟩
def base18_4 : Nat := baseWord 18 4
theorem init18_4 : initialOK (boxAt 18 4) (cachedGrid 18 4) base18_4 = true ∧
    basicTree 18 4 base18_4 = true := by constructor <;> decide +kernel
theorem prep18_4 : Prepared 18 4 := Or.inr ⟨base18_4,init18_4⟩
def base18_5 : Nat := baseWord 18 5
theorem init18_5 : initialOK (boxAt 18 5) (cachedGrid 18 5) base18_5 = true ∧
    basicTree 18 5 base18_5 = true := by constructor <;> decide +kernel
theorem prep18_5 : Prepared 18 5 := Or.inr ⟨base18_5,init18_5⟩
def base18_6 : Nat := baseWord 18 6
theorem init18_6 : initialOK (boxAt 18 6) (cachedGrid 18 6) base18_6 = true ∧
    basicTree 18 6 base18_6 = true := by constructor <;> decide +kernel
theorem prep18_6 : Prepared 18 6 := Or.inr ⟨base18_6,init18_6⟩
def base18_7 : Nat := baseWord 18 7
theorem init18_7 : initialOK (boxAt 18 7) (cachedGrid 18 7) base18_7 = true ∧
    basicTree 18 7 base18_7 = true := by constructor <;> decide +kernel
theorem prep18_7 : Prepared 18 7 := Or.inr ⟨base18_7,init18_7⟩
def base18_8 : Nat := baseWord 18 8
theorem init18_8 : initialOK (boxAt 18 8) (cachedGrid 18 8) base18_8 = true ∧
    basicTree 18 8 base18_8 = true := by constructor <;> decide +kernel
theorem prep18_8 : Prepared 18 8 := Or.inr ⟨base18_8,init18_8⟩
def base18_9 : Nat := baseWord 18 9
theorem init18_9 : initialOK (boxAt 18 9) (cachedGrid 18 9) base18_9 = true ∧
    basicTree 18 9 base18_9 = true := by constructor <;> decide +kernel
theorem prep18_9 : Prepared 18 9 := Or.inr ⟨base18_9,init18_9⟩
def base18_10 : Nat := baseWord 18 10
theorem init18_10 : initialOK (boxAt 18 10) (cachedGrid 18 10) base18_10 = true ∧
    basicTree 18 10 base18_10 = true := by constructor <;> decide +kernel
theorem prep18_10 : Prepared 18 10 := Or.inr ⟨base18_10,init18_10⟩
theorem prep18_11 : Prepared 18 11 := Or.inl (by decide +kernel)
theorem prep18_12 : Prepared 18 12 := Or.inl (by decide +kernel)
theorem prep18_13 : Prepared 18 13 := Or.inl (by decide +kernel)
theorem prep18_14 : Prepared 18 14 := Or.inl (by decide +kernel)
theorem prep18_15 : Prepared 18 15 := Or.inl (by decide +kernel)
theorem prep18_16 : Prepared 18 16 := Or.inl (by decide +kernel)
theorem prep18_17 : Prepared 18 17 := Or.inl (by decide +kernel)
theorem prep18_18 : Prepared 18 18 := Or.inl (by decide +kernel)
theorem prep18_19 : Prepared 18 19 := Or.inl (by decide +kernel)
theorem prep18_20 : Prepared 18 20 := Or.inl (by decide +kernel)
theorem prep18_21 : Prepared 18 21 := Or.inl (by decide +kernel)
theorem prep18_22 : Prepared 18 22 := Or.inl (by decide +kernel)
theorem prep18_23 : Prepared 18 23 := Or.inl (by decide +kernel)
theorem prep18_24 : Prepared 18 24 := Or.inl (by decide +kernel)
theorem prep18_25 : Prepared 18 25 := Or.inl (by decide +kernel)
theorem prep18_26 : Prepared 18 26 := Or.inl (by decide +kernel)
theorem prep18_27 : Prepared 18 27 := Or.inl (by decide +kernel)
theorem prep18_28 : Prepared 18 28 := Or.inl (by decide +kernel)
theorem prep18_29 : Prepared 18 29 := Or.inl (by decide +kernel)
theorem prep18_30 : Prepared 18 30 := Or.inl (by decide +kernel)
theorem prep18_31 : Prepared 18 31 := Or.inl (by decide +kernel)
theorem prep18_32 : Prepared 18 32 := Or.inl (by decide +kernel)
theorem prep18_33 : Prepared 18 33 := Or.inl (by decide +kernel)
theorem prep18_34 : Prepared 18 34 := Or.inl (by decide +kernel)
theorem prep18_35 : Prepared 18 35 := Or.inl (by decide +kernel)
theorem prep18_36 : Prepared 18 36 := Or.inl (by decide +kernel)
theorem prep18_37 : Prepared 18 37 := Or.inl (by decide +kernel)
theorem prep18_38 : Prepared 18 38 := Or.inl (by decide +kernel)
theorem prep18_39 : Prepared 18 39 := Or.inl (by decide +kernel)
theorem prep18_40 : Prepared 18 40 := Or.inl (by decide +kernel)
theorem prep18_41 : Prepared 18 41 := Or.inl (by decide +kernel)
theorem prep18_42 : Prepared 18 42 := Or.inl (by decide +kernel)
theorem prep18_43 : Prepared 18 43 := Or.inl (by decide +kernel)
theorem prep18_44 : Prepared 18 44 := Or.inl (by decide +kernel)
theorem prep18_45 : Prepared 18 45 := Or.inl (by decide +kernel)
theorem prep18_46 : Prepared 18 46 := Or.inl (by decide +kernel)
theorem prep18_47 : Prepared 18 47 := Or.inl (by decide +kernel)
theorem prep18_48 : Prepared 18 48 := Or.inl (by decide +kernel)
theorem prep18_49 : Prepared 18 49 := Or.inl (by decide +kernel)

theorem prep18 : ∀ j < 50, Prepared 18 j := by
  have h : Segment (Prepared 18) 0 50 :=
    ⟨prep18_0, prep18_1, prep18_2, prep18_3, prep18_4,
     prep18_5, prep18_6, prep18_7, prep18_8, prep18_9,
     prep18_10, prep18_11, prep18_12, prep18_13, prep18_14,
     prep18_15, prep18_16, prep18_17, prep18_18, prep18_19,
     prep18_20, prep18_21, prep18_22, prep18_23, prep18_24,
     prep18_25, prep18_26, prep18_27, prep18_28, prep18_29,
     prep18_30, prep18_31, prep18_32, prep18_33, prep18_34,
     prep18_35, prep18_36, prep18_37, prep18_38, prep18_39,
     prep18_40, prep18_41, prep18_42, prep18_43, prep18_44,
     prep18_45, prep18_46, prep18_47, prep18_48, prep18_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
