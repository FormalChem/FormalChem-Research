import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_0 : Nat := baseWord 15 0
theorem init15_0 : initialOK (boxAt 15 0) (cachedGrid 15 0) base15_0 = true ∧
    basicTree 15 0 base15_0 = true := by constructor <;> decide +kernel
theorem prep15_0 : Prepared 15 0 := Or.inr ⟨base15_0,init15_0⟩
def base15_1 : Nat := baseWord 15 1
theorem init15_1 : initialOK (boxAt 15 1) (cachedGrid 15 1) base15_1 = true ∧
    basicTree 15 1 base15_1 = true := by constructor <;> decide +kernel
theorem prep15_1 : Prepared 15 1 := Or.inr ⟨base15_1,init15_1⟩
def base15_2 : Nat := baseWord 15 2
theorem init15_2 : initialOK (boxAt 15 2) (cachedGrid 15 2) base15_2 = true ∧
    basicTree 15 2 base15_2 = true := by constructor <;> decide +kernel
theorem prep15_2 : Prepared 15 2 := Or.inr ⟨base15_2,init15_2⟩
def base15_3 : Nat := baseWord 15 3
theorem init15_3 : initialOK (boxAt 15 3) (cachedGrid 15 3) base15_3 = true ∧
    basicTree 15 3 base15_3 = true := by constructor <;> decide +kernel
theorem prep15_3 : Prepared 15 3 := Or.inr ⟨base15_3,init15_3⟩
def base15_4 : Nat := baseWord 15 4
theorem init15_4 : initialOK (boxAt 15 4) (cachedGrid 15 4) base15_4 = true ∧
    basicTree 15 4 base15_4 = true := by constructor <;> decide +kernel
theorem prep15_4 : Prepared 15 4 := Or.inr ⟨base15_4,init15_4⟩
def base15_5 : Nat := baseWord 15 5
theorem init15_5 : initialOK (boxAt 15 5) (cachedGrid 15 5) base15_5 = true ∧
    basicTree 15 5 base15_5 = true := by constructor <;> decide +kernel
theorem prep15_5 : Prepared 15 5 := Or.inr ⟨base15_5,init15_5⟩
def base15_6 : Nat := baseWord 15 6
theorem init15_6 : initialOK (boxAt 15 6) (cachedGrid 15 6) base15_6 = true ∧
    basicTree 15 6 base15_6 = true := by constructor <;> decide +kernel
theorem prep15_6 : Prepared 15 6 := Or.inr ⟨base15_6,init15_6⟩
def base15_7 : Nat := baseWord 15 7
theorem init15_7 : initialOK (boxAt 15 7) (cachedGrid 15 7) base15_7 = true ∧
    basicTree 15 7 base15_7 = true := by constructor <;> decide +kernel
theorem prep15_7 : Prepared 15 7 := Or.inr ⟨base15_7,init15_7⟩
def base15_8 : Nat := baseWord 15 8
theorem init15_8 : initialOK (boxAt 15 8) (cachedGrid 15 8) base15_8 = true ∧
    basicTree 15 8 base15_8 = true := by constructor <;> decide +kernel
theorem prep15_8 : Prepared 15 8 := Or.inr ⟨base15_8,init15_8⟩
def base15_9 : Nat := baseWord 15 9
theorem init15_9 : initialOK (boxAt 15 9) (cachedGrid 15 9) base15_9 = true ∧
    basicTree 15 9 base15_9 = true := by constructor <;> decide +kernel
theorem prep15_9 : Prepared 15 9 := Or.inr ⟨base15_9,init15_9⟩
def base15_10 : Nat := baseWord 15 10
theorem init15_10 : initialOK (boxAt 15 10) (cachedGrid 15 10) base15_10 = true ∧
    basicTree 15 10 base15_10 = true := by constructor <;> decide +kernel
theorem prep15_10 : Prepared 15 10 := Or.inr ⟨base15_10,init15_10⟩
def base15_11 : Nat := baseWord 15 11
theorem init15_11 : initialOK (boxAt 15 11) (cachedGrid 15 11) base15_11 = true ∧
    basicTree 15 11 base15_11 = true := by constructor <;> decide +kernel
theorem prep15_11 : Prepared 15 11 := Or.inr ⟨base15_11,init15_11⟩
def base15_12 : Nat := baseWord 15 12
theorem init15_12 : initialOK (boxAt 15 12) (cachedGrid 15 12) base15_12 = true ∧
    basicTree 15 12 base15_12 = true := by constructor <;> decide +kernel
theorem prep15_12 : Prepared 15 12 := Or.inr ⟨base15_12,init15_12⟩
def base15_13 : Nat := baseWord 15 13
theorem init15_13 : initialOK (boxAt 15 13) (cachedGrid 15 13) base15_13 = true ∧
    basicTree 15 13 base15_13 = true := by constructor <;> decide +kernel
theorem prep15_13 : Prepared 15 13 := Or.inr ⟨base15_13,init15_13⟩
def base15_14 : Nat := baseWord 15 14
theorem init15_14 : initialOK (boxAt 15 14) (cachedGrid 15 14) base15_14 = true ∧
    basicTree 15 14 base15_14 = true := by constructor <;> decide +kernel
theorem prep15_14 : Prepared 15 14 := Or.inr ⟨base15_14,init15_14⟩
def base15_15 : Nat := baseWord 15 15
theorem init15_15 : initialOK (boxAt 15 15) (cachedGrid 15 15) base15_15 = true ∧
    basicTree 15 15 base15_15 = true := by constructor <;> decide +kernel
theorem prep15_15 : Prepared 15 15 := Or.inr ⟨base15_15,init15_15⟩
def base15_16 : Nat := baseWord 15 16
theorem init15_16 : initialOK (boxAt 15 16) (cachedGrid 15 16) base15_16 = true ∧
    basicTree 15 16 base15_16 = true := by constructor <;> decide +kernel
theorem prep15_16 : Prepared 15 16 := Or.inr ⟨base15_16,init15_16⟩
def base15_17 : Nat := baseWord 15 17
theorem init15_17 : initialOK (boxAt 15 17) (cachedGrid 15 17) base15_17 = true ∧
    basicTree 15 17 base15_17 = true := by constructor <;> decide +kernel
theorem prep15_17 : Prepared 15 17 := Or.inr ⟨base15_17,init15_17⟩
def base15_18 : Nat := baseWord 15 18
theorem init15_18 : initialOK (boxAt 15 18) (cachedGrid 15 18) base15_18 = true ∧
    basicTree 15 18 base15_18 = true := by constructor <;> decide +kernel
theorem prep15_18 : Prepared 15 18 := Or.inr ⟨base15_18,init15_18⟩
theorem prep15_19 : Prepared 15 19 := Or.inl (by decide +kernel)
theorem prep15_20 : Prepared 15 20 := Or.inl (by decide +kernel)
theorem prep15_21 : Prepared 15 21 := Or.inl (by decide +kernel)
theorem prep15_22 : Prepared 15 22 := Or.inl (by decide +kernel)
theorem prep15_23 : Prepared 15 23 := Or.inl (by decide +kernel)
theorem prep15_24 : Prepared 15 24 := Or.inl (by decide +kernel)
theorem prep15_25 : Prepared 15 25 := Or.inl (by decide +kernel)
theorem prep15_26 : Prepared 15 26 := Or.inl (by decide +kernel)
theorem prep15_27 : Prepared 15 27 := Or.inl (by decide +kernel)
theorem prep15_28 : Prepared 15 28 := Or.inl (by decide +kernel)
theorem prep15_29 : Prepared 15 29 := Or.inl (by decide +kernel)
theorem prep15_30 : Prepared 15 30 := Or.inl (by decide +kernel)
theorem prep15_31 : Prepared 15 31 := Or.inl (by decide +kernel)
theorem prep15_32 : Prepared 15 32 := Or.inl (by decide +kernel)
theorem prep15_33 : Prepared 15 33 := Or.inl (by decide +kernel)
theorem prep15_34 : Prepared 15 34 := Or.inl (by decide +kernel)
theorem prep15_35 : Prepared 15 35 := Or.inl (by decide +kernel)
theorem prep15_36 : Prepared 15 36 := Or.inl (by decide +kernel)
theorem prep15_37 : Prepared 15 37 := Or.inl (by decide +kernel)
theorem prep15_38 : Prepared 15 38 := Or.inl (by decide +kernel)
theorem prep15_39 : Prepared 15 39 := Or.inl (by decide +kernel)
theorem prep15_40 : Prepared 15 40 := Or.inl (by decide +kernel)
theorem prep15_41 : Prepared 15 41 := Or.inl (by decide +kernel)
theorem prep15_42 : Prepared 15 42 := Or.inl (by decide +kernel)
theorem prep15_43 : Prepared 15 43 := Or.inl (by decide +kernel)
theorem prep15_44 : Prepared 15 44 := Or.inl (by decide +kernel)
theorem prep15_45 : Prepared 15 45 := Or.inl (by decide +kernel)
theorem prep15_46 : Prepared 15 46 := Or.inl (by decide +kernel)
theorem prep15_47 : Prepared 15 47 := Or.inl (by decide +kernel)
theorem prep15_48 : Prepared 15 48 := Or.inl (by decide +kernel)
theorem prep15_49 : Prepared 15 49 := Or.inl (by decide +kernel)

theorem prep15 : ∀ j < 50, Prepared 15 j := by
  have h : Segment (Prepared 15) 0 50 :=
    ⟨prep15_0, prep15_1, prep15_2, prep15_3, prep15_4,
     prep15_5, prep15_6, prep15_7, prep15_8, prep15_9,
     prep15_10, prep15_11, prep15_12, prep15_13, prep15_14,
     prep15_15, prep15_16, prep15_17, prep15_18, prep15_19,
     prep15_20, prep15_21, prep15_22, prep15_23, prep15_24,
     prep15_25, prep15_26, prep15_27, prep15_28, prep15_29,
     prep15_30, prep15_31, prep15_32, prep15_33, prep15_34,
     prep15_35, prep15_36, prep15_37, prep15_38, prep15_39,
     prep15_40, prep15_41, prep15_42, prep15_43, prep15_44,
     prep15_45, prep15_46, prep15_47, prep15_48, prep15_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
