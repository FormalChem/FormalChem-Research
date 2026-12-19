import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base13_0 : Nat := baseWord 13 0
theorem init13_0 : initialOK (boxAt 13 0) (cachedGrid 13 0) base13_0 = true ∧
    basicTree 13 0 base13_0 = true := by constructor <;> decide +kernel
theorem prep13_0 : Prepared 13 0 := Or.inr ⟨base13_0,init13_0⟩
def base13_1 : Nat := baseWord 13 1
theorem init13_1 : initialOK (boxAt 13 1) (cachedGrid 13 1) base13_1 = true ∧
    basicTree 13 1 base13_1 = true := by constructor <;> decide +kernel
theorem prep13_1 : Prepared 13 1 := Or.inr ⟨base13_1,init13_1⟩
def base13_2 : Nat := baseWord 13 2
theorem init13_2 : initialOK (boxAt 13 2) (cachedGrid 13 2) base13_2 = true ∧
    basicTree 13 2 base13_2 = true := by constructor <;> decide +kernel
theorem prep13_2 : Prepared 13 2 := Or.inr ⟨base13_2,init13_2⟩
def base13_3 : Nat := baseWord 13 3
theorem init13_3 : initialOK (boxAt 13 3) (cachedGrid 13 3) base13_3 = true ∧
    basicTree 13 3 base13_3 = true := by constructor <;> decide +kernel
theorem prep13_3 : Prepared 13 3 := Or.inr ⟨base13_3,init13_3⟩
def base13_4 : Nat := baseWord 13 4
theorem init13_4 : initialOK (boxAt 13 4) (cachedGrid 13 4) base13_4 = true ∧
    basicTree 13 4 base13_4 = true := by constructor <;> decide +kernel
theorem prep13_4 : Prepared 13 4 := Or.inr ⟨base13_4,init13_4⟩
def base13_5 : Nat := baseWord 13 5
theorem init13_5 : initialOK (boxAt 13 5) (cachedGrid 13 5) base13_5 = true ∧
    basicTree 13 5 base13_5 = true := by constructor <;> decide +kernel
theorem prep13_5 : Prepared 13 5 := Or.inr ⟨base13_5,init13_5⟩
def base13_6 : Nat := baseWord 13 6
theorem init13_6 : initialOK (boxAt 13 6) (cachedGrid 13 6) base13_6 = true ∧
    basicTree 13 6 base13_6 = true := by constructor <;> decide +kernel
theorem prep13_6 : Prepared 13 6 := Or.inr ⟨base13_6,init13_6⟩
def base13_7 : Nat := baseWord 13 7
theorem init13_7 : initialOK (boxAt 13 7) (cachedGrid 13 7) base13_7 = true ∧
    basicTree 13 7 base13_7 = true := by constructor <;> decide +kernel
theorem prep13_7 : Prepared 13 7 := Or.inr ⟨base13_7,init13_7⟩
def base13_8 : Nat := baseWord 13 8
theorem init13_8 : initialOK (boxAt 13 8) (cachedGrid 13 8) base13_8 = true ∧
    basicTree 13 8 base13_8 = true := by constructor <;> decide +kernel
theorem prep13_8 : Prepared 13 8 := Or.inr ⟨base13_8,init13_8⟩
def base13_9 : Nat := baseWord 13 9
theorem init13_9 : initialOK (boxAt 13 9) (cachedGrid 13 9) base13_9 = true ∧
    basicTree 13 9 base13_9 = true := by constructor <;> decide +kernel
theorem prep13_9 : Prepared 13 9 := Or.inr ⟨base13_9,init13_9⟩
def base13_10 : Nat := baseWord 13 10
theorem init13_10 : initialOK (boxAt 13 10) (cachedGrid 13 10) base13_10 = true ∧
    basicTree 13 10 base13_10 = true := by constructor <;> decide +kernel
theorem prep13_10 : Prepared 13 10 := Or.inr ⟨base13_10,init13_10⟩
def base13_11 : Nat := baseWord 13 11
theorem init13_11 : initialOK (boxAt 13 11) (cachedGrid 13 11) base13_11 = true ∧
    basicTree 13 11 base13_11 = true := by constructor <;> decide +kernel
theorem prep13_11 : Prepared 13 11 := Or.inr ⟨base13_11,init13_11⟩
def base13_12 : Nat := baseWord 13 12
theorem init13_12 : initialOK (boxAt 13 12) (cachedGrid 13 12) base13_12 = true ∧
    basicTree 13 12 base13_12 = true := by constructor <;> decide +kernel
theorem prep13_12 : Prepared 13 12 := Or.inr ⟨base13_12,init13_12⟩
def base13_13 : Nat := baseWord 13 13
theorem init13_13 : initialOK (boxAt 13 13) (cachedGrid 13 13) base13_13 = true ∧
    basicTree 13 13 base13_13 = true := by constructor <;> decide +kernel
theorem prep13_13 : Prepared 13 13 := Or.inr ⟨base13_13,init13_13⟩
def base13_14 : Nat := baseWord 13 14
theorem init13_14 : initialOK (boxAt 13 14) (cachedGrid 13 14) base13_14 = true ∧
    basicTree 13 14 base13_14 = true := by constructor <;> decide +kernel
theorem prep13_14 : Prepared 13 14 := Or.inr ⟨base13_14,init13_14⟩
def base13_15 : Nat := baseWord 13 15
theorem init13_15 : initialOK (boxAt 13 15) (cachedGrid 13 15) base13_15 = true ∧
    basicTree 13 15 base13_15 = true := by constructor <;> decide +kernel
theorem prep13_15 : Prepared 13 15 := Or.inr ⟨base13_15,init13_15⟩
def base13_16 : Nat := baseWord 13 16
theorem init13_16 : initialOK (boxAt 13 16) (cachedGrid 13 16) base13_16 = true ∧
    basicTree 13 16 base13_16 = true := by constructor <;> decide +kernel
theorem prep13_16 : Prepared 13 16 := Or.inr ⟨base13_16,init13_16⟩
def base13_17 : Nat := baseWord 13 17
theorem init13_17 : initialOK (boxAt 13 17) (cachedGrid 13 17) base13_17 = true ∧
    basicTree 13 17 base13_17 = true := by constructor <;> decide +kernel
theorem prep13_17 : Prepared 13 17 := Or.inr ⟨base13_17,init13_17⟩
def base13_18 : Nat := baseWord 13 18
theorem init13_18 : initialOK (boxAt 13 18) (cachedGrid 13 18) base13_18 = true ∧
    basicTree 13 18 base13_18 = true := by constructor <;> decide +kernel
theorem prep13_18 : Prepared 13 18 := Or.inr ⟨base13_18,init13_18⟩
def base13_19 : Nat := baseWord 13 19
theorem init13_19 : initialOK (boxAt 13 19) (cachedGrid 13 19) base13_19 = true ∧
    basicTree 13 19 base13_19 = true := by constructor <;> decide +kernel
theorem prep13_19 : Prepared 13 19 := Or.inr ⟨base13_19,init13_19⟩
def base13_20 : Nat := baseWord 13 20
theorem init13_20 : initialOK (boxAt 13 20) (cachedGrid 13 20) base13_20 = true ∧
    basicTree 13 20 base13_20 = true := by constructor <;> decide +kernel
theorem prep13_20 : Prepared 13 20 := Or.inr ⟨base13_20,init13_20⟩
def base13_21 : Nat := baseWord 13 21
theorem init13_21 : initialOK (boxAt 13 21) (cachedGrid 13 21) base13_21 = true ∧
    basicTree 13 21 base13_21 = true := by constructor <;> decide +kernel
theorem prep13_21 : Prepared 13 21 := Or.inr ⟨base13_21,init13_21⟩
def base13_22 : Nat := baseWord 13 22
theorem init13_22 : initialOK (boxAt 13 22) (cachedGrid 13 22) base13_22 = true ∧
    basicTree 13 22 base13_22 = true := by constructor <;> decide +kernel
theorem prep13_22 : Prepared 13 22 := Or.inr ⟨base13_22,init13_22⟩
def base13_23 : Nat := baseWord 13 23
theorem init13_23 : initialOK (boxAt 13 23) (cachedGrid 13 23) base13_23 = true ∧
    basicTree 13 23 base13_23 = true := by constructor <;> decide +kernel
theorem prep13_23 : Prepared 13 23 := Or.inr ⟨base13_23,init13_23⟩
theorem prep13_24 : Prepared 13 24 := Or.inl (by decide +kernel)
theorem prep13_25 : Prepared 13 25 := Or.inl (by decide +kernel)
theorem prep13_26 : Prepared 13 26 := Or.inl (by decide +kernel)
theorem prep13_27 : Prepared 13 27 := Or.inl (by decide +kernel)
theorem prep13_28 : Prepared 13 28 := Or.inl (by decide +kernel)
theorem prep13_29 : Prepared 13 29 := Or.inl (by decide +kernel)
theorem prep13_30 : Prepared 13 30 := Or.inl (by decide +kernel)
theorem prep13_31 : Prepared 13 31 := Or.inl (by decide +kernel)
theorem prep13_32 : Prepared 13 32 := Or.inl (by decide +kernel)
theorem prep13_33 : Prepared 13 33 := Or.inl (by decide +kernel)
theorem prep13_34 : Prepared 13 34 := Or.inl (by decide +kernel)
theorem prep13_35 : Prepared 13 35 := Or.inl (by decide +kernel)
theorem prep13_36 : Prepared 13 36 := Or.inl (by decide +kernel)
theorem prep13_37 : Prepared 13 37 := Or.inl (by decide +kernel)
theorem prep13_38 : Prepared 13 38 := Or.inl (by decide +kernel)
theorem prep13_39 : Prepared 13 39 := Or.inl (by decide +kernel)
theorem prep13_40 : Prepared 13 40 := Or.inl (by decide +kernel)
theorem prep13_41 : Prepared 13 41 := Or.inl (by decide +kernel)
theorem prep13_42 : Prepared 13 42 := Or.inl (by decide +kernel)
theorem prep13_43 : Prepared 13 43 := Or.inl (by decide +kernel)
theorem prep13_44 : Prepared 13 44 := Or.inl (by decide +kernel)
theorem prep13_45 : Prepared 13 45 := Or.inl (by decide +kernel)
theorem prep13_46 : Prepared 13 46 := Or.inl (by decide +kernel)
theorem prep13_47 : Prepared 13 47 := Or.inl (by decide +kernel)
theorem prep13_48 : Prepared 13 48 := Or.inl (by decide +kernel)
theorem prep13_49 : Prepared 13 49 := Or.inl (by decide +kernel)

theorem prep13 : ∀ j < 50, Prepared 13 j := by
  have h : Segment (Prepared 13) 0 50 :=
    ⟨prep13_0, prep13_1, prep13_2, prep13_3, prep13_4,
     prep13_5, prep13_6, prep13_7, prep13_8, prep13_9,
     prep13_10, prep13_11, prep13_12, prep13_13, prep13_14,
     prep13_15, prep13_16, prep13_17, prep13_18, prep13_19,
     prep13_20, prep13_21, prep13_22, prep13_23, prep13_24,
     prep13_25, prep13_26, prep13_27, prep13_28, prep13_29,
     prep13_30, prep13_31, prep13_32, prep13_33, prep13_34,
     prep13_35, prep13_36, prep13_37, prep13_38, prep13_39,
     prep13_40, prep13_41, prep13_42, prep13_43, prep13_44,
     prep13_45, prep13_46, prep13_47, prep13_48, prep13_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
