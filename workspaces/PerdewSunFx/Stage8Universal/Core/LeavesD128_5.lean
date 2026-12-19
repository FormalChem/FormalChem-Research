import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_0 : Nat := baseWord 5 0
theorem init5_0 : initialOK (boxAt 5 0) (cachedGrid 5 0) base5_0 = true ∧
    basicTree 5 0 base5_0 = true := by constructor <;> decide +kernel
theorem prep5_0 : Prepared 5 0 := Or.inr ⟨base5_0,init5_0⟩
def base5_1 : Nat := baseWord 5 1
theorem init5_1 : initialOK (boxAt 5 1) (cachedGrid 5 1) base5_1 = true ∧
    basicTree 5 1 base5_1 = true := by constructor <;> decide +kernel
theorem prep5_1 : Prepared 5 1 := Or.inr ⟨base5_1,init5_1⟩
def base5_2 : Nat := baseWord 5 2
theorem init5_2 : initialOK (boxAt 5 2) (cachedGrid 5 2) base5_2 = true ∧
    basicTree 5 2 base5_2 = true := by constructor <;> decide +kernel
theorem prep5_2 : Prepared 5 2 := Or.inr ⟨base5_2,init5_2⟩
def base5_3 : Nat := baseWord 5 3
theorem init5_3 : initialOK (boxAt 5 3) (cachedGrid 5 3) base5_3 = true ∧
    basicTree 5 3 base5_3 = true := by constructor <;> decide +kernel
theorem prep5_3 : Prepared 5 3 := Or.inr ⟨base5_3,init5_3⟩
def base5_4 : Nat := baseWord 5 4
theorem init5_4 : initialOK (boxAt 5 4) (cachedGrid 5 4) base5_4 = true ∧
    basicTree 5 4 base5_4 = true := by constructor <;> decide +kernel
theorem prep5_4 : Prepared 5 4 := Or.inr ⟨base5_4,init5_4⟩
def base5_5 : Nat := baseWord 5 5
theorem init5_5 : initialOK (boxAt 5 5) (cachedGrid 5 5) base5_5 = true ∧
    basicTree 5 5 base5_5 = true := by constructor <;> decide +kernel
theorem prep5_5 : Prepared 5 5 := Or.inr ⟨base5_5,init5_5⟩
def base5_6 : Nat := baseWord 5 6
theorem init5_6 : initialOK (boxAt 5 6) (cachedGrid 5 6) base5_6 = true ∧
    basicTree 5 6 base5_6 = true := by constructor <;> decide +kernel
theorem prep5_6 : Prepared 5 6 := Or.inr ⟨base5_6,init5_6⟩
def base5_7 : Nat := baseWord 5 7
theorem init5_7 : initialOK (boxAt 5 7) (cachedGrid 5 7) base5_7 = true ∧
    basicTree 5 7 base5_7 = true := by constructor <;> decide +kernel
theorem prep5_7 : Prepared 5 7 := Or.inr ⟨base5_7,init5_7⟩
def base5_8 : Nat := baseWord 5 8
theorem init5_8 : initialOK (boxAt 5 8) (cachedGrid 5 8) base5_8 = true ∧
    basicTree 5 8 base5_8 = true := by constructor <;> decide +kernel
theorem prep5_8 : Prepared 5 8 := Or.inr ⟨base5_8,init5_8⟩
def base5_9 : Nat := baseWord 5 9
theorem init5_9 : initialOK (boxAt 5 9) (cachedGrid 5 9) base5_9 = true ∧
    basicTree 5 9 base5_9 = true := by constructor <;> decide +kernel
theorem prep5_9 : Prepared 5 9 := Or.inr ⟨base5_9,init5_9⟩
def base5_10 : Nat := baseWord 5 10
theorem init5_10 : initialOK (boxAt 5 10) (cachedGrid 5 10) base5_10 = true ∧
    basicTree 5 10 base5_10 = true := by constructor <;> decide +kernel
theorem prep5_10 : Prepared 5 10 := Or.inr ⟨base5_10,init5_10⟩
def base5_11 : Nat := baseWord 5 11
theorem init5_11 : initialOK (boxAt 5 11) (cachedGrid 5 11) base5_11 = true ∧
    basicTree 5 11 base5_11 = true := by constructor <;> decide +kernel
theorem prep5_11 : Prepared 5 11 := Or.inr ⟨base5_11,init5_11⟩
def base5_12 : Nat := baseWord 5 12
theorem init5_12 : initialOK (boxAt 5 12) (cachedGrid 5 12) base5_12 = true ∧
    basicTree 5 12 base5_12 = true := by constructor <;> decide +kernel
theorem prep5_12 : Prepared 5 12 := Or.inr ⟨base5_12,init5_12⟩
def base5_13 : Nat := baseWord 5 13
theorem init5_13 : initialOK (boxAt 5 13) (cachedGrid 5 13) base5_13 = true ∧
    basicTree 5 13 base5_13 = true := by constructor <;> decide +kernel
theorem prep5_13 : Prepared 5 13 := Or.inr ⟨base5_13,init5_13⟩
def base5_14 : Nat := baseWord 5 14
theorem init5_14 : initialOK (boxAt 5 14) (cachedGrid 5 14) base5_14 = true ∧
    basicTree 5 14 base5_14 = true := by constructor <;> decide +kernel
theorem prep5_14 : Prepared 5 14 := Or.inr ⟨base5_14,init5_14⟩
def base5_15 : Nat := baseWord 5 15
theorem init5_15 : initialOK (boxAt 5 15) (cachedGrid 5 15) base5_15 = true ∧
    basicTree 5 15 base5_15 = true := by constructor <;> decide +kernel
theorem prep5_15 : Prepared 5 15 := Or.inr ⟨base5_15,init5_15⟩
def base5_16 : Nat := baseWord 5 16
theorem init5_16 : initialOK (boxAt 5 16) (cachedGrid 5 16) base5_16 = true ∧
    basicTree 5 16 base5_16 = true := by constructor <;> decide +kernel
theorem prep5_16 : Prepared 5 16 := Or.inr ⟨base5_16,init5_16⟩
def base5_17 : Nat := baseWord 5 17
theorem init5_17 : initialOK (boxAt 5 17) (cachedGrid 5 17) base5_17 = true ∧
    basicTree 5 17 base5_17 = true := by constructor <;> decide +kernel
theorem prep5_17 : Prepared 5 17 := Or.inr ⟨base5_17,init5_17⟩
def base5_18 : Nat := baseWord 5 18
theorem init5_18 : initialOK (boxAt 5 18) (cachedGrid 5 18) base5_18 = true ∧
    basicTree 5 18 base5_18 = true := by constructor <;> decide +kernel
theorem prep5_18 : Prepared 5 18 := Or.inr ⟨base5_18,init5_18⟩
def base5_19 : Nat := baseWord 5 19
theorem init5_19 : initialOK (boxAt 5 19) (cachedGrid 5 19) base5_19 = true ∧
    basicTree 5 19 base5_19 = true := by constructor <;> decide +kernel
theorem prep5_19 : Prepared 5 19 := Or.inr ⟨base5_19,init5_19⟩
def base5_20 : Nat := baseWord 5 20
theorem init5_20 : initialOK (boxAt 5 20) (cachedGrid 5 20) base5_20 = true ∧
    basicTree 5 20 base5_20 = true := by constructor <;> decide +kernel
theorem prep5_20 : Prepared 5 20 := Or.inr ⟨base5_20,init5_20⟩
def base5_21 : Nat := baseWord 5 21
theorem init5_21 : initialOK (boxAt 5 21) (cachedGrid 5 21) base5_21 = true ∧
    basicTree 5 21 base5_21 = true := by constructor <;> decide +kernel
theorem prep5_21 : Prepared 5 21 := Or.inr ⟨base5_21,init5_21⟩
def base5_22 : Nat := baseWord 5 22
theorem init5_22 : initialOK (boxAt 5 22) (cachedGrid 5 22) base5_22 = true ∧
    basicTree 5 22 base5_22 = true := by constructor <;> decide +kernel
theorem prep5_22 : Prepared 5 22 := Or.inr ⟨base5_22,init5_22⟩
def base5_23 : Nat := baseWord 5 23
theorem init5_23 : initialOK (boxAt 5 23) (cachedGrid 5 23) base5_23 = true ∧
    basicTree 5 23 base5_23 = true := by constructor <;> decide +kernel
theorem prep5_23 : Prepared 5 23 := Or.inr ⟨base5_23,init5_23⟩
def base5_24 : Nat := baseWord 5 24
theorem init5_24 : initialOK (boxAt 5 24) (cachedGrid 5 24) base5_24 = true ∧
    basicTree 5 24 base5_24 = true := by constructor <;> decide +kernel
theorem prep5_24 : Prepared 5 24 := Or.inr ⟨base5_24,init5_24⟩
theorem prep5_25 : Prepared 5 25 := Or.inl (by decide +kernel)
theorem prep5_26 : Prepared 5 26 := Or.inl (by decide +kernel)
theorem prep5_27 : Prepared 5 27 := Or.inl (by decide +kernel)
theorem prep5_28 : Prepared 5 28 := Or.inl (by decide +kernel)
theorem prep5_29 : Prepared 5 29 := Or.inl (by decide +kernel)
theorem prep5_30 : Prepared 5 30 := Or.inl (by decide +kernel)
theorem prep5_31 : Prepared 5 31 := Or.inl (by decide +kernel)
theorem prep5_32 : Prepared 5 32 := Or.inl (by decide +kernel)
theorem prep5_33 : Prepared 5 33 := Or.inl (by decide +kernel)
theorem prep5_34 : Prepared 5 34 := Or.inl (by decide +kernel)
theorem prep5_35 : Prepared 5 35 := Or.inl (by decide +kernel)
theorem prep5_36 : Prepared 5 36 := Or.inl (by decide +kernel)
theorem prep5_37 : Prepared 5 37 := Or.inl (by decide +kernel)
theorem prep5_38 : Prepared 5 38 := Or.inl (by decide +kernel)
theorem prep5_39 : Prepared 5 39 := Or.inl (by decide +kernel)
theorem prep5_40 : Prepared 5 40 := Or.inl (by decide +kernel)
def base5_41 : Nat := baseWord 5 41
theorem init5_41 : initialOK (boxAt 5 41) (cachedGrid 5 41) base5_41 = true ∧
    basicTree 5 41 base5_41 = true := by constructor <;> decide +kernel
theorem prep5_41 : Prepared 5 41 := Or.inr ⟨base5_41,init5_41⟩
def base5_42 : Nat := baseWord 5 42
theorem init5_42 : initialOK (boxAt 5 42) (cachedGrid 5 42) base5_42 = true ∧
    basicTree 5 42 base5_42 = true := by constructor <;> decide +kernel
theorem prep5_42 : Prepared 5 42 := Or.inr ⟨base5_42,init5_42⟩
def base5_43 : Nat := baseWord 5 43
theorem init5_43 : initialOK (boxAt 5 43) (cachedGrid 5 43) base5_43 = true ∧
    basicTree 5 43 base5_43 = true := by constructor <;> decide +kernel
theorem prep5_43 : Prepared 5 43 := Or.inr ⟨base5_43,init5_43⟩
def base5_44 : Nat := baseWord 5 44
theorem init5_44 : initialOK (boxAt 5 44) (cachedGrid 5 44) base5_44 = true ∧
    basicTree 5 44 base5_44 = true := by constructor <;> decide +kernel
theorem prep5_44 : Prepared 5 44 := Or.inr ⟨base5_44,init5_44⟩
def base5_45 : Nat := baseWord 5 45
theorem init5_45 : initialOK (boxAt 5 45) (cachedGrid 5 45) base5_45 = true ∧
    basicTree 5 45 base5_45 = true := by constructor <;> decide +kernel
theorem prep5_45 : Prepared 5 45 := Or.inr ⟨base5_45,init5_45⟩
def base5_46 : Nat := baseWord 5 46
theorem init5_46 : initialOK (boxAt 5 46) (cachedGrid 5 46) base5_46 = true ∧
    basicTree 5 46 base5_46 = true := by constructor <;> decide +kernel
theorem prep5_46 : Prepared 5 46 := Or.inr ⟨base5_46,init5_46⟩
def base5_47 : Nat := baseWord 5 47
theorem init5_47 : initialOK (boxAt 5 47) (cachedGrid 5 47) base5_47 = true ∧
    basicTree 5 47 base5_47 = true := by constructor <;> decide +kernel
theorem prep5_47 : Prepared 5 47 := Or.inr ⟨base5_47,init5_47⟩
def base5_48 : Nat := baseWord 5 48
theorem init5_48 : initialOK (boxAt 5 48) (cachedGrid 5 48) base5_48 = true ∧
    basicTree 5 48 base5_48 = true := by constructor <;> decide +kernel
theorem prep5_48 : Prepared 5 48 := Or.inr ⟨base5_48,init5_48⟩
def base5_49 : Nat := baseWord 5 49
theorem init5_49 : initialOK (boxAt 5 49) (cachedGrid 5 49) base5_49 = true ∧
    basicTree 5 49 base5_49 = true := by constructor <;> decide +kernel
theorem prep5_49 : Prepared 5 49 := Or.inr ⟨base5_49,init5_49⟩

theorem prep5 : ∀ j < 50, Prepared 5 j := by
  have h : Segment (Prepared 5) 0 50 :=
    ⟨prep5_0, prep5_1, prep5_2, prep5_3, prep5_4,
     prep5_5, prep5_6, prep5_7, prep5_8, prep5_9,
     prep5_10, prep5_11, prep5_12, prep5_13, prep5_14,
     prep5_15, prep5_16, prep5_17, prep5_18, prep5_19,
     prep5_20, prep5_21, prep5_22, prep5_23, prep5_24,
     prep5_25, prep5_26, prep5_27, prep5_28, prep5_29,
     prep5_30, prep5_31, prep5_32, prep5_33, prep5_34,
     prep5_35, prep5_36, prep5_37, prep5_38, prep5_39,
     prep5_40, prep5_41, prep5_42, prep5_43, prep5_44,
     prep5_45, prep5_46, prep5_47, prep5_48, prep5_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
