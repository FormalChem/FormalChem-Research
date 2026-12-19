import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_0 : Nat := baseWord 1 0
theorem init1_0 : initialOK (boxAt 1 0) (cachedGrid 1 0) base1_0 = true ∧
    basicTree 1 0 base1_0 = true := by constructor <;> decide +kernel
theorem prep1_0 : Prepared 1 0 := Or.inr ⟨base1_0,init1_0⟩
def base1_1 : Nat := baseWord 1 1
theorem init1_1 : initialOK (boxAt 1 1) (cachedGrid 1 1) base1_1 = true ∧
    basicTree 1 1 base1_1 = true := by constructor <;> decide +kernel
theorem prep1_1 : Prepared 1 1 := Or.inr ⟨base1_1,init1_1⟩
def base1_2 : Nat := baseWord 1 2
theorem init1_2 : initialOK (boxAt 1 2) (cachedGrid 1 2) base1_2 = true ∧
    basicTree 1 2 base1_2 = true := by constructor <;> decide +kernel
theorem prep1_2 : Prepared 1 2 := Or.inr ⟨base1_2,init1_2⟩
def base1_3 : Nat := baseWord 1 3
theorem init1_3 : initialOK (boxAt 1 3) (cachedGrid 1 3) base1_3 = true ∧
    basicTree 1 3 base1_3 = true := by constructor <;> decide +kernel
theorem prep1_3 : Prepared 1 3 := Or.inr ⟨base1_3,init1_3⟩
def base1_4 : Nat := baseWord 1 4
theorem init1_4 : initialOK (boxAt 1 4) (cachedGrid 1 4) base1_4 = true ∧
    basicTree 1 4 base1_4 = true := by constructor <;> decide +kernel
theorem prep1_4 : Prepared 1 4 := Or.inr ⟨base1_4,init1_4⟩
def base1_5 : Nat := baseWord 1 5
theorem init1_5 : initialOK (boxAt 1 5) (cachedGrid 1 5) base1_5 = true ∧
    basicTree 1 5 base1_5 = true := by constructor <;> decide +kernel
theorem prep1_5 : Prepared 1 5 := Or.inr ⟨base1_5,init1_5⟩
def base1_6 : Nat := baseWord 1 6
theorem init1_6 : initialOK (boxAt 1 6) (cachedGrid 1 6) base1_6 = true ∧
    basicTree 1 6 base1_6 = true := by constructor <;> decide +kernel
theorem prep1_6 : Prepared 1 6 := Or.inr ⟨base1_6,init1_6⟩
def base1_7 : Nat := baseWord 1 7
theorem init1_7 : initialOK (boxAt 1 7) (cachedGrid 1 7) base1_7 = true ∧
    basicTree 1 7 base1_7 = true := by constructor <;> decide +kernel
theorem prep1_7 : Prepared 1 7 := Or.inr ⟨base1_7,init1_7⟩
def base1_8 : Nat := baseWord 1 8
theorem init1_8 : initialOK (boxAt 1 8) (cachedGrid 1 8) base1_8 = true ∧
    basicTree 1 8 base1_8 = true := by constructor <;> decide +kernel
theorem prep1_8 : Prepared 1 8 := Or.inr ⟨base1_8,init1_8⟩
def base1_9 : Nat := baseWord 1 9
theorem init1_9 : initialOK (boxAt 1 9) (cachedGrid 1 9) base1_9 = true ∧
    basicTree 1 9 base1_9 = true := by constructor <;> decide +kernel
theorem prep1_9 : Prepared 1 9 := Or.inr ⟨base1_9,init1_9⟩
def base1_10 : Nat := baseWord 1 10
theorem init1_10 : initialOK (boxAt 1 10) (cachedGrid 1 10) base1_10 = true ∧
    basicTree 1 10 base1_10 = true := by constructor <;> decide +kernel
theorem prep1_10 : Prepared 1 10 := Or.inr ⟨base1_10,init1_10⟩
def base1_11 : Nat := baseWord 1 11
theorem init1_11 : initialOK (boxAt 1 11) (cachedGrid 1 11) base1_11 = true ∧
    basicTree 1 11 base1_11 = true := by constructor <;> decide +kernel
theorem prep1_11 : Prepared 1 11 := Or.inr ⟨base1_11,init1_11⟩
def base1_12 : Nat := baseWord 1 12
theorem init1_12 : initialOK (boxAt 1 12) (cachedGrid 1 12) base1_12 = true ∧
    basicTree 1 12 base1_12 = true := by constructor <;> decide +kernel
theorem prep1_12 : Prepared 1 12 := Or.inr ⟨base1_12,init1_12⟩
def base1_13 : Nat := baseWord 1 13
theorem init1_13 : initialOK (boxAt 1 13) (cachedGrid 1 13) base1_13 = true ∧
    basicTree 1 13 base1_13 = true := by constructor <;> decide +kernel
theorem prep1_13 : Prepared 1 13 := Or.inr ⟨base1_13,init1_13⟩
def base1_14 : Nat := baseWord 1 14
theorem init1_14 : initialOK (boxAt 1 14) (cachedGrid 1 14) base1_14 = true ∧
    basicTree 1 14 base1_14 = true := by constructor <;> decide +kernel
theorem prep1_14 : Prepared 1 14 := Or.inr ⟨base1_14,init1_14⟩
def base1_15 : Nat := baseWord 1 15
theorem init1_15 : initialOK (boxAt 1 15) (cachedGrid 1 15) base1_15 = true ∧
    basicTree 1 15 base1_15 = true := by constructor <;> decide +kernel
theorem prep1_15 : Prepared 1 15 := Or.inr ⟨base1_15,init1_15⟩
def base1_16 : Nat := baseWord 1 16
theorem init1_16 : initialOK (boxAt 1 16) (cachedGrid 1 16) base1_16 = true ∧
    basicTree 1 16 base1_16 = true := by constructor <;> decide +kernel
theorem prep1_16 : Prepared 1 16 := Or.inr ⟨base1_16,init1_16⟩
def base1_17 : Nat := baseWord 1 17
theorem init1_17 : initialOK (boxAt 1 17) (cachedGrid 1 17) base1_17 = true ∧
    basicTree 1 17 base1_17 = true := by constructor <;> decide +kernel
theorem prep1_17 : Prepared 1 17 := Or.inr ⟨base1_17,init1_17⟩
def base1_18 : Nat := baseWord 1 18
theorem init1_18 : initialOK (boxAt 1 18) (cachedGrid 1 18) base1_18 = true ∧
    basicTree 1 18 base1_18 = true := by constructor <;> decide +kernel
theorem prep1_18 : Prepared 1 18 := Or.inr ⟨base1_18,init1_18⟩
def base1_19 : Nat := baseWord 1 19
theorem init1_19 : initialOK (boxAt 1 19) (cachedGrid 1 19) base1_19 = true ∧
    basicTree 1 19 base1_19 = true := by constructor <;> decide +kernel
theorem prep1_19 : Prepared 1 19 := Or.inr ⟨base1_19,init1_19⟩
def base1_20 : Nat := baseWord 1 20
theorem init1_20 : initialOK (boxAt 1 20) (cachedGrid 1 20) base1_20 = true ∧
    basicTree 1 20 base1_20 = true := by constructor <;> decide +kernel
theorem prep1_20 : Prepared 1 20 := Or.inr ⟨base1_20,init1_20⟩
def base1_21 : Nat := baseWord 1 21
theorem init1_21 : initialOK (boxAt 1 21) (cachedGrid 1 21) base1_21 = true ∧
    basicTree 1 21 base1_21 = true := by constructor <;> decide +kernel
theorem prep1_21 : Prepared 1 21 := Or.inr ⟨base1_21,init1_21⟩
def base1_22 : Nat := baseWord 1 22
theorem init1_22 : initialOK (boxAt 1 22) (cachedGrid 1 22) base1_22 = true ∧
    basicTree 1 22 base1_22 = true := by constructor <;> decide +kernel
theorem prep1_22 : Prepared 1 22 := Or.inr ⟨base1_22,init1_22⟩
def base1_23 : Nat := baseWord 1 23
theorem init1_23 : initialOK (boxAt 1 23) (cachedGrid 1 23) base1_23 = true ∧
    basicTree 1 23 base1_23 = true := by constructor <;> decide +kernel
theorem prep1_23 : Prepared 1 23 := Or.inr ⟨base1_23,init1_23⟩
def base1_24 : Nat := baseWord 1 24
theorem init1_24 : initialOK (boxAt 1 24) (cachedGrid 1 24) base1_24 = true ∧
    basicTree 1 24 base1_24 = true := by constructor <;> decide +kernel
theorem prep1_24 : Prepared 1 24 := Or.inr ⟨base1_24,init1_24⟩
theorem prep1_25 : Prepared 1 25 := Or.inl (by decide +kernel)
theorem prep1_26 : Prepared 1 26 := Or.inl (by decide +kernel)
theorem prep1_27 : Prepared 1 27 := Or.inl (by decide +kernel)
theorem prep1_28 : Prepared 1 28 := Or.inl (by decide +kernel)
theorem prep1_29 : Prepared 1 29 := Or.inl (by decide +kernel)
theorem prep1_30 : Prepared 1 30 := Or.inl (by decide +kernel)
theorem prep1_31 : Prepared 1 31 := Or.inl (by decide +kernel)
theorem prep1_32 : Prepared 1 32 := Or.inl (by decide +kernel)
theorem prep1_33 : Prepared 1 33 := Or.inl (by decide +kernel)
theorem prep1_34 : Prepared 1 34 := Or.inl (by decide +kernel)
theorem prep1_35 : Prepared 1 35 := Or.inl (by decide +kernel)
theorem prep1_36 : Prepared 1 36 := Or.inl (by decide +kernel)
theorem prep1_37 : Prepared 1 37 := Or.inl (by decide +kernel)
theorem prep1_38 : Prepared 1 38 := Or.inl (by decide +kernel)
theorem prep1_39 : Prepared 1 39 := Or.inl (by decide +kernel)
def base1_40 : Nat := baseWord 1 40
theorem init1_40 : initialOK (boxAt 1 40) (cachedGrid 1 40) base1_40 = true ∧
    basicTree 1 40 base1_40 = true := by constructor <;> decide +kernel
theorem prep1_40 : Prepared 1 40 := Or.inr ⟨base1_40,init1_40⟩
def base1_41 : Nat := baseWord 1 41
theorem init1_41 : initialOK (boxAt 1 41) (cachedGrid 1 41) base1_41 = true ∧
    basicTree 1 41 base1_41 = true := by constructor <;> decide +kernel
theorem prep1_41 : Prepared 1 41 := Or.inr ⟨base1_41,init1_41⟩
def base1_42 : Nat := baseWord 1 42
theorem init1_42 : initialOK (boxAt 1 42) (cachedGrid 1 42) base1_42 = true ∧
    basicTree 1 42 base1_42 = true := by constructor <;> decide +kernel
theorem prep1_42 : Prepared 1 42 := Or.inr ⟨base1_42,init1_42⟩
def base1_43 : Nat := baseWord 1 43
theorem init1_43 : initialOK (boxAt 1 43) (cachedGrid 1 43) base1_43 = true ∧
    basicTree 1 43 base1_43 = true := by constructor <;> decide +kernel
theorem prep1_43 : Prepared 1 43 := Or.inr ⟨base1_43,init1_43⟩
def base1_44 : Nat := baseWord 1 44
theorem init1_44 : initialOK (boxAt 1 44) (cachedGrid 1 44) base1_44 = true ∧
    basicTree 1 44 base1_44 = true := by constructor <;> decide +kernel
theorem prep1_44 : Prepared 1 44 := Or.inr ⟨base1_44,init1_44⟩
def base1_45 : Nat := baseWord 1 45
theorem init1_45 : initialOK (boxAt 1 45) (cachedGrid 1 45) base1_45 = true ∧
    basicTree 1 45 base1_45 = true := by constructor <;> decide +kernel
theorem prep1_45 : Prepared 1 45 := Or.inr ⟨base1_45,init1_45⟩
def base1_46 : Nat := baseWord 1 46
theorem init1_46 : initialOK (boxAt 1 46) (cachedGrid 1 46) base1_46 = true ∧
    basicTree 1 46 base1_46 = true := by constructor <;> decide +kernel
theorem prep1_46 : Prepared 1 46 := Or.inr ⟨base1_46,init1_46⟩
def base1_47 : Nat := baseWord 1 47
theorem init1_47 : initialOK (boxAt 1 47) (cachedGrid 1 47) base1_47 = true ∧
    basicTree 1 47 base1_47 = true := by constructor <;> decide +kernel
theorem prep1_47 : Prepared 1 47 := Or.inr ⟨base1_47,init1_47⟩
def base1_48 : Nat := baseWord 1 48
theorem init1_48 : initialOK (boxAt 1 48) (cachedGrid 1 48) base1_48 = true ∧
    basicTree 1 48 base1_48 = true := by constructor <;> decide +kernel
theorem prep1_48 : Prepared 1 48 := Or.inr ⟨base1_48,init1_48⟩
def base1_49 : Nat := baseWord 1 49
theorem init1_49 : initialOK (boxAt 1 49) (cachedGrid 1 49) base1_49 = true ∧
    basicTree 1 49 base1_49 = true := by constructor <;> decide +kernel
theorem prep1_49 : Prepared 1 49 := Or.inr ⟨base1_49,init1_49⟩

theorem prep1 : ∀ j < 50, Prepared 1 j := by
  have h : Segment (Prepared 1) 0 50 :=
    ⟨prep1_0, prep1_1, prep1_2, prep1_3, prep1_4,
     prep1_5, prep1_6, prep1_7, prep1_8, prep1_9,
     prep1_10, prep1_11, prep1_12, prep1_13, prep1_14,
     prep1_15, prep1_16, prep1_17, prep1_18, prep1_19,
     prep1_20, prep1_21, prep1_22, prep1_23, prep1_24,
     prep1_25, prep1_26, prep1_27, prep1_28, prep1_29,
     prep1_30, prep1_31, prep1_32, prep1_33, prep1_34,
     prep1_35, prep1_36, prep1_37, prep1_38, prep1_39,
     prep1_40, prep1_41, prep1_42, prep1_43, prep1_44,
     prep1_45, prep1_46, prep1_47, prep1_48, prep1_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
