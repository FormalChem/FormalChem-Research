import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base9_0 : Nat := baseWord 9 0
theorem init9_0 : initialOK (boxAt 9 0) (cachedGrid 9 0) base9_0 = true ∧
    basicTree 9 0 base9_0 = true := by constructor <;> decide +kernel
theorem prep9_0 : Prepared 9 0 := Or.inr ⟨base9_0,init9_0⟩
def base9_1 : Nat := baseWord 9 1
theorem init9_1 : initialOK (boxAt 9 1) (cachedGrid 9 1) base9_1 = true ∧
    basicTree 9 1 base9_1 = true := by constructor <;> decide +kernel
theorem prep9_1 : Prepared 9 1 := Or.inr ⟨base9_1,init9_1⟩
def base9_2 : Nat := baseWord 9 2
theorem init9_2 : initialOK (boxAt 9 2) (cachedGrid 9 2) base9_2 = true ∧
    basicTree 9 2 base9_2 = true := by constructor <;> decide +kernel
theorem prep9_2 : Prepared 9 2 := Or.inr ⟨base9_2,init9_2⟩
def base9_3 : Nat := baseWord 9 3
theorem init9_3 : initialOK (boxAt 9 3) (cachedGrid 9 3) base9_3 = true ∧
    basicTree 9 3 base9_3 = true := by constructor <;> decide +kernel
theorem prep9_3 : Prepared 9 3 := Or.inr ⟨base9_3,init9_3⟩
def base9_4 : Nat := baseWord 9 4
theorem init9_4 : initialOK (boxAt 9 4) (cachedGrid 9 4) base9_4 = true ∧
    basicTree 9 4 base9_4 = true := by constructor <;> decide +kernel
theorem prep9_4 : Prepared 9 4 := Or.inr ⟨base9_4,init9_4⟩
def base9_5 : Nat := baseWord 9 5
theorem init9_5 : initialOK (boxAt 9 5) (cachedGrid 9 5) base9_5 = true ∧
    basicTree 9 5 base9_5 = true := by constructor <;> decide +kernel
theorem prep9_5 : Prepared 9 5 := Or.inr ⟨base9_5,init9_5⟩
def base9_6 : Nat := baseWord 9 6
theorem init9_6 : initialOK (boxAt 9 6) (cachedGrid 9 6) base9_6 = true ∧
    basicTree 9 6 base9_6 = true := by constructor <;> decide +kernel
theorem prep9_6 : Prepared 9 6 := Or.inr ⟨base9_6,init9_6⟩
def base9_7 : Nat := baseWord 9 7
theorem init9_7 : initialOK (boxAt 9 7) (cachedGrid 9 7) base9_7 = true ∧
    basicTree 9 7 base9_7 = true := by constructor <;> decide +kernel
theorem prep9_7 : Prepared 9 7 := Or.inr ⟨base9_7,init9_7⟩
def base9_8 : Nat := baseWord 9 8
theorem init9_8 : initialOK (boxAt 9 8) (cachedGrid 9 8) base9_8 = true ∧
    basicTree 9 8 base9_8 = true := by constructor <;> decide +kernel
theorem prep9_8 : Prepared 9 8 := Or.inr ⟨base9_8,init9_8⟩
def base9_9 : Nat := baseWord 9 9
theorem init9_9 : initialOK (boxAt 9 9) (cachedGrid 9 9) base9_9 = true ∧
    basicTree 9 9 base9_9 = true := by constructor <;> decide +kernel
theorem prep9_9 : Prepared 9 9 := Or.inr ⟨base9_9,init9_9⟩
def base9_10 : Nat := baseWord 9 10
theorem init9_10 : initialOK (boxAt 9 10) (cachedGrid 9 10) base9_10 = true ∧
    basicTree 9 10 base9_10 = true := by constructor <;> decide +kernel
theorem prep9_10 : Prepared 9 10 := Or.inr ⟨base9_10,init9_10⟩
def base9_11 : Nat := baseWord 9 11
theorem init9_11 : initialOK (boxAt 9 11) (cachedGrid 9 11) base9_11 = true ∧
    basicTree 9 11 base9_11 = true := by constructor <;> decide +kernel
theorem prep9_11 : Prepared 9 11 := Or.inr ⟨base9_11,init9_11⟩
def base9_12 : Nat := baseWord 9 12
theorem init9_12 : initialOK (boxAt 9 12) (cachedGrid 9 12) base9_12 = true ∧
    basicTree 9 12 base9_12 = true := by constructor <;> decide +kernel
theorem prep9_12 : Prepared 9 12 := Or.inr ⟨base9_12,init9_12⟩
def base9_13 : Nat := baseWord 9 13
theorem init9_13 : initialOK (boxAt 9 13) (cachedGrid 9 13) base9_13 = true ∧
    basicTree 9 13 base9_13 = true := by constructor <;> decide +kernel
theorem prep9_13 : Prepared 9 13 := Or.inr ⟨base9_13,init9_13⟩
def base9_14 : Nat := baseWord 9 14
theorem init9_14 : initialOK (boxAt 9 14) (cachedGrid 9 14) base9_14 = true ∧
    basicTree 9 14 base9_14 = true := by constructor <;> decide +kernel
theorem prep9_14 : Prepared 9 14 := Or.inr ⟨base9_14,init9_14⟩
def base9_15 : Nat := baseWord 9 15
theorem init9_15 : initialOK (boxAt 9 15) (cachedGrid 9 15) base9_15 = true ∧
    basicTree 9 15 base9_15 = true := by constructor <;> decide +kernel
theorem prep9_15 : Prepared 9 15 := Or.inr ⟨base9_15,init9_15⟩
def base9_16 : Nat := baseWord 9 16
theorem init9_16 : initialOK (boxAt 9 16) (cachedGrid 9 16) base9_16 = true ∧
    basicTree 9 16 base9_16 = true := by constructor <;> decide +kernel
theorem prep9_16 : Prepared 9 16 := Or.inr ⟨base9_16,init9_16⟩
def base9_17 : Nat := baseWord 9 17
theorem init9_17 : initialOK (boxAt 9 17) (cachedGrid 9 17) base9_17 = true ∧
    basicTree 9 17 base9_17 = true := by constructor <;> decide +kernel
theorem prep9_17 : Prepared 9 17 := Or.inr ⟨base9_17,init9_17⟩
def base9_18 : Nat := baseWord 9 18
theorem init9_18 : initialOK (boxAt 9 18) (cachedGrid 9 18) base9_18 = true ∧
    basicTree 9 18 base9_18 = true := by constructor <;> decide +kernel
theorem prep9_18 : Prepared 9 18 := Or.inr ⟨base9_18,init9_18⟩
def base9_19 : Nat := baseWord 9 19
theorem init9_19 : initialOK (boxAt 9 19) (cachedGrid 9 19) base9_19 = true ∧
    basicTree 9 19 base9_19 = true := by constructor <;> decide +kernel
theorem prep9_19 : Prepared 9 19 := Or.inr ⟨base9_19,init9_19⟩
def base9_20 : Nat := baseWord 9 20
theorem init9_20 : initialOK (boxAt 9 20) (cachedGrid 9 20) base9_20 = true ∧
    basicTree 9 20 base9_20 = true := by constructor <;> decide +kernel
theorem prep9_20 : Prepared 9 20 := Or.inr ⟨base9_20,init9_20⟩
def base9_21 : Nat := baseWord 9 21
theorem init9_21 : initialOK (boxAt 9 21) (cachedGrid 9 21) base9_21 = true ∧
    basicTree 9 21 base9_21 = true := by constructor <;> decide +kernel
theorem prep9_21 : Prepared 9 21 := Or.inr ⟨base9_21,init9_21⟩
def base9_22 : Nat := baseWord 9 22
theorem init9_22 : initialOK (boxAt 9 22) (cachedGrid 9 22) base9_22 = true ∧
    basicTree 9 22 base9_22 = true := by constructor <;> decide +kernel
theorem prep9_22 : Prepared 9 22 := Or.inr ⟨base9_22,init9_22⟩
def base9_23 : Nat := baseWord 9 23
theorem init9_23 : initialOK (boxAt 9 23) (cachedGrid 9 23) base9_23 = true ∧
    basicTree 9 23 base9_23 = true := by constructor <;> decide +kernel
theorem prep9_23 : Prepared 9 23 := Or.inr ⟨base9_23,init9_23⟩
def base9_24 : Nat := baseWord 9 24
theorem init9_24 : initialOK (boxAt 9 24) (cachedGrid 9 24) base9_24 = true ∧
    basicTree 9 24 base9_24 = true := by constructor <;> decide +kernel
theorem prep9_24 : Prepared 9 24 := Or.inr ⟨base9_24,init9_24⟩
theorem prep9_25 : Prepared 9 25 := Or.inl (by decide +kernel)
theorem prep9_26 : Prepared 9 26 := Or.inl (by decide +kernel)
theorem prep9_27 : Prepared 9 27 := Or.inl (by decide +kernel)
theorem prep9_28 : Prepared 9 28 := Or.inl (by decide +kernel)
theorem prep9_29 : Prepared 9 29 := Or.inl (by decide +kernel)
theorem prep9_30 : Prepared 9 30 := Or.inl (by decide +kernel)
theorem prep9_31 : Prepared 9 31 := Or.inl (by decide +kernel)
theorem prep9_32 : Prepared 9 32 := Or.inl (by decide +kernel)
theorem prep9_33 : Prepared 9 33 := Or.inl (by decide +kernel)
theorem prep9_34 : Prepared 9 34 := Or.inl (by decide +kernel)
theorem prep9_35 : Prepared 9 35 := Or.inl (by decide +kernel)
theorem prep9_36 : Prepared 9 36 := Or.inl (by decide +kernel)
theorem prep9_37 : Prepared 9 37 := Or.inl (by decide +kernel)
theorem prep9_38 : Prepared 9 38 := Or.inl (by decide +kernel)
theorem prep9_39 : Prepared 9 39 := Or.inl (by decide +kernel)
theorem prep9_40 : Prepared 9 40 := Or.inl (by decide +kernel)
theorem prep9_41 : Prepared 9 41 := Or.inl (by decide +kernel)
theorem prep9_42 : Prepared 9 42 := Or.inl (by decide +kernel)
theorem prep9_43 : Prepared 9 43 := Or.inl (by decide +kernel)
def base9_44 : Nat := baseWord 9 44
theorem init9_44 : initialOK (boxAt 9 44) (cachedGrid 9 44) base9_44 = true ∧
    basicTree 9 44 base9_44 = true := by constructor <;> decide +kernel
theorem prep9_44 : Prepared 9 44 := Or.inr ⟨base9_44,init9_44⟩
def base9_45 : Nat := baseWord 9 45
theorem init9_45 : initialOK (boxAt 9 45) (cachedGrid 9 45) base9_45 = true ∧
    basicTree 9 45 base9_45 = true := by constructor <;> decide +kernel
theorem prep9_45 : Prepared 9 45 := Or.inr ⟨base9_45,init9_45⟩
def base9_46 : Nat := baseWord 9 46
theorem init9_46 : initialOK (boxAt 9 46) (cachedGrid 9 46) base9_46 = true ∧
    basicTree 9 46 base9_46 = true := by constructor <;> decide +kernel
theorem prep9_46 : Prepared 9 46 := Or.inr ⟨base9_46,init9_46⟩
def base9_47 : Nat := baseWord 9 47
theorem init9_47 : initialOK (boxAt 9 47) (cachedGrid 9 47) base9_47 = true ∧
    basicTree 9 47 base9_47 = true := by constructor <;> decide +kernel
theorem prep9_47 : Prepared 9 47 := Or.inr ⟨base9_47,init9_47⟩
def base9_48 : Nat := baseWord 9 48
theorem init9_48 : initialOK (boxAt 9 48) (cachedGrid 9 48) base9_48 = true ∧
    basicTree 9 48 base9_48 = true := by constructor <;> decide +kernel
theorem prep9_48 : Prepared 9 48 := Or.inr ⟨base9_48,init9_48⟩
def base9_49 : Nat := baseWord 9 49
theorem init9_49 : initialOK (boxAt 9 49) (cachedGrid 9 49) base9_49 = true ∧
    basicTree 9 49 base9_49 = true := by constructor <;> decide +kernel
theorem prep9_49 : Prepared 9 49 := Or.inr ⟨base9_49,init9_49⟩

theorem prep9 : ∀ j < 50, Prepared 9 j := by
  have h : Segment (Prepared 9) 0 50 :=
    ⟨prep9_0, prep9_1, prep9_2, prep9_3, prep9_4,
     prep9_5, prep9_6, prep9_7, prep9_8, prep9_9,
     prep9_10, prep9_11, prep9_12, prep9_13, prep9_14,
     prep9_15, prep9_16, prep9_17, prep9_18, prep9_19,
     prep9_20, prep9_21, prep9_22, prep9_23, prep9_24,
     prep9_25, prep9_26, prep9_27, prep9_28, prep9_29,
     prep9_30, prep9_31, prep9_32, prep9_33, prep9_34,
     prep9_35, prep9_36, prep9_37, prep9_38, prep9_39,
     prep9_40, prep9_41, prep9_42, prep9_43, prep9_44,
     prep9_45, prep9_46, prep9_47, prep9_48, prep9_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
