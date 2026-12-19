import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base3_0 : Nat := baseWord 3 0
theorem init3_0 : initialOK (boxAt 3 0) (cachedGrid 3 0) base3_0 = true ∧
    basicTree 3 0 base3_0 = true := by constructor <;> decide +kernel
theorem prep3_0 : Prepared 3 0 := Or.inr ⟨base3_0,init3_0⟩
def base3_1 : Nat := baseWord 3 1
theorem init3_1 : initialOK (boxAt 3 1) (cachedGrid 3 1) base3_1 = true ∧
    basicTree 3 1 base3_1 = true := by constructor <;> decide +kernel
theorem prep3_1 : Prepared 3 1 := Or.inr ⟨base3_1,init3_1⟩
def base3_2 : Nat := baseWord 3 2
theorem init3_2 : initialOK (boxAt 3 2) (cachedGrid 3 2) base3_2 = true ∧
    basicTree 3 2 base3_2 = true := by constructor <;> decide +kernel
theorem prep3_2 : Prepared 3 2 := Or.inr ⟨base3_2,init3_2⟩
def base3_3 : Nat := baseWord 3 3
theorem init3_3 : initialOK (boxAt 3 3) (cachedGrid 3 3) base3_3 = true ∧
    basicTree 3 3 base3_3 = true := by constructor <;> decide +kernel
theorem prep3_3 : Prepared 3 3 := Or.inr ⟨base3_3,init3_3⟩
def base3_4 : Nat := baseWord 3 4
theorem init3_4 : initialOK (boxAt 3 4) (cachedGrid 3 4) base3_4 = true ∧
    basicTree 3 4 base3_4 = true := by constructor <;> decide +kernel
theorem prep3_4 : Prepared 3 4 := Or.inr ⟨base3_4,init3_4⟩
def base3_5 : Nat := baseWord 3 5
theorem init3_5 : initialOK (boxAt 3 5) (cachedGrid 3 5) base3_5 = true ∧
    basicTree 3 5 base3_5 = true := by constructor <;> decide +kernel
theorem prep3_5 : Prepared 3 5 := Or.inr ⟨base3_5,init3_5⟩
def base3_6 : Nat := baseWord 3 6
theorem init3_6 : initialOK (boxAt 3 6) (cachedGrid 3 6) base3_6 = true ∧
    basicTree 3 6 base3_6 = true := by constructor <;> decide +kernel
theorem prep3_6 : Prepared 3 6 := Or.inr ⟨base3_6,init3_6⟩
def base3_7 : Nat := baseWord 3 7
theorem init3_7 : initialOK (boxAt 3 7) (cachedGrid 3 7) base3_7 = true ∧
    basicTree 3 7 base3_7 = true := by constructor <;> decide +kernel
theorem prep3_7 : Prepared 3 7 := Or.inr ⟨base3_7,init3_7⟩
def base3_8 : Nat := baseWord 3 8
theorem init3_8 : initialOK (boxAt 3 8) (cachedGrid 3 8) base3_8 = true ∧
    basicTree 3 8 base3_8 = true := by constructor <;> decide +kernel
theorem prep3_8 : Prepared 3 8 := Or.inr ⟨base3_8,init3_8⟩
def base3_9 : Nat := baseWord 3 9
theorem init3_9 : initialOK (boxAt 3 9) (cachedGrid 3 9) base3_9 = true ∧
    basicTree 3 9 base3_9 = true := by constructor <;> decide +kernel
theorem prep3_9 : Prepared 3 9 := Or.inr ⟨base3_9,init3_9⟩
def base3_10 : Nat := baseWord 3 10
theorem init3_10 : initialOK (boxAt 3 10) (cachedGrid 3 10) base3_10 = true ∧
    basicTree 3 10 base3_10 = true := by constructor <;> decide +kernel
theorem prep3_10 : Prepared 3 10 := Or.inr ⟨base3_10,init3_10⟩
def base3_11 : Nat := baseWord 3 11
theorem init3_11 : initialOK (boxAt 3 11) (cachedGrid 3 11) base3_11 = true ∧
    basicTree 3 11 base3_11 = true := by constructor <;> decide +kernel
theorem prep3_11 : Prepared 3 11 := Or.inr ⟨base3_11,init3_11⟩
def base3_12 : Nat := baseWord 3 12
theorem init3_12 : initialOK (boxAt 3 12) (cachedGrid 3 12) base3_12 = true ∧
    basicTree 3 12 base3_12 = true := by constructor <;> decide +kernel
theorem prep3_12 : Prepared 3 12 := Or.inr ⟨base3_12,init3_12⟩
def base3_13 : Nat := baseWord 3 13
theorem init3_13 : initialOK (boxAt 3 13) (cachedGrid 3 13) base3_13 = true ∧
    basicTree 3 13 base3_13 = true := by constructor <;> decide +kernel
theorem prep3_13 : Prepared 3 13 := Or.inr ⟨base3_13,init3_13⟩
def base3_14 : Nat := baseWord 3 14
theorem init3_14 : initialOK (boxAt 3 14) (cachedGrid 3 14) base3_14 = true ∧
    basicTree 3 14 base3_14 = true := by constructor <;> decide +kernel
theorem prep3_14 : Prepared 3 14 := Or.inr ⟨base3_14,init3_14⟩
def base3_15 : Nat := baseWord 3 15
theorem init3_15 : initialOK (boxAt 3 15) (cachedGrid 3 15) base3_15 = true ∧
    basicTree 3 15 base3_15 = true := by constructor <;> decide +kernel
theorem prep3_15 : Prepared 3 15 := Or.inr ⟨base3_15,init3_15⟩
def base3_16 : Nat := baseWord 3 16
theorem init3_16 : initialOK (boxAt 3 16) (cachedGrid 3 16) base3_16 = true ∧
    basicTree 3 16 base3_16 = true := by constructor <;> decide +kernel
theorem prep3_16 : Prepared 3 16 := Or.inr ⟨base3_16,init3_16⟩
def base3_17 : Nat := baseWord 3 17
theorem init3_17 : initialOK (boxAt 3 17) (cachedGrid 3 17) base3_17 = true ∧
    basicTree 3 17 base3_17 = true := by constructor <;> decide +kernel
theorem prep3_17 : Prepared 3 17 := Or.inr ⟨base3_17,init3_17⟩
def base3_18 : Nat := baseWord 3 18
theorem init3_18 : initialOK (boxAt 3 18) (cachedGrid 3 18) base3_18 = true ∧
    basicTree 3 18 base3_18 = true := by constructor <;> decide +kernel
theorem prep3_18 : Prepared 3 18 := Or.inr ⟨base3_18,init3_18⟩
def base3_19 : Nat := baseWord 3 19
theorem init3_19 : initialOK (boxAt 3 19) (cachedGrid 3 19) base3_19 = true ∧
    basicTree 3 19 base3_19 = true := by constructor <;> decide +kernel
theorem prep3_19 : Prepared 3 19 := Or.inr ⟨base3_19,init3_19⟩
def base3_20 : Nat := baseWord 3 20
theorem init3_20 : initialOK (boxAt 3 20) (cachedGrid 3 20) base3_20 = true ∧
    basicTree 3 20 base3_20 = true := by constructor <;> decide +kernel
theorem prep3_20 : Prepared 3 20 := Or.inr ⟨base3_20,init3_20⟩
def base3_21 : Nat := baseWord 3 21
theorem init3_21 : initialOK (boxAt 3 21) (cachedGrid 3 21) base3_21 = true ∧
    basicTree 3 21 base3_21 = true := by constructor <;> decide +kernel
theorem prep3_21 : Prepared 3 21 := Or.inr ⟨base3_21,init3_21⟩
def base3_22 : Nat := baseWord 3 22
theorem init3_22 : initialOK (boxAt 3 22) (cachedGrid 3 22) base3_22 = true ∧
    basicTree 3 22 base3_22 = true := by constructor <;> decide +kernel
theorem prep3_22 : Prepared 3 22 := Or.inr ⟨base3_22,init3_22⟩
def base3_23 : Nat := baseWord 3 23
theorem init3_23 : initialOK (boxAt 3 23) (cachedGrid 3 23) base3_23 = true ∧
    basicTree 3 23 base3_23 = true := by constructor <;> decide +kernel
theorem prep3_23 : Prepared 3 23 := Or.inr ⟨base3_23,init3_23⟩
def base3_24 : Nat := baseWord 3 24
theorem init3_24 : initialOK (boxAt 3 24) (cachedGrid 3 24) base3_24 = true ∧
    basicTree 3 24 base3_24 = true := by constructor <;> decide +kernel
theorem prep3_24 : Prepared 3 24 := Or.inr ⟨base3_24,init3_24⟩
theorem prep3_25 : Prepared 3 25 := Or.inl (by decide +kernel)
theorem prep3_26 : Prepared 3 26 := Or.inl (by decide +kernel)
theorem prep3_27 : Prepared 3 27 := Or.inl (by decide +kernel)
theorem prep3_28 : Prepared 3 28 := Or.inl (by decide +kernel)
theorem prep3_29 : Prepared 3 29 := Or.inl (by decide +kernel)
theorem prep3_30 : Prepared 3 30 := Or.inl (by decide +kernel)
theorem prep3_31 : Prepared 3 31 := Or.inl (by decide +kernel)
theorem prep3_32 : Prepared 3 32 := Or.inl (by decide +kernel)
theorem prep3_33 : Prepared 3 33 := Or.inl (by decide +kernel)
theorem prep3_34 : Prepared 3 34 := Or.inl (by decide +kernel)
theorem prep3_35 : Prepared 3 35 := Or.inl (by decide +kernel)
theorem prep3_36 : Prepared 3 36 := Or.inl (by decide +kernel)
theorem prep3_37 : Prepared 3 37 := Or.inl (by decide +kernel)
theorem prep3_38 : Prepared 3 38 := Or.inl (by decide +kernel)
theorem prep3_39 : Prepared 3 39 := Or.inl (by decide +kernel)
def base3_40 : Nat := baseWord 3 40
theorem init3_40 : initialOK (boxAt 3 40) (cachedGrid 3 40) base3_40 = true ∧
    basicTree 3 40 base3_40 = true := by constructor <;> decide +kernel
theorem prep3_40 : Prepared 3 40 := Or.inr ⟨base3_40,init3_40⟩
def base3_41 : Nat := baseWord 3 41
theorem init3_41 : initialOK (boxAt 3 41) (cachedGrid 3 41) base3_41 = true ∧
    basicTree 3 41 base3_41 = true := by constructor <;> decide +kernel
theorem prep3_41 : Prepared 3 41 := Or.inr ⟨base3_41,init3_41⟩
def base3_42 : Nat := baseWord 3 42
theorem init3_42 : initialOK (boxAt 3 42) (cachedGrid 3 42) base3_42 = true ∧
    basicTree 3 42 base3_42 = true := by constructor <;> decide +kernel
theorem prep3_42 : Prepared 3 42 := Or.inr ⟨base3_42,init3_42⟩
def base3_43 : Nat := baseWord 3 43
theorem init3_43 : initialOK (boxAt 3 43) (cachedGrid 3 43) base3_43 = true ∧
    basicTree 3 43 base3_43 = true := by constructor <;> decide +kernel
theorem prep3_43 : Prepared 3 43 := Or.inr ⟨base3_43,init3_43⟩
def base3_44 : Nat := baseWord 3 44
theorem init3_44 : initialOK (boxAt 3 44) (cachedGrid 3 44) base3_44 = true ∧
    basicTree 3 44 base3_44 = true := by constructor <;> decide +kernel
theorem prep3_44 : Prepared 3 44 := Or.inr ⟨base3_44,init3_44⟩
def base3_45 : Nat := baseWord 3 45
theorem init3_45 : initialOK (boxAt 3 45) (cachedGrid 3 45) base3_45 = true ∧
    basicTree 3 45 base3_45 = true := by constructor <;> decide +kernel
theorem prep3_45 : Prepared 3 45 := Or.inr ⟨base3_45,init3_45⟩
def base3_46 : Nat := baseWord 3 46
theorem init3_46 : initialOK (boxAt 3 46) (cachedGrid 3 46) base3_46 = true ∧
    basicTree 3 46 base3_46 = true := by constructor <;> decide +kernel
theorem prep3_46 : Prepared 3 46 := Or.inr ⟨base3_46,init3_46⟩
def base3_47 : Nat := baseWord 3 47
theorem init3_47 : initialOK (boxAt 3 47) (cachedGrid 3 47) base3_47 = true ∧
    basicTree 3 47 base3_47 = true := by constructor <;> decide +kernel
theorem prep3_47 : Prepared 3 47 := Or.inr ⟨base3_47,init3_47⟩
def base3_48 : Nat := baseWord 3 48
theorem init3_48 : initialOK (boxAt 3 48) (cachedGrid 3 48) base3_48 = true ∧
    basicTree 3 48 base3_48 = true := by constructor <;> decide +kernel
theorem prep3_48 : Prepared 3 48 := Or.inr ⟨base3_48,init3_48⟩
def base3_49 : Nat := baseWord 3 49
theorem init3_49 : initialOK (boxAt 3 49) (cachedGrid 3 49) base3_49 = true ∧
    basicTree 3 49 base3_49 = true := by constructor <;> decide +kernel
theorem prep3_49 : Prepared 3 49 := Or.inr ⟨base3_49,init3_49⟩

theorem prep3 : ∀ j < 50, Prepared 3 j := by
  have h : Segment (Prepared 3) 0 50 :=
    ⟨prep3_0, prep3_1, prep3_2, prep3_3, prep3_4,
     prep3_5, prep3_6, prep3_7, prep3_8, prep3_9,
     prep3_10, prep3_11, prep3_12, prep3_13, prep3_14,
     prep3_15, prep3_16, prep3_17, prep3_18, prep3_19,
     prep3_20, prep3_21, prep3_22, prep3_23, prep3_24,
     prep3_25, prep3_26, prep3_27, prep3_28, prep3_29,
     prep3_30, prep3_31, prep3_32, prep3_33, prep3_34,
     prep3_35, prep3_36, prep3_37, prep3_38, prep3_39,
     prep3_40, prep3_41, prep3_42, prep3_43, prep3_44,
     prep3_45, prep3_46, prep3_47, prep3_48, prep3_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
