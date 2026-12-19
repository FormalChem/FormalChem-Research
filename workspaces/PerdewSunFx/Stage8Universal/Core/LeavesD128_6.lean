import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_0 : Nat := baseWord 6 0
theorem init6_0 : initialOK (boxAt 6 0) (cachedGrid 6 0) base6_0 = true ∧
    basicTree 6 0 base6_0 = true := by constructor <;> decide +kernel
theorem prep6_0 : Prepared 6 0 := Or.inr ⟨base6_0,init6_0⟩
def base6_1 : Nat := baseWord 6 1
theorem init6_1 : initialOK (boxAt 6 1) (cachedGrid 6 1) base6_1 = true ∧
    basicTree 6 1 base6_1 = true := by constructor <;> decide +kernel
theorem prep6_1 : Prepared 6 1 := Or.inr ⟨base6_1,init6_1⟩
def base6_2 : Nat := baseWord 6 2
theorem init6_2 : initialOK (boxAt 6 2) (cachedGrid 6 2) base6_2 = true ∧
    basicTree 6 2 base6_2 = true := by constructor <;> decide +kernel
theorem prep6_2 : Prepared 6 2 := Or.inr ⟨base6_2,init6_2⟩
def base6_3 : Nat := baseWord 6 3
theorem init6_3 : initialOK (boxAt 6 3) (cachedGrid 6 3) base6_3 = true ∧
    basicTree 6 3 base6_3 = true := by constructor <;> decide +kernel
theorem prep6_3 : Prepared 6 3 := Or.inr ⟨base6_3,init6_3⟩
def base6_4 : Nat := baseWord 6 4
theorem init6_4 : initialOK (boxAt 6 4) (cachedGrid 6 4) base6_4 = true ∧
    basicTree 6 4 base6_4 = true := by constructor <;> decide +kernel
theorem prep6_4 : Prepared 6 4 := Or.inr ⟨base6_4,init6_4⟩
def base6_5 : Nat := baseWord 6 5
theorem init6_5 : initialOK (boxAt 6 5) (cachedGrid 6 5) base6_5 = true ∧
    basicTree 6 5 base6_5 = true := by constructor <;> decide +kernel
theorem prep6_5 : Prepared 6 5 := Or.inr ⟨base6_5,init6_5⟩
def base6_6 : Nat := baseWord 6 6
theorem init6_6 : initialOK (boxAt 6 6) (cachedGrid 6 6) base6_6 = true ∧
    basicTree 6 6 base6_6 = true := by constructor <;> decide +kernel
theorem prep6_6 : Prepared 6 6 := Or.inr ⟨base6_6,init6_6⟩
def base6_7 : Nat := baseWord 6 7
theorem init6_7 : initialOK (boxAt 6 7) (cachedGrid 6 7) base6_7 = true ∧
    basicTree 6 7 base6_7 = true := by constructor <;> decide +kernel
theorem prep6_7 : Prepared 6 7 := Or.inr ⟨base6_7,init6_7⟩
def base6_8 : Nat := baseWord 6 8
theorem init6_8 : initialOK (boxAt 6 8) (cachedGrid 6 8) base6_8 = true ∧
    basicTree 6 8 base6_8 = true := by constructor <;> decide +kernel
theorem prep6_8 : Prepared 6 8 := Or.inr ⟨base6_8,init6_8⟩
def base6_9 : Nat := baseWord 6 9
theorem init6_9 : initialOK (boxAt 6 9) (cachedGrid 6 9) base6_9 = true ∧
    basicTree 6 9 base6_9 = true := by constructor <;> decide +kernel
theorem prep6_9 : Prepared 6 9 := Or.inr ⟨base6_9,init6_9⟩
def base6_10 : Nat := baseWord 6 10
theorem init6_10 : initialOK (boxAt 6 10) (cachedGrid 6 10) base6_10 = true ∧
    basicTree 6 10 base6_10 = true := by constructor <;> decide +kernel
theorem prep6_10 : Prepared 6 10 := Or.inr ⟨base6_10,init6_10⟩
def base6_11 : Nat := baseWord 6 11
theorem init6_11 : initialOK (boxAt 6 11) (cachedGrid 6 11) base6_11 = true ∧
    basicTree 6 11 base6_11 = true := by constructor <;> decide +kernel
theorem prep6_11 : Prepared 6 11 := Or.inr ⟨base6_11,init6_11⟩
def base6_12 : Nat := baseWord 6 12
theorem init6_12 : initialOK (boxAt 6 12) (cachedGrid 6 12) base6_12 = true ∧
    basicTree 6 12 base6_12 = true := by constructor <;> decide +kernel
theorem prep6_12 : Prepared 6 12 := Or.inr ⟨base6_12,init6_12⟩
def base6_13 : Nat := baseWord 6 13
theorem init6_13 : initialOK (boxAt 6 13) (cachedGrid 6 13) base6_13 = true ∧
    basicTree 6 13 base6_13 = true := by constructor <;> decide +kernel
theorem prep6_13 : Prepared 6 13 := Or.inr ⟨base6_13,init6_13⟩
def base6_14 : Nat := baseWord 6 14
theorem init6_14 : initialOK (boxAt 6 14) (cachedGrid 6 14) base6_14 = true ∧
    basicTree 6 14 base6_14 = true := by constructor <;> decide +kernel
theorem prep6_14 : Prepared 6 14 := Or.inr ⟨base6_14,init6_14⟩
def base6_15 : Nat := baseWord 6 15
theorem init6_15 : initialOK (boxAt 6 15) (cachedGrid 6 15) base6_15 = true ∧
    basicTree 6 15 base6_15 = true := by constructor <;> decide +kernel
theorem prep6_15 : Prepared 6 15 := Or.inr ⟨base6_15,init6_15⟩
def base6_16 : Nat := baseWord 6 16
theorem init6_16 : initialOK (boxAt 6 16) (cachedGrid 6 16) base6_16 = true ∧
    basicTree 6 16 base6_16 = true := by constructor <;> decide +kernel
theorem prep6_16 : Prepared 6 16 := Or.inr ⟨base6_16,init6_16⟩
def base6_17 : Nat := baseWord 6 17
theorem init6_17 : initialOK (boxAt 6 17) (cachedGrid 6 17) base6_17 = true ∧
    basicTree 6 17 base6_17 = true := by constructor <;> decide +kernel
theorem prep6_17 : Prepared 6 17 := Or.inr ⟨base6_17,init6_17⟩
def base6_18 : Nat := baseWord 6 18
theorem init6_18 : initialOK (boxAt 6 18) (cachedGrid 6 18) base6_18 = true ∧
    basicTree 6 18 base6_18 = true := by constructor <;> decide +kernel
theorem prep6_18 : Prepared 6 18 := Or.inr ⟨base6_18,init6_18⟩
def base6_19 : Nat := baseWord 6 19
theorem init6_19 : initialOK (boxAt 6 19) (cachedGrid 6 19) base6_19 = true ∧
    basicTree 6 19 base6_19 = true := by constructor <;> decide +kernel
theorem prep6_19 : Prepared 6 19 := Or.inr ⟨base6_19,init6_19⟩
def base6_20 : Nat := baseWord 6 20
theorem init6_20 : initialOK (boxAt 6 20) (cachedGrid 6 20) base6_20 = true ∧
    basicTree 6 20 base6_20 = true := by constructor <;> decide +kernel
theorem prep6_20 : Prepared 6 20 := Or.inr ⟨base6_20,init6_20⟩
def base6_21 : Nat := baseWord 6 21
theorem init6_21 : initialOK (boxAt 6 21) (cachedGrid 6 21) base6_21 = true ∧
    basicTree 6 21 base6_21 = true := by constructor <;> decide +kernel
theorem prep6_21 : Prepared 6 21 := Or.inr ⟨base6_21,init6_21⟩
def base6_22 : Nat := baseWord 6 22
theorem init6_22 : initialOK (boxAt 6 22) (cachedGrid 6 22) base6_22 = true ∧
    basicTree 6 22 base6_22 = true := by constructor <;> decide +kernel
theorem prep6_22 : Prepared 6 22 := Or.inr ⟨base6_22,init6_22⟩
def base6_23 : Nat := baseWord 6 23
theorem init6_23 : initialOK (boxAt 6 23) (cachedGrid 6 23) base6_23 = true ∧
    basicTree 6 23 base6_23 = true := by constructor <;> decide +kernel
theorem prep6_23 : Prepared 6 23 := Or.inr ⟨base6_23,init6_23⟩
def base6_24 : Nat := baseWord 6 24
theorem init6_24 : initialOK (boxAt 6 24) (cachedGrid 6 24) base6_24 = true ∧
    basicTree 6 24 base6_24 = true := by constructor <;> decide +kernel
theorem prep6_24 : Prepared 6 24 := Or.inr ⟨base6_24,init6_24⟩
theorem prep6_25 : Prepared 6 25 := Or.inl (by decide +kernel)
theorem prep6_26 : Prepared 6 26 := Or.inl (by decide +kernel)
theorem prep6_27 : Prepared 6 27 := Or.inl (by decide +kernel)
theorem prep6_28 : Prepared 6 28 := Or.inl (by decide +kernel)
theorem prep6_29 : Prepared 6 29 := Or.inl (by decide +kernel)
theorem prep6_30 : Prepared 6 30 := Or.inl (by decide +kernel)
theorem prep6_31 : Prepared 6 31 := Or.inl (by decide +kernel)
theorem prep6_32 : Prepared 6 32 := Or.inl (by decide +kernel)
theorem prep6_33 : Prepared 6 33 := Or.inl (by decide +kernel)
theorem prep6_34 : Prepared 6 34 := Or.inl (by decide +kernel)
theorem prep6_35 : Prepared 6 35 := Or.inl (by decide +kernel)
theorem prep6_36 : Prepared 6 36 := Or.inl (by decide +kernel)
theorem prep6_37 : Prepared 6 37 := Or.inl (by decide +kernel)
theorem prep6_38 : Prepared 6 38 := Or.inl (by decide +kernel)
theorem prep6_39 : Prepared 6 39 := Or.inl (by decide +kernel)
theorem prep6_40 : Prepared 6 40 := Or.inl (by decide +kernel)
def base6_41 : Nat := baseWord 6 41
theorem init6_41 : initialOK (boxAt 6 41) (cachedGrid 6 41) base6_41 = true ∧
    basicTree 6 41 base6_41 = true := by constructor <;> decide +kernel
theorem prep6_41 : Prepared 6 41 := Or.inr ⟨base6_41,init6_41⟩
def base6_42 : Nat := baseWord 6 42
theorem init6_42 : initialOK (boxAt 6 42) (cachedGrid 6 42) base6_42 = true ∧
    basicTree 6 42 base6_42 = true := by constructor <;> decide +kernel
theorem prep6_42 : Prepared 6 42 := Or.inr ⟨base6_42,init6_42⟩
def base6_43 : Nat := baseWord 6 43
theorem init6_43 : initialOK (boxAt 6 43) (cachedGrid 6 43) base6_43 = true ∧
    basicTree 6 43 base6_43 = true := by constructor <;> decide +kernel
theorem prep6_43 : Prepared 6 43 := Or.inr ⟨base6_43,init6_43⟩
def base6_44 : Nat := baseWord 6 44
theorem init6_44 : initialOK (boxAt 6 44) (cachedGrid 6 44) base6_44 = true ∧
    basicTree 6 44 base6_44 = true := by constructor <;> decide +kernel
theorem prep6_44 : Prepared 6 44 := Or.inr ⟨base6_44,init6_44⟩
def base6_45 : Nat := baseWord 6 45
theorem init6_45 : initialOK (boxAt 6 45) (cachedGrid 6 45) base6_45 = true ∧
    basicTree 6 45 base6_45 = true := by constructor <;> decide +kernel
theorem prep6_45 : Prepared 6 45 := Or.inr ⟨base6_45,init6_45⟩
def base6_46 : Nat := baseWord 6 46
theorem init6_46 : initialOK (boxAt 6 46) (cachedGrid 6 46) base6_46 = true ∧
    basicTree 6 46 base6_46 = true := by constructor <;> decide +kernel
theorem prep6_46 : Prepared 6 46 := Or.inr ⟨base6_46,init6_46⟩
def base6_47 : Nat := baseWord 6 47
theorem init6_47 : initialOK (boxAt 6 47) (cachedGrid 6 47) base6_47 = true ∧
    basicTree 6 47 base6_47 = true := by constructor <;> decide +kernel
theorem prep6_47 : Prepared 6 47 := Or.inr ⟨base6_47,init6_47⟩
def base6_48 : Nat := baseWord 6 48
theorem init6_48 : initialOK (boxAt 6 48) (cachedGrid 6 48) base6_48 = true ∧
    basicTree 6 48 base6_48 = true := by constructor <;> decide +kernel
theorem prep6_48 : Prepared 6 48 := Or.inr ⟨base6_48,init6_48⟩
def base6_49 : Nat := baseWord 6 49
theorem init6_49 : initialOK (boxAt 6 49) (cachedGrid 6 49) base6_49 = true ∧
    basicTree 6 49 base6_49 = true := by constructor <;> decide +kernel
theorem prep6_49 : Prepared 6 49 := Or.inr ⟨base6_49,init6_49⟩

theorem prep6 : ∀ j < 50, Prepared 6 j := by
  have h : Segment (Prepared 6) 0 50 :=
    ⟨prep6_0, prep6_1, prep6_2, prep6_3, prep6_4,
     prep6_5, prep6_6, prep6_7, prep6_8, prep6_9,
     prep6_10, prep6_11, prep6_12, prep6_13, prep6_14,
     prep6_15, prep6_16, prep6_17, prep6_18, prep6_19,
     prep6_20, prep6_21, prep6_22, prep6_23, prep6_24,
     prep6_25, prep6_26, prep6_27, prep6_28, prep6_29,
     prep6_30, prep6_31, prep6_32, prep6_33, prep6_34,
     prep6_35, prep6_36, prep6_37, prep6_38, prep6_39,
     prep6_40, prep6_41, prep6_42, prep6_43, prep6_44,
     prep6_45, prep6_46, prep6_47, prep6_48, prep6_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
