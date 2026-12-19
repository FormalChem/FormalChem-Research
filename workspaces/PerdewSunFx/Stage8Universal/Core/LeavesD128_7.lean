import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base7_0 : Nat := baseWord 7 0
theorem init7_0 : initialOK (boxAt 7 0) (cachedGrid 7 0) base7_0 = true ∧
    basicTree 7 0 base7_0 = true := by constructor <;> decide +kernel
theorem prep7_0 : Prepared 7 0 := Or.inr ⟨base7_0,init7_0⟩
def base7_1 : Nat := baseWord 7 1
theorem init7_1 : initialOK (boxAt 7 1) (cachedGrid 7 1) base7_1 = true ∧
    basicTree 7 1 base7_1 = true := by constructor <;> decide +kernel
theorem prep7_1 : Prepared 7 1 := Or.inr ⟨base7_1,init7_1⟩
def base7_2 : Nat := baseWord 7 2
theorem init7_2 : initialOK (boxAt 7 2) (cachedGrid 7 2) base7_2 = true ∧
    basicTree 7 2 base7_2 = true := by constructor <;> decide +kernel
theorem prep7_2 : Prepared 7 2 := Or.inr ⟨base7_2,init7_2⟩
def base7_3 : Nat := baseWord 7 3
theorem init7_3 : initialOK (boxAt 7 3) (cachedGrid 7 3) base7_3 = true ∧
    basicTree 7 3 base7_3 = true := by constructor <;> decide +kernel
theorem prep7_3 : Prepared 7 3 := Or.inr ⟨base7_3,init7_3⟩
def base7_4 : Nat := baseWord 7 4
theorem init7_4 : initialOK (boxAt 7 4) (cachedGrid 7 4) base7_4 = true ∧
    basicTree 7 4 base7_4 = true := by constructor <;> decide +kernel
theorem prep7_4 : Prepared 7 4 := Or.inr ⟨base7_4,init7_4⟩
def base7_5 : Nat := baseWord 7 5
theorem init7_5 : initialOK (boxAt 7 5) (cachedGrid 7 5) base7_5 = true ∧
    basicTree 7 5 base7_5 = true := by constructor <;> decide +kernel
theorem prep7_5 : Prepared 7 5 := Or.inr ⟨base7_5,init7_5⟩
def base7_6 : Nat := baseWord 7 6
theorem init7_6 : initialOK (boxAt 7 6) (cachedGrid 7 6) base7_6 = true ∧
    basicTree 7 6 base7_6 = true := by constructor <;> decide +kernel
theorem prep7_6 : Prepared 7 6 := Or.inr ⟨base7_6,init7_6⟩
def base7_7 : Nat := baseWord 7 7
theorem init7_7 : initialOK (boxAt 7 7) (cachedGrid 7 7) base7_7 = true ∧
    basicTree 7 7 base7_7 = true := by constructor <;> decide +kernel
theorem prep7_7 : Prepared 7 7 := Or.inr ⟨base7_7,init7_7⟩
def base7_8 : Nat := baseWord 7 8
theorem init7_8 : initialOK (boxAt 7 8) (cachedGrid 7 8) base7_8 = true ∧
    basicTree 7 8 base7_8 = true := by constructor <;> decide +kernel
theorem prep7_8 : Prepared 7 8 := Or.inr ⟨base7_8,init7_8⟩
def base7_9 : Nat := baseWord 7 9
theorem init7_9 : initialOK (boxAt 7 9) (cachedGrid 7 9) base7_9 = true ∧
    basicTree 7 9 base7_9 = true := by constructor <;> decide +kernel
theorem prep7_9 : Prepared 7 9 := Or.inr ⟨base7_9,init7_9⟩
def base7_10 : Nat := baseWord 7 10
theorem init7_10 : initialOK (boxAt 7 10) (cachedGrid 7 10) base7_10 = true ∧
    basicTree 7 10 base7_10 = true := by constructor <;> decide +kernel
theorem prep7_10 : Prepared 7 10 := Or.inr ⟨base7_10,init7_10⟩
def base7_11 : Nat := baseWord 7 11
theorem init7_11 : initialOK (boxAt 7 11) (cachedGrid 7 11) base7_11 = true ∧
    basicTree 7 11 base7_11 = true := by constructor <;> decide +kernel
theorem prep7_11 : Prepared 7 11 := Or.inr ⟨base7_11,init7_11⟩
def base7_12 : Nat := baseWord 7 12
theorem init7_12 : initialOK (boxAt 7 12) (cachedGrid 7 12) base7_12 = true ∧
    basicTree 7 12 base7_12 = true := by constructor <;> decide +kernel
theorem prep7_12 : Prepared 7 12 := Or.inr ⟨base7_12,init7_12⟩
def base7_13 : Nat := baseWord 7 13
theorem init7_13 : initialOK (boxAt 7 13) (cachedGrid 7 13) base7_13 = true ∧
    basicTree 7 13 base7_13 = true := by constructor <;> decide +kernel
theorem prep7_13 : Prepared 7 13 := Or.inr ⟨base7_13,init7_13⟩
def base7_14 : Nat := baseWord 7 14
theorem init7_14 : initialOK (boxAt 7 14) (cachedGrid 7 14) base7_14 = true ∧
    basicTree 7 14 base7_14 = true := by constructor <;> decide +kernel
theorem prep7_14 : Prepared 7 14 := Or.inr ⟨base7_14,init7_14⟩
def base7_15 : Nat := baseWord 7 15
theorem init7_15 : initialOK (boxAt 7 15) (cachedGrid 7 15) base7_15 = true ∧
    basicTree 7 15 base7_15 = true := by constructor <;> decide +kernel
theorem prep7_15 : Prepared 7 15 := Or.inr ⟨base7_15,init7_15⟩
def base7_16 : Nat := baseWord 7 16
theorem init7_16 : initialOK (boxAt 7 16) (cachedGrid 7 16) base7_16 = true ∧
    basicTree 7 16 base7_16 = true := by constructor <;> decide +kernel
theorem prep7_16 : Prepared 7 16 := Or.inr ⟨base7_16,init7_16⟩
def base7_17 : Nat := baseWord 7 17
theorem init7_17 : initialOK (boxAt 7 17) (cachedGrid 7 17) base7_17 = true ∧
    basicTree 7 17 base7_17 = true := by constructor <;> decide +kernel
theorem prep7_17 : Prepared 7 17 := Or.inr ⟨base7_17,init7_17⟩
def base7_18 : Nat := baseWord 7 18
theorem init7_18 : initialOK (boxAt 7 18) (cachedGrid 7 18) base7_18 = true ∧
    basicTree 7 18 base7_18 = true := by constructor <;> decide +kernel
theorem prep7_18 : Prepared 7 18 := Or.inr ⟨base7_18,init7_18⟩
def base7_19 : Nat := baseWord 7 19
theorem init7_19 : initialOK (boxAt 7 19) (cachedGrid 7 19) base7_19 = true ∧
    basicTree 7 19 base7_19 = true := by constructor <;> decide +kernel
theorem prep7_19 : Prepared 7 19 := Or.inr ⟨base7_19,init7_19⟩
def base7_20 : Nat := baseWord 7 20
theorem init7_20 : initialOK (boxAt 7 20) (cachedGrid 7 20) base7_20 = true ∧
    basicTree 7 20 base7_20 = true := by constructor <;> decide +kernel
theorem prep7_20 : Prepared 7 20 := Or.inr ⟨base7_20,init7_20⟩
def base7_21 : Nat := baseWord 7 21
theorem init7_21 : initialOK (boxAt 7 21) (cachedGrid 7 21) base7_21 = true ∧
    basicTree 7 21 base7_21 = true := by constructor <;> decide +kernel
theorem prep7_21 : Prepared 7 21 := Or.inr ⟨base7_21,init7_21⟩
def base7_22 : Nat := baseWord 7 22
theorem init7_22 : initialOK (boxAt 7 22) (cachedGrid 7 22) base7_22 = true ∧
    basicTree 7 22 base7_22 = true := by constructor <;> decide +kernel
theorem prep7_22 : Prepared 7 22 := Or.inr ⟨base7_22,init7_22⟩
def base7_23 : Nat := baseWord 7 23
theorem init7_23 : initialOK (boxAt 7 23) (cachedGrid 7 23) base7_23 = true ∧
    basicTree 7 23 base7_23 = true := by constructor <;> decide +kernel
theorem prep7_23 : Prepared 7 23 := Or.inr ⟨base7_23,init7_23⟩
def base7_24 : Nat := baseWord 7 24
theorem init7_24 : initialOK (boxAt 7 24) (cachedGrid 7 24) base7_24 = true ∧
    basicTree 7 24 base7_24 = true := by constructor <;> decide +kernel
theorem prep7_24 : Prepared 7 24 := Or.inr ⟨base7_24,init7_24⟩
theorem prep7_25 : Prepared 7 25 := Or.inl (by decide +kernel)
theorem prep7_26 : Prepared 7 26 := Or.inl (by decide +kernel)
theorem prep7_27 : Prepared 7 27 := Or.inl (by decide +kernel)
theorem prep7_28 : Prepared 7 28 := Or.inl (by decide +kernel)
theorem prep7_29 : Prepared 7 29 := Or.inl (by decide +kernel)
theorem prep7_30 : Prepared 7 30 := Or.inl (by decide +kernel)
theorem prep7_31 : Prepared 7 31 := Or.inl (by decide +kernel)
theorem prep7_32 : Prepared 7 32 := Or.inl (by decide +kernel)
theorem prep7_33 : Prepared 7 33 := Or.inl (by decide +kernel)
theorem prep7_34 : Prepared 7 34 := Or.inl (by decide +kernel)
theorem prep7_35 : Prepared 7 35 := Or.inl (by decide +kernel)
theorem prep7_36 : Prepared 7 36 := Or.inl (by decide +kernel)
theorem prep7_37 : Prepared 7 37 := Or.inl (by decide +kernel)
theorem prep7_38 : Prepared 7 38 := Or.inl (by decide +kernel)
theorem prep7_39 : Prepared 7 39 := Or.inl (by decide +kernel)
theorem prep7_40 : Prepared 7 40 := Or.inl (by decide +kernel)
theorem prep7_41 : Prepared 7 41 := Or.inl (by decide +kernel)
def base7_42 : Nat := baseWord 7 42
theorem init7_42 : initialOK (boxAt 7 42) (cachedGrid 7 42) base7_42 = true ∧
    basicTree 7 42 base7_42 = true := by constructor <;> decide +kernel
theorem prep7_42 : Prepared 7 42 := Or.inr ⟨base7_42,init7_42⟩
def base7_43 : Nat := baseWord 7 43
theorem init7_43 : initialOK (boxAt 7 43) (cachedGrid 7 43) base7_43 = true ∧
    basicTree 7 43 base7_43 = true := by constructor <;> decide +kernel
theorem prep7_43 : Prepared 7 43 := Or.inr ⟨base7_43,init7_43⟩
def base7_44 : Nat := baseWord 7 44
theorem init7_44 : initialOK (boxAt 7 44) (cachedGrid 7 44) base7_44 = true ∧
    basicTree 7 44 base7_44 = true := by constructor <;> decide +kernel
theorem prep7_44 : Prepared 7 44 := Or.inr ⟨base7_44,init7_44⟩
def base7_45 : Nat := baseWord 7 45
theorem init7_45 : initialOK (boxAt 7 45) (cachedGrid 7 45) base7_45 = true ∧
    basicTree 7 45 base7_45 = true := by constructor <;> decide +kernel
theorem prep7_45 : Prepared 7 45 := Or.inr ⟨base7_45,init7_45⟩
def base7_46 : Nat := baseWord 7 46
theorem init7_46 : initialOK (boxAt 7 46) (cachedGrid 7 46) base7_46 = true ∧
    basicTree 7 46 base7_46 = true := by constructor <;> decide +kernel
theorem prep7_46 : Prepared 7 46 := Or.inr ⟨base7_46,init7_46⟩
def base7_47 : Nat := baseWord 7 47
theorem init7_47 : initialOK (boxAt 7 47) (cachedGrid 7 47) base7_47 = true ∧
    basicTree 7 47 base7_47 = true := by constructor <;> decide +kernel
theorem prep7_47 : Prepared 7 47 := Or.inr ⟨base7_47,init7_47⟩
def base7_48 : Nat := baseWord 7 48
theorem init7_48 : initialOK (boxAt 7 48) (cachedGrid 7 48) base7_48 = true ∧
    basicTree 7 48 base7_48 = true := by constructor <;> decide +kernel
theorem prep7_48 : Prepared 7 48 := Or.inr ⟨base7_48,init7_48⟩
def base7_49 : Nat := baseWord 7 49
theorem init7_49 : initialOK (boxAt 7 49) (cachedGrid 7 49) base7_49 = true ∧
    basicTree 7 49 base7_49 = true := by constructor <;> decide +kernel
theorem prep7_49 : Prepared 7 49 := Or.inr ⟨base7_49,init7_49⟩

theorem prep7 : ∀ j < 50, Prepared 7 j := by
  have h : Segment (Prepared 7) 0 50 :=
    ⟨prep7_0, prep7_1, prep7_2, prep7_3, prep7_4,
     prep7_5, prep7_6, prep7_7, prep7_8, prep7_9,
     prep7_10, prep7_11, prep7_12, prep7_13, prep7_14,
     prep7_15, prep7_16, prep7_17, prep7_18, prep7_19,
     prep7_20, prep7_21, prep7_22, prep7_23, prep7_24,
     prep7_25, prep7_26, prep7_27, prep7_28, prep7_29,
     prep7_30, prep7_31, prep7_32, prep7_33, prep7_34,
     prep7_35, prep7_36, prep7_37, prep7_38, prep7_39,
     prep7_40, prep7_41, prep7_42, prep7_43, prep7_44,
     prep7_45, prep7_46, prep7_47, prep7_48, prep7_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
