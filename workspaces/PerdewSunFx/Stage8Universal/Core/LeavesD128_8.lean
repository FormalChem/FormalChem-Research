import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_0 : Nat := baseWord 8 0
theorem init8_0 : initialOK (boxAt 8 0) (cachedGrid 8 0) base8_0 = true ∧
    basicTree 8 0 base8_0 = true := by constructor <;> decide +kernel
theorem prep8_0 : Prepared 8 0 := Or.inr ⟨base8_0,init8_0⟩
def base8_1 : Nat := baseWord 8 1
theorem init8_1 : initialOK (boxAt 8 1) (cachedGrid 8 1) base8_1 = true ∧
    basicTree 8 1 base8_1 = true := by constructor <;> decide +kernel
theorem prep8_1 : Prepared 8 1 := Or.inr ⟨base8_1,init8_1⟩
def base8_2 : Nat := baseWord 8 2
theorem init8_2 : initialOK (boxAt 8 2) (cachedGrid 8 2) base8_2 = true ∧
    basicTree 8 2 base8_2 = true := by constructor <;> decide +kernel
theorem prep8_2 : Prepared 8 2 := Or.inr ⟨base8_2,init8_2⟩
def base8_3 : Nat := baseWord 8 3
theorem init8_3 : initialOK (boxAt 8 3) (cachedGrid 8 3) base8_3 = true ∧
    basicTree 8 3 base8_3 = true := by constructor <;> decide +kernel
theorem prep8_3 : Prepared 8 3 := Or.inr ⟨base8_3,init8_3⟩
def base8_4 : Nat := baseWord 8 4
theorem init8_4 : initialOK (boxAt 8 4) (cachedGrid 8 4) base8_4 = true ∧
    basicTree 8 4 base8_4 = true := by constructor <;> decide +kernel
theorem prep8_4 : Prepared 8 4 := Or.inr ⟨base8_4,init8_4⟩
def base8_5 : Nat := baseWord 8 5
theorem init8_5 : initialOK (boxAt 8 5) (cachedGrid 8 5) base8_5 = true ∧
    basicTree 8 5 base8_5 = true := by constructor <;> decide +kernel
theorem prep8_5 : Prepared 8 5 := Or.inr ⟨base8_5,init8_5⟩
def base8_6 : Nat := baseWord 8 6
theorem init8_6 : initialOK (boxAt 8 6) (cachedGrid 8 6) base8_6 = true ∧
    basicTree 8 6 base8_6 = true := by constructor <;> decide +kernel
theorem prep8_6 : Prepared 8 6 := Or.inr ⟨base8_6,init8_6⟩
def base8_7 : Nat := baseWord 8 7
theorem init8_7 : initialOK (boxAt 8 7) (cachedGrid 8 7) base8_7 = true ∧
    basicTree 8 7 base8_7 = true := by constructor <;> decide +kernel
theorem prep8_7 : Prepared 8 7 := Or.inr ⟨base8_7,init8_7⟩
def base8_8 : Nat := baseWord 8 8
theorem init8_8 : initialOK (boxAt 8 8) (cachedGrid 8 8) base8_8 = true ∧
    basicTree 8 8 base8_8 = true := by constructor <;> decide +kernel
theorem prep8_8 : Prepared 8 8 := Or.inr ⟨base8_8,init8_8⟩
def base8_9 : Nat := baseWord 8 9
theorem init8_9 : initialOK (boxAt 8 9) (cachedGrid 8 9) base8_9 = true ∧
    basicTree 8 9 base8_9 = true := by constructor <;> decide +kernel
theorem prep8_9 : Prepared 8 9 := Or.inr ⟨base8_9,init8_9⟩
def base8_10 : Nat := baseWord 8 10
theorem init8_10 : initialOK (boxAt 8 10) (cachedGrid 8 10) base8_10 = true ∧
    basicTree 8 10 base8_10 = true := by constructor <;> decide +kernel
theorem prep8_10 : Prepared 8 10 := Or.inr ⟨base8_10,init8_10⟩
def base8_11 : Nat := baseWord 8 11
theorem init8_11 : initialOK (boxAt 8 11) (cachedGrid 8 11) base8_11 = true ∧
    basicTree 8 11 base8_11 = true := by constructor <;> decide +kernel
theorem prep8_11 : Prepared 8 11 := Or.inr ⟨base8_11,init8_11⟩
def base8_12 : Nat := baseWord 8 12
theorem init8_12 : initialOK (boxAt 8 12) (cachedGrid 8 12) base8_12 = true ∧
    basicTree 8 12 base8_12 = true := by constructor <;> decide +kernel
theorem prep8_12 : Prepared 8 12 := Or.inr ⟨base8_12,init8_12⟩
def base8_13 : Nat := baseWord 8 13
theorem init8_13 : initialOK (boxAt 8 13) (cachedGrid 8 13) base8_13 = true ∧
    basicTree 8 13 base8_13 = true := by constructor <;> decide +kernel
theorem prep8_13 : Prepared 8 13 := Or.inr ⟨base8_13,init8_13⟩
def base8_14 : Nat := baseWord 8 14
theorem init8_14 : initialOK (boxAt 8 14) (cachedGrid 8 14) base8_14 = true ∧
    basicTree 8 14 base8_14 = true := by constructor <;> decide +kernel
theorem prep8_14 : Prepared 8 14 := Or.inr ⟨base8_14,init8_14⟩
def base8_15 : Nat := baseWord 8 15
theorem init8_15 : initialOK (boxAt 8 15) (cachedGrid 8 15) base8_15 = true ∧
    basicTree 8 15 base8_15 = true := by constructor <;> decide +kernel
theorem prep8_15 : Prepared 8 15 := Or.inr ⟨base8_15,init8_15⟩
def base8_16 : Nat := baseWord 8 16
theorem init8_16 : initialOK (boxAt 8 16) (cachedGrid 8 16) base8_16 = true ∧
    basicTree 8 16 base8_16 = true := by constructor <;> decide +kernel
theorem prep8_16 : Prepared 8 16 := Or.inr ⟨base8_16,init8_16⟩
def base8_17 : Nat := baseWord 8 17
theorem init8_17 : initialOK (boxAt 8 17) (cachedGrid 8 17) base8_17 = true ∧
    basicTree 8 17 base8_17 = true := by constructor <;> decide +kernel
theorem prep8_17 : Prepared 8 17 := Or.inr ⟨base8_17,init8_17⟩
def base8_18 : Nat := baseWord 8 18
theorem init8_18 : initialOK (boxAt 8 18) (cachedGrid 8 18) base8_18 = true ∧
    basicTree 8 18 base8_18 = true := by constructor <;> decide +kernel
theorem prep8_18 : Prepared 8 18 := Or.inr ⟨base8_18,init8_18⟩
def base8_19 : Nat := baseWord 8 19
theorem init8_19 : initialOK (boxAt 8 19) (cachedGrid 8 19) base8_19 = true ∧
    basicTree 8 19 base8_19 = true := by constructor <;> decide +kernel
theorem prep8_19 : Prepared 8 19 := Or.inr ⟨base8_19,init8_19⟩
def base8_20 : Nat := baseWord 8 20
theorem init8_20 : initialOK (boxAt 8 20) (cachedGrid 8 20) base8_20 = true ∧
    basicTree 8 20 base8_20 = true := by constructor <;> decide +kernel
theorem prep8_20 : Prepared 8 20 := Or.inr ⟨base8_20,init8_20⟩
def base8_21 : Nat := baseWord 8 21
theorem init8_21 : initialOK (boxAt 8 21) (cachedGrid 8 21) base8_21 = true ∧
    basicTree 8 21 base8_21 = true := by constructor <;> decide +kernel
theorem prep8_21 : Prepared 8 21 := Or.inr ⟨base8_21,init8_21⟩
def base8_22 : Nat := baseWord 8 22
theorem init8_22 : initialOK (boxAt 8 22) (cachedGrid 8 22) base8_22 = true ∧
    basicTree 8 22 base8_22 = true := by constructor <;> decide +kernel
theorem prep8_22 : Prepared 8 22 := Or.inr ⟨base8_22,init8_22⟩
def base8_23 : Nat := baseWord 8 23
theorem init8_23 : initialOK (boxAt 8 23) (cachedGrid 8 23) base8_23 = true ∧
    basicTree 8 23 base8_23 = true := by constructor <;> decide +kernel
theorem prep8_23 : Prepared 8 23 := Or.inr ⟨base8_23,init8_23⟩
def base8_24 : Nat := baseWord 8 24
theorem init8_24 : initialOK (boxAt 8 24) (cachedGrid 8 24) base8_24 = true ∧
    basicTree 8 24 base8_24 = true := by constructor <;> decide +kernel
theorem prep8_24 : Prepared 8 24 := Or.inr ⟨base8_24,init8_24⟩
theorem prep8_25 : Prepared 8 25 := Or.inl (by decide +kernel)
theorem prep8_26 : Prepared 8 26 := Or.inl (by decide +kernel)
theorem prep8_27 : Prepared 8 27 := Or.inl (by decide +kernel)
theorem prep8_28 : Prepared 8 28 := Or.inl (by decide +kernel)
theorem prep8_29 : Prepared 8 29 := Or.inl (by decide +kernel)
theorem prep8_30 : Prepared 8 30 := Or.inl (by decide +kernel)
theorem prep8_31 : Prepared 8 31 := Or.inl (by decide +kernel)
theorem prep8_32 : Prepared 8 32 := Or.inl (by decide +kernel)
theorem prep8_33 : Prepared 8 33 := Or.inl (by decide +kernel)
theorem prep8_34 : Prepared 8 34 := Or.inl (by decide +kernel)
theorem prep8_35 : Prepared 8 35 := Or.inl (by decide +kernel)
theorem prep8_36 : Prepared 8 36 := Or.inl (by decide +kernel)
theorem prep8_37 : Prepared 8 37 := Or.inl (by decide +kernel)
theorem prep8_38 : Prepared 8 38 := Or.inl (by decide +kernel)
theorem prep8_39 : Prepared 8 39 := Or.inl (by decide +kernel)
theorem prep8_40 : Prepared 8 40 := Or.inl (by decide +kernel)
theorem prep8_41 : Prepared 8 41 := Or.inl (by decide +kernel)
theorem prep8_42 : Prepared 8 42 := Or.inl (by decide +kernel)
def base8_43 : Nat := baseWord 8 43
theorem init8_43 : initialOK (boxAt 8 43) (cachedGrid 8 43) base8_43 = true ∧
    basicTree 8 43 base8_43 = true := by constructor <;> decide +kernel
theorem prep8_43 : Prepared 8 43 := Or.inr ⟨base8_43,init8_43⟩
def base8_44 : Nat := baseWord 8 44
theorem init8_44 : initialOK (boxAt 8 44) (cachedGrid 8 44) base8_44 = true ∧
    basicTree 8 44 base8_44 = true := by constructor <;> decide +kernel
theorem prep8_44 : Prepared 8 44 := Or.inr ⟨base8_44,init8_44⟩
def base8_45 : Nat := baseWord 8 45
theorem init8_45 : initialOK (boxAt 8 45) (cachedGrid 8 45) base8_45 = true ∧
    basicTree 8 45 base8_45 = true := by constructor <;> decide +kernel
theorem prep8_45 : Prepared 8 45 := Or.inr ⟨base8_45,init8_45⟩
def base8_46 : Nat := baseWord 8 46
theorem init8_46 : initialOK (boxAt 8 46) (cachedGrid 8 46) base8_46 = true ∧
    basicTree 8 46 base8_46 = true := by constructor <;> decide +kernel
theorem prep8_46 : Prepared 8 46 := Or.inr ⟨base8_46,init8_46⟩
def base8_47 : Nat := baseWord 8 47
theorem init8_47 : initialOK (boxAt 8 47) (cachedGrid 8 47) base8_47 = true ∧
    basicTree 8 47 base8_47 = true := by constructor <;> decide +kernel
theorem prep8_47 : Prepared 8 47 := Or.inr ⟨base8_47,init8_47⟩
def base8_48 : Nat := baseWord 8 48
theorem init8_48 : initialOK (boxAt 8 48) (cachedGrid 8 48) base8_48 = true ∧
    basicTree 8 48 base8_48 = true := by constructor <;> decide +kernel
theorem prep8_48 : Prepared 8 48 := Or.inr ⟨base8_48,init8_48⟩
def base8_49 : Nat := baseWord 8 49
theorem init8_49 : initialOK (boxAt 8 49) (cachedGrid 8 49) base8_49 = true ∧
    basicTree 8 49 base8_49 = true := by constructor <;> decide +kernel
theorem prep8_49 : Prepared 8 49 := Or.inr ⟨base8_49,init8_49⟩

theorem prep8 : ∀ j < 50, Prepared 8 j := by
  have h : Segment (Prepared 8) 0 50 :=
    ⟨prep8_0, prep8_1, prep8_2, prep8_3, prep8_4,
     prep8_5, prep8_6, prep8_7, prep8_8, prep8_9,
     prep8_10, prep8_11, prep8_12, prep8_13, prep8_14,
     prep8_15, prep8_16, prep8_17, prep8_18, prep8_19,
     prep8_20, prep8_21, prep8_22, prep8_23, prep8_24,
     prep8_25, prep8_26, prep8_27, prep8_28, prep8_29,
     prep8_30, prep8_31, prep8_32, prep8_33, prep8_34,
     prep8_35, prep8_36, prep8_37, prep8_38, prep8_39,
     prep8_40, prep8_41, prep8_42, prep8_43, prep8_44,
     prep8_45, prep8_46, prep8_47, prep8_48, prep8_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
