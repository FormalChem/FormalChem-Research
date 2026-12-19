import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_0 : Nat := baseWord 10 0
theorem init10_0 : initialOK (boxAt 10 0) (cachedGrid 10 0) base10_0 = true ∧
    basicTree 10 0 base10_0 = true := by constructor <;> decide +kernel
theorem prep10_0 : Prepared 10 0 := Or.inr ⟨base10_0,init10_0⟩
def base10_1 : Nat := baseWord 10 1
theorem init10_1 : initialOK (boxAt 10 1) (cachedGrid 10 1) base10_1 = true ∧
    basicTree 10 1 base10_1 = true := by constructor <;> decide +kernel
theorem prep10_1 : Prepared 10 1 := Or.inr ⟨base10_1,init10_1⟩
def base10_2 : Nat := baseWord 10 2
theorem init10_2 : initialOK (boxAt 10 2) (cachedGrid 10 2) base10_2 = true ∧
    basicTree 10 2 base10_2 = true := by constructor <;> decide +kernel
theorem prep10_2 : Prepared 10 2 := Or.inr ⟨base10_2,init10_2⟩
def base10_3 : Nat := baseWord 10 3
theorem init10_3 : initialOK (boxAt 10 3) (cachedGrid 10 3) base10_3 = true ∧
    basicTree 10 3 base10_3 = true := by constructor <;> decide +kernel
theorem prep10_3 : Prepared 10 3 := Or.inr ⟨base10_3,init10_3⟩
def base10_4 : Nat := baseWord 10 4
theorem init10_4 : initialOK (boxAt 10 4) (cachedGrid 10 4) base10_4 = true ∧
    basicTree 10 4 base10_4 = true := by constructor <;> decide +kernel
theorem prep10_4 : Prepared 10 4 := Or.inr ⟨base10_4,init10_4⟩
def base10_5 : Nat := baseWord 10 5
theorem init10_5 : initialOK (boxAt 10 5) (cachedGrid 10 5) base10_5 = true ∧
    basicTree 10 5 base10_5 = true := by constructor <;> decide +kernel
theorem prep10_5 : Prepared 10 5 := Or.inr ⟨base10_5,init10_5⟩
def base10_6 : Nat := baseWord 10 6
theorem init10_6 : initialOK (boxAt 10 6) (cachedGrid 10 6) base10_6 = true ∧
    basicTree 10 6 base10_6 = true := by constructor <;> decide +kernel
theorem prep10_6 : Prepared 10 6 := Or.inr ⟨base10_6,init10_6⟩
def base10_7 : Nat := baseWord 10 7
theorem init10_7 : initialOK (boxAt 10 7) (cachedGrid 10 7) base10_7 = true ∧
    basicTree 10 7 base10_7 = true := by constructor <;> decide +kernel
theorem prep10_7 : Prepared 10 7 := Or.inr ⟨base10_7,init10_7⟩
def base10_8 : Nat := baseWord 10 8
theorem init10_8 : initialOK (boxAt 10 8) (cachedGrid 10 8) base10_8 = true ∧
    basicTree 10 8 base10_8 = true := by constructor <;> decide +kernel
theorem prep10_8 : Prepared 10 8 := Or.inr ⟨base10_8,init10_8⟩
def base10_9 : Nat := baseWord 10 9
theorem init10_9 : initialOK (boxAt 10 9) (cachedGrid 10 9) base10_9 = true ∧
    basicTree 10 9 base10_9 = true := by constructor <;> decide +kernel
theorem prep10_9 : Prepared 10 9 := Or.inr ⟨base10_9,init10_9⟩
def base10_10 : Nat := baseWord 10 10
theorem init10_10 : initialOK (boxAt 10 10) (cachedGrid 10 10) base10_10 = true ∧
    basicTree 10 10 base10_10 = true := by constructor <;> decide +kernel
theorem prep10_10 : Prepared 10 10 := Or.inr ⟨base10_10,init10_10⟩
def base10_11 : Nat := baseWord 10 11
theorem init10_11 : initialOK (boxAt 10 11) (cachedGrid 10 11) base10_11 = true ∧
    basicTree 10 11 base10_11 = true := by constructor <;> decide +kernel
theorem prep10_11 : Prepared 10 11 := Or.inr ⟨base10_11,init10_11⟩
def base10_12 : Nat := baseWord 10 12
theorem init10_12 : initialOK (boxAt 10 12) (cachedGrid 10 12) base10_12 = true ∧
    basicTree 10 12 base10_12 = true := by constructor <;> decide +kernel
theorem prep10_12 : Prepared 10 12 := Or.inr ⟨base10_12,init10_12⟩
def base10_13 : Nat := baseWord 10 13
theorem init10_13 : initialOK (boxAt 10 13) (cachedGrid 10 13) base10_13 = true ∧
    basicTree 10 13 base10_13 = true := by constructor <;> decide +kernel
theorem prep10_13 : Prepared 10 13 := Or.inr ⟨base10_13,init10_13⟩
def base10_14 : Nat := baseWord 10 14
theorem init10_14 : initialOK (boxAt 10 14) (cachedGrid 10 14) base10_14 = true ∧
    basicTree 10 14 base10_14 = true := by constructor <;> decide +kernel
theorem prep10_14 : Prepared 10 14 := Or.inr ⟨base10_14,init10_14⟩
def base10_15 : Nat := baseWord 10 15
theorem init10_15 : initialOK (boxAt 10 15) (cachedGrid 10 15) base10_15 = true ∧
    basicTree 10 15 base10_15 = true := by constructor <;> decide +kernel
theorem prep10_15 : Prepared 10 15 := Or.inr ⟨base10_15,init10_15⟩
def base10_16 : Nat := baseWord 10 16
theorem init10_16 : initialOK (boxAt 10 16) (cachedGrid 10 16) base10_16 = true ∧
    basicTree 10 16 base10_16 = true := by constructor <;> decide +kernel
theorem prep10_16 : Prepared 10 16 := Or.inr ⟨base10_16,init10_16⟩
def base10_17 : Nat := baseWord 10 17
theorem init10_17 : initialOK (boxAt 10 17) (cachedGrid 10 17) base10_17 = true ∧
    basicTree 10 17 base10_17 = true := by constructor <;> decide +kernel
theorem prep10_17 : Prepared 10 17 := Or.inr ⟨base10_17,init10_17⟩
def base10_18 : Nat := baseWord 10 18
theorem init10_18 : initialOK (boxAt 10 18) (cachedGrid 10 18) base10_18 = true ∧
    basicTree 10 18 base10_18 = true := by constructor <;> decide +kernel
theorem prep10_18 : Prepared 10 18 := Or.inr ⟨base10_18,init10_18⟩
def base10_19 : Nat := baseWord 10 19
theorem init10_19 : initialOK (boxAt 10 19) (cachedGrid 10 19) base10_19 = true ∧
    basicTree 10 19 base10_19 = true := by constructor <;> decide +kernel
theorem prep10_19 : Prepared 10 19 := Or.inr ⟨base10_19,init10_19⟩
def base10_20 : Nat := baseWord 10 20
theorem init10_20 : initialOK (boxAt 10 20) (cachedGrid 10 20) base10_20 = true ∧
    basicTree 10 20 base10_20 = true := by constructor <;> decide +kernel
theorem prep10_20 : Prepared 10 20 := Or.inr ⟨base10_20,init10_20⟩
def base10_21 : Nat := baseWord 10 21
theorem init10_21 : initialOK (boxAt 10 21) (cachedGrid 10 21) base10_21 = true ∧
    basicTree 10 21 base10_21 = true := by constructor <;> decide +kernel
theorem prep10_21 : Prepared 10 21 := Or.inr ⟨base10_21,init10_21⟩
def base10_22 : Nat := baseWord 10 22
theorem init10_22 : initialOK (boxAt 10 22) (cachedGrid 10 22) base10_22 = true ∧
    basicTree 10 22 base10_22 = true := by constructor <;> decide +kernel
theorem prep10_22 : Prepared 10 22 := Or.inr ⟨base10_22,init10_22⟩
def base10_23 : Nat := baseWord 10 23
theorem init10_23 : initialOK (boxAt 10 23) (cachedGrid 10 23) base10_23 = true ∧
    basicTree 10 23 base10_23 = true := by constructor <;> decide +kernel
theorem prep10_23 : Prepared 10 23 := Or.inr ⟨base10_23,init10_23⟩
def base10_24 : Nat := baseWord 10 24
theorem init10_24 : initialOK (boxAt 10 24) (cachedGrid 10 24) base10_24 = true ∧
    basicTree 10 24 base10_24 = true := by constructor <;> decide +kernel
theorem prep10_24 : Prepared 10 24 := Or.inr ⟨base10_24,init10_24⟩
theorem prep10_25 : Prepared 10 25 := Or.inl (by decide +kernel)
theorem prep10_26 : Prepared 10 26 := Or.inl (by decide +kernel)
theorem prep10_27 : Prepared 10 27 := Or.inl (by decide +kernel)
theorem prep10_28 : Prepared 10 28 := Or.inl (by decide +kernel)
theorem prep10_29 : Prepared 10 29 := Or.inl (by decide +kernel)
theorem prep10_30 : Prepared 10 30 := Or.inl (by decide +kernel)
theorem prep10_31 : Prepared 10 31 := Or.inl (by decide +kernel)
theorem prep10_32 : Prepared 10 32 := Or.inl (by decide +kernel)
theorem prep10_33 : Prepared 10 33 := Or.inl (by decide +kernel)
theorem prep10_34 : Prepared 10 34 := Or.inl (by decide +kernel)
theorem prep10_35 : Prepared 10 35 := Or.inl (by decide +kernel)
theorem prep10_36 : Prepared 10 36 := Or.inl (by decide +kernel)
theorem prep10_37 : Prepared 10 37 := Or.inl (by decide +kernel)
theorem prep10_38 : Prepared 10 38 := Or.inl (by decide +kernel)
theorem prep10_39 : Prepared 10 39 := Or.inl (by decide +kernel)
theorem prep10_40 : Prepared 10 40 := Or.inl (by decide +kernel)
theorem prep10_41 : Prepared 10 41 := Or.inl (by decide +kernel)
theorem prep10_42 : Prepared 10 42 := Or.inl (by decide +kernel)
theorem prep10_43 : Prepared 10 43 := Or.inl (by decide +kernel)
theorem prep10_44 : Prepared 10 44 := Or.inl (by decide +kernel)
def base10_45 : Nat := baseWord 10 45
theorem init10_45 : initialOK (boxAt 10 45) (cachedGrid 10 45) base10_45 = true ∧
    basicTree 10 45 base10_45 = true := by constructor <;> decide +kernel
theorem prep10_45 : Prepared 10 45 := Or.inr ⟨base10_45,init10_45⟩
def base10_46 : Nat := baseWord 10 46
theorem init10_46 : initialOK (boxAt 10 46) (cachedGrid 10 46) base10_46 = true ∧
    basicTree 10 46 base10_46 = true := by constructor <;> decide +kernel
theorem prep10_46 : Prepared 10 46 := Or.inr ⟨base10_46,init10_46⟩
def base10_47 : Nat := baseWord 10 47
theorem init10_47 : initialOK (boxAt 10 47) (cachedGrid 10 47) base10_47 = true ∧
    basicTree 10 47 base10_47 = true := by constructor <;> decide +kernel
theorem prep10_47 : Prepared 10 47 := Or.inr ⟨base10_47,init10_47⟩
def base10_48 : Nat := baseWord 10 48
theorem init10_48 : initialOK (boxAt 10 48) (cachedGrid 10 48) base10_48 = true ∧
    basicTree 10 48 base10_48 = true := by constructor <;> decide +kernel
theorem prep10_48 : Prepared 10 48 := Or.inr ⟨base10_48,init10_48⟩
def base10_49 : Nat := baseWord 10 49
theorem init10_49 : initialOK (boxAt 10 49) (cachedGrid 10 49) base10_49 = true ∧
    basicTree 10 49 base10_49 = true := by constructor <;> decide +kernel
theorem prep10_49 : Prepared 10 49 := Or.inr ⟨base10_49,init10_49⟩

theorem prep10 : ∀ j < 50, Prepared 10 j := by
  have h : Segment (Prepared 10) 0 50 :=
    ⟨prep10_0, prep10_1, prep10_2, prep10_3, prep10_4,
     prep10_5, prep10_6, prep10_7, prep10_8, prep10_9,
     prep10_10, prep10_11, prep10_12, prep10_13, prep10_14,
     prep10_15, prep10_16, prep10_17, prep10_18, prep10_19,
     prep10_20, prep10_21, prep10_22, prep10_23, prep10_24,
     prep10_25, prep10_26, prep10_27, prep10_28, prep10_29,
     prep10_30, prep10_31, prep10_32, prep10_33, prep10_34,
     prep10_35, prep10_36, prep10_37, prep10_38, prep10_39,
     prep10_40, prep10_41, prep10_42, prep10_43, prep10_44,
     prep10_45, prep10_46, prep10_47, prep10_48, prep10_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
