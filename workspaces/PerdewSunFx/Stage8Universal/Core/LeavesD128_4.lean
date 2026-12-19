import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_0 : Nat := baseWord 4 0
theorem init4_0 : initialOK (boxAt 4 0) (cachedGrid 4 0) base4_0 = true ∧
    basicTree 4 0 base4_0 = true := by constructor <;> decide +kernel
theorem prep4_0 : Prepared 4 0 := Or.inr ⟨base4_0,init4_0⟩
def base4_1 : Nat := baseWord 4 1
theorem init4_1 : initialOK (boxAt 4 1) (cachedGrid 4 1) base4_1 = true ∧
    basicTree 4 1 base4_1 = true := by constructor <;> decide +kernel
theorem prep4_1 : Prepared 4 1 := Or.inr ⟨base4_1,init4_1⟩
def base4_2 : Nat := baseWord 4 2
theorem init4_2 : initialOK (boxAt 4 2) (cachedGrid 4 2) base4_2 = true ∧
    basicTree 4 2 base4_2 = true := by constructor <;> decide +kernel
theorem prep4_2 : Prepared 4 2 := Or.inr ⟨base4_2,init4_2⟩
def base4_3 : Nat := baseWord 4 3
theorem init4_3 : initialOK (boxAt 4 3) (cachedGrid 4 3) base4_3 = true ∧
    basicTree 4 3 base4_3 = true := by constructor <;> decide +kernel
theorem prep4_3 : Prepared 4 3 := Or.inr ⟨base4_3,init4_3⟩
def base4_4 : Nat := baseWord 4 4
theorem init4_4 : initialOK (boxAt 4 4) (cachedGrid 4 4) base4_4 = true ∧
    basicTree 4 4 base4_4 = true := by constructor <;> decide +kernel
theorem prep4_4 : Prepared 4 4 := Or.inr ⟨base4_4,init4_4⟩
def base4_5 : Nat := baseWord 4 5
theorem init4_5 : initialOK (boxAt 4 5) (cachedGrid 4 5) base4_5 = true ∧
    basicTree 4 5 base4_5 = true := by constructor <;> decide +kernel
theorem prep4_5 : Prepared 4 5 := Or.inr ⟨base4_5,init4_5⟩
def base4_6 : Nat := baseWord 4 6
theorem init4_6 : initialOK (boxAt 4 6) (cachedGrid 4 6) base4_6 = true ∧
    basicTree 4 6 base4_6 = true := by constructor <;> decide +kernel
theorem prep4_6 : Prepared 4 6 := Or.inr ⟨base4_6,init4_6⟩
def base4_7 : Nat := baseWord 4 7
theorem init4_7 : initialOK (boxAt 4 7) (cachedGrid 4 7) base4_7 = true ∧
    basicTree 4 7 base4_7 = true := by constructor <;> decide +kernel
theorem prep4_7 : Prepared 4 7 := Or.inr ⟨base4_7,init4_7⟩
def base4_8 : Nat := baseWord 4 8
theorem init4_8 : initialOK (boxAt 4 8) (cachedGrid 4 8) base4_8 = true ∧
    basicTree 4 8 base4_8 = true := by constructor <;> decide +kernel
theorem prep4_8 : Prepared 4 8 := Or.inr ⟨base4_8,init4_8⟩
def base4_9 : Nat := baseWord 4 9
theorem init4_9 : initialOK (boxAt 4 9) (cachedGrid 4 9) base4_9 = true ∧
    basicTree 4 9 base4_9 = true := by constructor <;> decide +kernel
theorem prep4_9 : Prepared 4 9 := Or.inr ⟨base4_9,init4_9⟩
def base4_10 : Nat := baseWord 4 10
theorem init4_10 : initialOK (boxAt 4 10) (cachedGrid 4 10) base4_10 = true ∧
    basicTree 4 10 base4_10 = true := by constructor <;> decide +kernel
theorem prep4_10 : Prepared 4 10 := Or.inr ⟨base4_10,init4_10⟩
def base4_11 : Nat := baseWord 4 11
theorem init4_11 : initialOK (boxAt 4 11) (cachedGrid 4 11) base4_11 = true ∧
    basicTree 4 11 base4_11 = true := by constructor <;> decide +kernel
theorem prep4_11 : Prepared 4 11 := Or.inr ⟨base4_11,init4_11⟩
def base4_12 : Nat := baseWord 4 12
theorem init4_12 : initialOK (boxAt 4 12) (cachedGrid 4 12) base4_12 = true ∧
    basicTree 4 12 base4_12 = true := by constructor <;> decide +kernel
theorem prep4_12 : Prepared 4 12 := Or.inr ⟨base4_12,init4_12⟩
def base4_13 : Nat := baseWord 4 13
theorem init4_13 : initialOK (boxAt 4 13) (cachedGrid 4 13) base4_13 = true ∧
    basicTree 4 13 base4_13 = true := by constructor <;> decide +kernel
theorem prep4_13 : Prepared 4 13 := Or.inr ⟨base4_13,init4_13⟩
def base4_14 : Nat := baseWord 4 14
theorem init4_14 : initialOK (boxAt 4 14) (cachedGrid 4 14) base4_14 = true ∧
    basicTree 4 14 base4_14 = true := by constructor <;> decide +kernel
theorem prep4_14 : Prepared 4 14 := Or.inr ⟨base4_14,init4_14⟩
def base4_15 : Nat := baseWord 4 15
theorem init4_15 : initialOK (boxAt 4 15) (cachedGrid 4 15) base4_15 = true ∧
    basicTree 4 15 base4_15 = true := by constructor <;> decide +kernel
theorem prep4_15 : Prepared 4 15 := Or.inr ⟨base4_15,init4_15⟩
def base4_16 : Nat := baseWord 4 16
theorem init4_16 : initialOK (boxAt 4 16) (cachedGrid 4 16) base4_16 = true ∧
    basicTree 4 16 base4_16 = true := by constructor <;> decide +kernel
theorem prep4_16 : Prepared 4 16 := Or.inr ⟨base4_16,init4_16⟩
def base4_17 : Nat := baseWord 4 17
theorem init4_17 : initialOK (boxAt 4 17) (cachedGrid 4 17) base4_17 = true ∧
    basicTree 4 17 base4_17 = true := by constructor <;> decide +kernel
theorem prep4_17 : Prepared 4 17 := Or.inr ⟨base4_17,init4_17⟩
def base4_18 : Nat := baseWord 4 18
theorem init4_18 : initialOK (boxAt 4 18) (cachedGrid 4 18) base4_18 = true ∧
    basicTree 4 18 base4_18 = true := by constructor <;> decide +kernel
theorem prep4_18 : Prepared 4 18 := Or.inr ⟨base4_18,init4_18⟩
def base4_19 : Nat := baseWord 4 19
theorem init4_19 : initialOK (boxAt 4 19) (cachedGrid 4 19) base4_19 = true ∧
    basicTree 4 19 base4_19 = true := by constructor <;> decide +kernel
theorem prep4_19 : Prepared 4 19 := Or.inr ⟨base4_19,init4_19⟩
def base4_20 : Nat := baseWord 4 20
theorem init4_20 : initialOK (boxAt 4 20) (cachedGrid 4 20) base4_20 = true ∧
    basicTree 4 20 base4_20 = true := by constructor <;> decide +kernel
theorem prep4_20 : Prepared 4 20 := Or.inr ⟨base4_20,init4_20⟩
def base4_21 : Nat := baseWord 4 21
theorem init4_21 : initialOK (boxAt 4 21) (cachedGrid 4 21) base4_21 = true ∧
    basicTree 4 21 base4_21 = true := by constructor <;> decide +kernel
theorem prep4_21 : Prepared 4 21 := Or.inr ⟨base4_21,init4_21⟩
def base4_22 : Nat := baseWord 4 22
theorem init4_22 : initialOK (boxAt 4 22) (cachedGrid 4 22) base4_22 = true ∧
    basicTree 4 22 base4_22 = true := by constructor <;> decide +kernel
theorem prep4_22 : Prepared 4 22 := Or.inr ⟨base4_22,init4_22⟩
def base4_23 : Nat := baseWord 4 23
theorem init4_23 : initialOK (boxAt 4 23) (cachedGrid 4 23) base4_23 = true ∧
    basicTree 4 23 base4_23 = true := by constructor <;> decide +kernel
theorem prep4_23 : Prepared 4 23 := Or.inr ⟨base4_23,init4_23⟩
def base4_24 : Nat := baseWord 4 24
theorem init4_24 : initialOK (boxAt 4 24) (cachedGrid 4 24) base4_24 = true ∧
    basicTree 4 24 base4_24 = true := by constructor <;> decide +kernel
theorem prep4_24 : Prepared 4 24 := Or.inr ⟨base4_24,init4_24⟩
theorem prep4_25 : Prepared 4 25 := Or.inl (by decide +kernel)
theorem prep4_26 : Prepared 4 26 := Or.inl (by decide +kernel)
theorem prep4_27 : Prepared 4 27 := Or.inl (by decide +kernel)
theorem prep4_28 : Prepared 4 28 := Or.inl (by decide +kernel)
theorem prep4_29 : Prepared 4 29 := Or.inl (by decide +kernel)
theorem prep4_30 : Prepared 4 30 := Or.inl (by decide +kernel)
theorem prep4_31 : Prepared 4 31 := Or.inl (by decide +kernel)
theorem prep4_32 : Prepared 4 32 := Or.inl (by decide +kernel)
theorem prep4_33 : Prepared 4 33 := Or.inl (by decide +kernel)
theorem prep4_34 : Prepared 4 34 := Or.inl (by decide +kernel)
theorem prep4_35 : Prepared 4 35 := Or.inl (by decide +kernel)
theorem prep4_36 : Prepared 4 36 := Or.inl (by decide +kernel)
theorem prep4_37 : Prepared 4 37 := Or.inl (by decide +kernel)
theorem prep4_38 : Prepared 4 38 := Or.inl (by decide +kernel)
theorem prep4_39 : Prepared 4 39 := Or.inl (by decide +kernel)
theorem prep4_40 : Prepared 4 40 := Or.inl (by decide +kernel)
def base4_41 : Nat := baseWord 4 41
theorem init4_41 : initialOK (boxAt 4 41) (cachedGrid 4 41) base4_41 = true ∧
    basicTree 4 41 base4_41 = true := by constructor <;> decide +kernel
theorem prep4_41 : Prepared 4 41 := Or.inr ⟨base4_41,init4_41⟩
def base4_42 : Nat := baseWord 4 42
theorem init4_42 : initialOK (boxAt 4 42) (cachedGrid 4 42) base4_42 = true ∧
    basicTree 4 42 base4_42 = true := by constructor <;> decide +kernel
theorem prep4_42 : Prepared 4 42 := Or.inr ⟨base4_42,init4_42⟩
def base4_43 : Nat := baseWord 4 43
theorem init4_43 : initialOK (boxAt 4 43) (cachedGrid 4 43) base4_43 = true ∧
    basicTree 4 43 base4_43 = true := by constructor <;> decide +kernel
theorem prep4_43 : Prepared 4 43 := Or.inr ⟨base4_43,init4_43⟩
def base4_44 : Nat := baseWord 4 44
theorem init4_44 : initialOK (boxAt 4 44) (cachedGrid 4 44) base4_44 = true ∧
    basicTree 4 44 base4_44 = true := by constructor <;> decide +kernel
theorem prep4_44 : Prepared 4 44 := Or.inr ⟨base4_44,init4_44⟩
def base4_45 : Nat := baseWord 4 45
theorem init4_45 : initialOK (boxAt 4 45) (cachedGrid 4 45) base4_45 = true ∧
    basicTree 4 45 base4_45 = true := by constructor <;> decide +kernel
theorem prep4_45 : Prepared 4 45 := Or.inr ⟨base4_45,init4_45⟩
def base4_46 : Nat := baseWord 4 46
theorem init4_46 : initialOK (boxAt 4 46) (cachedGrid 4 46) base4_46 = true ∧
    basicTree 4 46 base4_46 = true := by constructor <;> decide +kernel
theorem prep4_46 : Prepared 4 46 := Or.inr ⟨base4_46,init4_46⟩
def base4_47 : Nat := baseWord 4 47
theorem init4_47 : initialOK (boxAt 4 47) (cachedGrid 4 47) base4_47 = true ∧
    basicTree 4 47 base4_47 = true := by constructor <;> decide +kernel
theorem prep4_47 : Prepared 4 47 := Or.inr ⟨base4_47,init4_47⟩
def base4_48 : Nat := baseWord 4 48
theorem init4_48 : initialOK (boxAt 4 48) (cachedGrid 4 48) base4_48 = true ∧
    basicTree 4 48 base4_48 = true := by constructor <;> decide +kernel
theorem prep4_48 : Prepared 4 48 := Or.inr ⟨base4_48,init4_48⟩
def base4_49 : Nat := baseWord 4 49
theorem init4_49 : initialOK (boxAt 4 49) (cachedGrid 4 49) base4_49 = true ∧
    basicTree 4 49 base4_49 = true := by constructor <;> decide +kernel
theorem prep4_49 : Prepared 4 49 := Or.inr ⟨base4_49,init4_49⟩

theorem prep4 : ∀ j < 50, Prepared 4 j := by
  have h : Segment (Prepared 4) 0 50 :=
    ⟨prep4_0, prep4_1, prep4_2, prep4_3, prep4_4,
     prep4_5, prep4_6, prep4_7, prep4_8, prep4_9,
     prep4_10, prep4_11, prep4_12, prep4_13, prep4_14,
     prep4_15, prep4_16, prep4_17, prep4_18, prep4_19,
     prep4_20, prep4_21, prep4_22, prep4_23, prep4_24,
     prep4_25, prep4_26, prep4_27, prep4_28, prep4_29,
     prep4_30, prep4_31, prep4_32, prep4_33, prep4_34,
     prep4_35, prep4_36, prep4_37, prep4_38, prep4_39,
     prep4_40, prep4_41, prep4_42, prep4_43, prep4_44,
     prep4_45, prep4_46, prep4_47, prep4_48, prep4_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
