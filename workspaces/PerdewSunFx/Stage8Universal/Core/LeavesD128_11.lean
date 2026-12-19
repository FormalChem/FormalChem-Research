import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_0 : Nat := baseWord 11 0
theorem init11_0 : initialOK (boxAt 11 0) (cachedGrid 11 0) base11_0 = true ∧
    basicTree 11 0 base11_0 = true := by constructor <;> decide +kernel
theorem prep11_0 : Prepared 11 0 := Or.inr ⟨base11_0,init11_0⟩
def base11_1 : Nat := baseWord 11 1
theorem init11_1 : initialOK (boxAt 11 1) (cachedGrid 11 1) base11_1 = true ∧
    basicTree 11 1 base11_1 = true := by constructor <;> decide +kernel
theorem prep11_1 : Prepared 11 1 := Or.inr ⟨base11_1,init11_1⟩
def base11_2 : Nat := baseWord 11 2
theorem init11_2 : initialOK (boxAt 11 2) (cachedGrid 11 2) base11_2 = true ∧
    basicTree 11 2 base11_2 = true := by constructor <;> decide +kernel
theorem prep11_2 : Prepared 11 2 := Or.inr ⟨base11_2,init11_2⟩
def base11_3 : Nat := baseWord 11 3
theorem init11_3 : initialOK (boxAt 11 3) (cachedGrid 11 3) base11_3 = true ∧
    basicTree 11 3 base11_3 = true := by constructor <;> decide +kernel
theorem prep11_3 : Prepared 11 3 := Or.inr ⟨base11_3,init11_3⟩
def base11_4 : Nat := baseWord 11 4
theorem init11_4 : initialOK (boxAt 11 4) (cachedGrid 11 4) base11_4 = true ∧
    basicTree 11 4 base11_4 = true := by constructor <;> decide +kernel
theorem prep11_4 : Prepared 11 4 := Or.inr ⟨base11_4,init11_4⟩
def base11_5 : Nat := baseWord 11 5
theorem init11_5 : initialOK (boxAt 11 5) (cachedGrid 11 5) base11_5 = true ∧
    basicTree 11 5 base11_5 = true := by constructor <;> decide +kernel
theorem prep11_5 : Prepared 11 5 := Or.inr ⟨base11_5,init11_5⟩
def base11_6 : Nat := baseWord 11 6
theorem init11_6 : initialOK (boxAt 11 6) (cachedGrid 11 6) base11_6 = true ∧
    basicTree 11 6 base11_6 = true := by constructor <;> decide +kernel
theorem prep11_6 : Prepared 11 6 := Or.inr ⟨base11_6,init11_6⟩
def base11_7 : Nat := baseWord 11 7
theorem init11_7 : initialOK (boxAt 11 7) (cachedGrid 11 7) base11_7 = true ∧
    basicTree 11 7 base11_7 = true := by constructor <;> decide +kernel
theorem prep11_7 : Prepared 11 7 := Or.inr ⟨base11_7,init11_7⟩
def base11_8 : Nat := baseWord 11 8
theorem init11_8 : initialOK (boxAt 11 8) (cachedGrid 11 8) base11_8 = true ∧
    basicTree 11 8 base11_8 = true := by constructor <;> decide +kernel
theorem prep11_8 : Prepared 11 8 := Or.inr ⟨base11_8,init11_8⟩
def base11_9 : Nat := baseWord 11 9
theorem init11_9 : initialOK (boxAt 11 9) (cachedGrid 11 9) base11_9 = true ∧
    basicTree 11 9 base11_9 = true := by constructor <;> decide +kernel
theorem prep11_9 : Prepared 11 9 := Or.inr ⟨base11_9,init11_9⟩
def base11_10 : Nat := baseWord 11 10
theorem init11_10 : initialOK (boxAt 11 10) (cachedGrid 11 10) base11_10 = true ∧
    basicTree 11 10 base11_10 = true := by constructor <;> decide +kernel
theorem prep11_10 : Prepared 11 10 := Or.inr ⟨base11_10,init11_10⟩
def base11_11 : Nat := baseWord 11 11
theorem init11_11 : initialOK (boxAt 11 11) (cachedGrid 11 11) base11_11 = true ∧
    basicTree 11 11 base11_11 = true := by constructor <;> decide +kernel
theorem prep11_11 : Prepared 11 11 := Or.inr ⟨base11_11,init11_11⟩
def base11_12 : Nat := baseWord 11 12
theorem init11_12 : initialOK (boxAt 11 12) (cachedGrid 11 12) base11_12 = true ∧
    basicTree 11 12 base11_12 = true := by constructor <;> decide +kernel
theorem prep11_12 : Prepared 11 12 := Or.inr ⟨base11_12,init11_12⟩
def base11_13 : Nat := baseWord 11 13
theorem init11_13 : initialOK (boxAt 11 13) (cachedGrid 11 13) base11_13 = true ∧
    basicTree 11 13 base11_13 = true := by constructor <;> decide +kernel
theorem prep11_13 : Prepared 11 13 := Or.inr ⟨base11_13,init11_13⟩
def base11_14 : Nat := baseWord 11 14
theorem init11_14 : initialOK (boxAt 11 14) (cachedGrid 11 14) base11_14 = true ∧
    basicTree 11 14 base11_14 = true := by constructor <;> decide +kernel
theorem prep11_14 : Prepared 11 14 := Or.inr ⟨base11_14,init11_14⟩
def base11_15 : Nat := baseWord 11 15
theorem init11_15 : initialOK (boxAt 11 15) (cachedGrid 11 15) base11_15 = true ∧
    basicTree 11 15 base11_15 = true := by constructor <;> decide +kernel
theorem prep11_15 : Prepared 11 15 := Or.inr ⟨base11_15,init11_15⟩
def base11_16 : Nat := baseWord 11 16
theorem init11_16 : initialOK (boxAt 11 16) (cachedGrid 11 16) base11_16 = true ∧
    basicTree 11 16 base11_16 = true := by constructor <;> decide +kernel
theorem prep11_16 : Prepared 11 16 := Or.inr ⟨base11_16,init11_16⟩
def base11_17 : Nat := baseWord 11 17
theorem init11_17 : initialOK (boxAt 11 17) (cachedGrid 11 17) base11_17 = true ∧
    basicTree 11 17 base11_17 = true := by constructor <;> decide +kernel
theorem prep11_17 : Prepared 11 17 := Or.inr ⟨base11_17,init11_17⟩
def base11_18 : Nat := baseWord 11 18
theorem init11_18 : initialOK (boxAt 11 18) (cachedGrid 11 18) base11_18 = true ∧
    basicTree 11 18 base11_18 = true := by constructor <;> decide +kernel
theorem prep11_18 : Prepared 11 18 := Or.inr ⟨base11_18,init11_18⟩
def base11_19 : Nat := baseWord 11 19
theorem init11_19 : initialOK (boxAt 11 19) (cachedGrid 11 19) base11_19 = true ∧
    basicTree 11 19 base11_19 = true := by constructor <;> decide +kernel
theorem prep11_19 : Prepared 11 19 := Or.inr ⟨base11_19,init11_19⟩
def base11_20 : Nat := baseWord 11 20
theorem init11_20 : initialOK (boxAt 11 20) (cachedGrid 11 20) base11_20 = true ∧
    basicTree 11 20 base11_20 = true := by constructor <;> decide +kernel
theorem prep11_20 : Prepared 11 20 := Or.inr ⟨base11_20,init11_20⟩
def base11_21 : Nat := baseWord 11 21
theorem init11_21 : initialOK (boxAt 11 21) (cachedGrid 11 21) base11_21 = true ∧
    basicTree 11 21 base11_21 = true := by constructor <;> decide +kernel
theorem prep11_21 : Prepared 11 21 := Or.inr ⟨base11_21,init11_21⟩
def base11_22 : Nat := baseWord 11 22
theorem init11_22 : initialOK (boxAt 11 22) (cachedGrid 11 22) base11_22 = true ∧
    basicTree 11 22 base11_22 = true := by constructor <;> decide +kernel
theorem prep11_22 : Prepared 11 22 := Or.inr ⟨base11_22,init11_22⟩
def base11_23 : Nat := baseWord 11 23
theorem init11_23 : initialOK (boxAt 11 23) (cachedGrid 11 23) base11_23 = true ∧
    basicTree 11 23 base11_23 = true := by constructor <;> decide +kernel
theorem prep11_23 : Prepared 11 23 := Or.inr ⟨base11_23,init11_23⟩
def base11_24 : Nat := baseWord 11 24
theorem init11_24 : initialOK (boxAt 11 24) (cachedGrid 11 24) base11_24 = true ∧
    basicTree 11 24 base11_24 = true := by constructor <;> decide +kernel
theorem prep11_24 : Prepared 11 24 := Or.inr ⟨base11_24,init11_24⟩
theorem prep11_25 : Prepared 11 25 := Or.inl (by decide +kernel)
theorem prep11_26 : Prepared 11 26 := Or.inl (by decide +kernel)
theorem prep11_27 : Prepared 11 27 := Or.inl (by decide +kernel)
theorem prep11_28 : Prepared 11 28 := Or.inl (by decide +kernel)
theorem prep11_29 : Prepared 11 29 := Or.inl (by decide +kernel)
theorem prep11_30 : Prepared 11 30 := Or.inl (by decide +kernel)
theorem prep11_31 : Prepared 11 31 := Or.inl (by decide +kernel)
theorem prep11_32 : Prepared 11 32 := Or.inl (by decide +kernel)
theorem prep11_33 : Prepared 11 33 := Or.inl (by decide +kernel)
theorem prep11_34 : Prepared 11 34 := Or.inl (by decide +kernel)
theorem prep11_35 : Prepared 11 35 := Or.inl (by decide +kernel)
theorem prep11_36 : Prepared 11 36 := Or.inl (by decide +kernel)
theorem prep11_37 : Prepared 11 37 := Or.inl (by decide +kernel)
theorem prep11_38 : Prepared 11 38 := Or.inl (by decide +kernel)
theorem prep11_39 : Prepared 11 39 := Or.inl (by decide +kernel)
theorem prep11_40 : Prepared 11 40 := Or.inl (by decide +kernel)
theorem prep11_41 : Prepared 11 41 := Or.inl (by decide +kernel)
theorem prep11_42 : Prepared 11 42 := Or.inl (by decide +kernel)
theorem prep11_43 : Prepared 11 43 := Or.inl (by decide +kernel)
theorem prep11_44 : Prepared 11 44 := Or.inl (by decide +kernel)
theorem prep11_45 : Prepared 11 45 := Or.inl (by decide +kernel)
def base11_46 : Nat := baseWord 11 46
theorem init11_46 : initialOK (boxAt 11 46) (cachedGrid 11 46) base11_46 = true ∧
    basicTree 11 46 base11_46 = true := by constructor <;> decide +kernel
theorem prep11_46 : Prepared 11 46 := Or.inr ⟨base11_46,init11_46⟩
def base11_47 : Nat := baseWord 11 47
theorem init11_47 : initialOK (boxAt 11 47) (cachedGrid 11 47) base11_47 = true ∧
    basicTree 11 47 base11_47 = true := by constructor <;> decide +kernel
theorem prep11_47 : Prepared 11 47 := Or.inr ⟨base11_47,init11_47⟩
def base11_48 : Nat := baseWord 11 48
theorem init11_48 : initialOK (boxAt 11 48) (cachedGrid 11 48) base11_48 = true ∧
    basicTree 11 48 base11_48 = true := by constructor <;> decide +kernel
theorem prep11_48 : Prepared 11 48 := Or.inr ⟨base11_48,init11_48⟩
def base11_49 : Nat := baseWord 11 49
theorem init11_49 : initialOK (boxAt 11 49) (cachedGrid 11 49) base11_49 = true ∧
    basicTree 11 49 base11_49 = true := by constructor <;> decide +kernel
theorem prep11_49 : Prepared 11 49 := Or.inr ⟨base11_49,init11_49⟩

theorem prep11 : ∀ j < 50, Prepared 11 j := by
  have h : Segment (Prepared 11) 0 50 :=
    ⟨prep11_0, prep11_1, prep11_2, prep11_3, prep11_4,
     prep11_5, prep11_6, prep11_7, prep11_8, prep11_9,
     prep11_10, prep11_11, prep11_12, prep11_13, prep11_14,
     prep11_15, prep11_16, prep11_17, prep11_18, prep11_19,
     prep11_20, prep11_21, prep11_22, prep11_23, prep11_24,
     prep11_25, prep11_26, prep11_27, prep11_28, prep11_29,
     prep11_30, prep11_31, prep11_32, prep11_33, prep11_34,
     prep11_35, prep11_36, prep11_37, prep11_38, prep11_39,
     prep11_40, prep11_41, prep11_42, prep11_43, prep11_44,
     prep11_45, prep11_46, prep11_47, prep11_48, prep11_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
