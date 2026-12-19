import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_0 : Nat := baseWord 12 0
theorem init12_0 : initialOK (boxAt 12 0) (cachedGrid 12 0) base12_0 = true ∧
    basicTree 12 0 base12_0 = true := by constructor <;> decide +kernel
theorem prep12_0 : Prepared 12 0 := Or.inr ⟨base12_0,init12_0⟩
def base12_1 : Nat := baseWord 12 1
theorem init12_1 : initialOK (boxAt 12 1) (cachedGrid 12 1) base12_1 = true ∧
    basicTree 12 1 base12_1 = true := by constructor <;> decide +kernel
theorem prep12_1 : Prepared 12 1 := Or.inr ⟨base12_1,init12_1⟩
def base12_2 : Nat := baseWord 12 2
theorem init12_2 : initialOK (boxAt 12 2) (cachedGrid 12 2) base12_2 = true ∧
    basicTree 12 2 base12_2 = true := by constructor <;> decide +kernel
theorem prep12_2 : Prepared 12 2 := Or.inr ⟨base12_2,init12_2⟩
def base12_3 : Nat := baseWord 12 3
theorem init12_3 : initialOK (boxAt 12 3) (cachedGrid 12 3) base12_3 = true ∧
    basicTree 12 3 base12_3 = true := by constructor <;> decide +kernel
theorem prep12_3 : Prepared 12 3 := Or.inr ⟨base12_3,init12_3⟩
def base12_4 : Nat := baseWord 12 4
theorem init12_4 : initialOK (boxAt 12 4) (cachedGrid 12 4) base12_4 = true ∧
    basicTree 12 4 base12_4 = true := by constructor <;> decide +kernel
theorem prep12_4 : Prepared 12 4 := Or.inr ⟨base12_4,init12_4⟩
def base12_5 : Nat := baseWord 12 5
theorem init12_5 : initialOK (boxAt 12 5) (cachedGrid 12 5) base12_5 = true ∧
    basicTree 12 5 base12_5 = true := by constructor <;> decide +kernel
theorem prep12_5 : Prepared 12 5 := Or.inr ⟨base12_5,init12_5⟩
def base12_6 : Nat := baseWord 12 6
theorem init12_6 : initialOK (boxAt 12 6) (cachedGrid 12 6) base12_6 = true ∧
    basicTree 12 6 base12_6 = true := by constructor <;> decide +kernel
theorem prep12_6 : Prepared 12 6 := Or.inr ⟨base12_6,init12_6⟩
def base12_7 : Nat := baseWord 12 7
theorem init12_7 : initialOK (boxAt 12 7) (cachedGrid 12 7) base12_7 = true ∧
    basicTree 12 7 base12_7 = true := by constructor <;> decide +kernel
theorem prep12_7 : Prepared 12 7 := Or.inr ⟨base12_7,init12_7⟩
def base12_8 : Nat := baseWord 12 8
theorem init12_8 : initialOK (boxAt 12 8) (cachedGrid 12 8) base12_8 = true ∧
    basicTree 12 8 base12_8 = true := by constructor <;> decide +kernel
theorem prep12_8 : Prepared 12 8 := Or.inr ⟨base12_8,init12_8⟩
def base12_9 : Nat := baseWord 12 9
theorem init12_9 : initialOK (boxAt 12 9) (cachedGrid 12 9) base12_9 = true ∧
    basicTree 12 9 base12_9 = true := by constructor <;> decide +kernel
theorem prep12_9 : Prepared 12 9 := Or.inr ⟨base12_9,init12_9⟩
def base12_10 : Nat := baseWord 12 10
theorem init12_10 : initialOK (boxAt 12 10) (cachedGrid 12 10) base12_10 = true ∧
    basicTree 12 10 base12_10 = true := by constructor <;> decide +kernel
theorem prep12_10 : Prepared 12 10 := Or.inr ⟨base12_10,init12_10⟩
def base12_11 : Nat := baseWord 12 11
theorem init12_11 : initialOK (boxAt 12 11) (cachedGrid 12 11) base12_11 = true ∧
    basicTree 12 11 base12_11 = true := by constructor <;> decide +kernel
theorem prep12_11 : Prepared 12 11 := Or.inr ⟨base12_11,init12_11⟩
def base12_12 : Nat := baseWord 12 12
theorem init12_12 : initialOK (boxAt 12 12) (cachedGrid 12 12) base12_12 = true ∧
    basicTree 12 12 base12_12 = true := by constructor <;> decide +kernel
theorem prep12_12 : Prepared 12 12 := Or.inr ⟨base12_12,init12_12⟩
def base12_13 : Nat := baseWord 12 13
theorem init12_13 : initialOK (boxAt 12 13) (cachedGrid 12 13) base12_13 = true ∧
    basicTree 12 13 base12_13 = true := by constructor <;> decide +kernel
theorem prep12_13 : Prepared 12 13 := Or.inr ⟨base12_13,init12_13⟩
def base12_14 : Nat := baseWord 12 14
theorem init12_14 : initialOK (boxAt 12 14) (cachedGrid 12 14) base12_14 = true ∧
    basicTree 12 14 base12_14 = true := by constructor <;> decide +kernel
theorem prep12_14 : Prepared 12 14 := Or.inr ⟨base12_14,init12_14⟩
def base12_15 : Nat := baseWord 12 15
theorem init12_15 : initialOK (boxAt 12 15) (cachedGrid 12 15) base12_15 = true ∧
    basicTree 12 15 base12_15 = true := by constructor <;> decide +kernel
theorem prep12_15 : Prepared 12 15 := Or.inr ⟨base12_15,init12_15⟩
def base12_16 : Nat := baseWord 12 16
theorem init12_16 : initialOK (boxAt 12 16) (cachedGrid 12 16) base12_16 = true ∧
    basicTree 12 16 base12_16 = true := by constructor <;> decide +kernel
theorem prep12_16 : Prepared 12 16 := Or.inr ⟨base12_16,init12_16⟩
def base12_17 : Nat := baseWord 12 17
theorem init12_17 : initialOK (boxAt 12 17) (cachedGrid 12 17) base12_17 = true ∧
    basicTree 12 17 base12_17 = true := by constructor <;> decide +kernel
theorem prep12_17 : Prepared 12 17 := Or.inr ⟨base12_17,init12_17⟩
def base12_18 : Nat := baseWord 12 18
theorem init12_18 : initialOK (boxAt 12 18) (cachedGrid 12 18) base12_18 = true ∧
    basicTree 12 18 base12_18 = true := by constructor <;> decide +kernel
theorem prep12_18 : Prepared 12 18 := Or.inr ⟨base12_18,init12_18⟩
def base12_19 : Nat := baseWord 12 19
theorem init12_19 : initialOK (boxAt 12 19) (cachedGrid 12 19) base12_19 = true ∧
    basicTree 12 19 base12_19 = true := by constructor <;> decide +kernel
theorem prep12_19 : Prepared 12 19 := Or.inr ⟨base12_19,init12_19⟩
def base12_20 : Nat := baseWord 12 20
theorem init12_20 : initialOK (boxAt 12 20) (cachedGrid 12 20) base12_20 = true ∧
    basicTree 12 20 base12_20 = true := by constructor <;> decide +kernel
theorem prep12_20 : Prepared 12 20 := Or.inr ⟨base12_20,init12_20⟩
def base12_21 : Nat := baseWord 12 21
theorem init12_21 : initialOK (boxAt 12 21) (cachedGrid 12 21) base12_21 = true ∧
    basicTree 12 21 base12_21 = true := by constructor <;> decide +kernel
theorem prep12_21 : Prepared 12 21 := Or.inr ⟨base12_21,init12_21⟩
def base12_22 : Nat := baseWord 12 22
theorem init12_22 : initialOK (boxAt 12 22) (cachedGrid 12 22) base12_22 = true ∧
    basicTree 12 22 base12_22 = true := by constructor <;> decide +kernel
theorem prep12_22 : Prepared 12 22 := Or.inr ⟨base12_22,init12_22⟩
def base12_23 : Nat := baseWord 12 23
theorem init12_23 : initialOK (boxAt 12 23) (cachedGrid 12 23) base12_23 = true ∧
    basicTree 12 23 base12_23 = true := by constructor <;> decide +kernel
theorem prep12_23 : Prepared 12 23 := Or.inr ⟨base12_23,init12_23⟩
def base12_24 : Nat := baseWord 12 24
theorem init12_24 : initialOK (boxAt 12 24) (cachedGrid 12 24) base12_24 = true ∧
    basicTree 12 24 base12_24 = true := by constructor <;> decide +kernel
theorem prep12_24 : Prepared 12 24 := Or.inr ⟨base12_24,init12_24⟩
theorem prep12_25 : Prepared 12 25 := Or.inl (by decide +kernel)
theorem prep12_26 : Prepared 12 26 := Or.inl (by decide +kernel)
theorem prep12_27 : Prepared 12 27 := Or.inl (by decide +kernel)
theorem prep12_28 : Prepared 12 28 := Or.inl (by decide +kernel)
theorem prep12_29 : Prepared 12 29 := Or.inl (by decide +kernel)
theorem prep12_30 : Prepared 12 30 := Or.inl (by decide +kernel)
theorem prep12_31 : Prepared 12 31 := Or.inl (by decide +kernel)
theorem prep12_32 : Prepared 12 32 := Or.inl (by decide +kernel)
theorem prep12_33 : Prepared 12 33 := Or.inl (by decide +kernel)
theorem prep12_34 : Prepared 12 34 := Or.inl (by decide +kernel)
theorem prep12_35 : Prepared 12 35 := Or.inl (by decide +kernel)
theorem prep12_36 : Prepared 12 36 := Or.inl (by decide +kernel)
theorem prep12_37 : Prepared 12 37 := Or.inl (by decide +kernel)
theorem prep12_38 : Prepared 12 38 := Or.inl (by decide +kernel)
theorem prep12_39 : Prepared 12 39 := Or.inl (by decide +kernel)
theorem prep12_40 : Prepared 12 40 := Or.inl (by decide +kernel)
theorem prep12_41 : Prepared 12 41 := Or.inl (by decide +kernel)
theorem prep12_42 : Prepared 12 42 := Or.inl (by decide +kernel)
theorem prep12_43 : Prepared 12 43 := Or.inl (by decide +kernel)
theorem prep12_44 : Prepared 12 44 := Or.inl (by decide +kernel)
theorem prep12_45 : Prepared 12 45 := Or.inl (by decide +kernel)
theorem prep12_46 : Prepared 12 46 := Or.inl (by decide +kernel)
theorem prep12_47 : Prepared 12 47 := Or.inl (by decide +kernel)
def base12_48 : Nat := baseWord 12 48
theorem init12_48 : initialOK (boxAt 12 48) (cachedGrid 12 48) base12_48 = true ∧
    basicTree 12 48 base12_48 = true := by constructor <;> decide +kernel
theorem prep12_48 : Prepared 12 48 := Or.inr ⟨base12_48,init12_48⟩
def base12_49 : Nat := baseWord 12 49
theorem init12_49 : initialOK (boxAt 12 49) (cachedGrid 12 49) base12_49 = true ∧
    basicTree 12 49 base12_49 = true := by constructor <;> decide +kernel
theorem prep12_49 : Prepared 12 49 := Or.inr ⟨base12_49,init12_49⟩

theorem prep12 : ∀ j < 50, Prepared 12 j := by
  have h : Segment (Prepared 12) 0 50 :=
    ⟨prep12_0, prep12_1, prep12_2, prep12_3, prep12_4,
     prep12_5, prep12_6, prep12_7, prep12_8, prep12_9,
     prep12_10, prep12_11, prep12_12, prep12_13, prep12_14,
     prep12_15, prep12_16, prep12_17, prep12_18, prep12_19,
     prep12_20, prep12_21, prep12_22, prep12_23, prep12_24,
     prep12_25, prep12_26, prep12_27, prep12_28, prep12_29,
     prep12_30, prep12_31, prep12_32, prep12_33, prep12_34,
     prep12_35, prep12_36, prep12_37, prep12_38, prep12_39,
     prep12_40, prep12_41, prep12_42, prep12_43, prep12_44,
     prep12_45, prep12_46, prep12_47, prep12_48, prep12_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
