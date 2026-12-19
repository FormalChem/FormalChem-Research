import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_0 : Nat := baseWord 0 0
theorem init0_0 : initialOK (boxAt 0 0) (cachedGrid 0 0) base0_0 = true ∧
    basicTree 0 0 base0_0 = true := by constructor <;> decide +kernel
theorem prep0_0 : Prepared 0 0 := Or.inr ⟨base0_0,init0_0⟩
def base0_1 : Nat := baseWord 0 1
theorem init0_1 : initialOK (boxAt 0 1) (cachedGrid 0 1) base0_1 = true ∧
    basicTree 0 1 base0_1 = true := by constructor <;> decide +kernel
theorem prep0_1 : Prepared 0 1 := Or.inr ⟨base0_1,init0_1⟩
def base0_2 : Nat := baseWord 0 2
theorem init0_2 : initialOK (boxAt 0 2) (cachedGrid 0 2) base0_2 = true ∧
    basicTree 0 2 base0_2 = true := by constructor <;> decide +kernel
theorem prep0_2 : Prepared 0 2 := Or.inr ⟨base0_2,init0_2⟩
def base0_3 : Nat := baseWord 0 3
theorem init0_3 : initialOK (boxAt 0 3) (cachedGrid 0 3) base0_3 = true ∧
    basicTree 0 3 base0_3 = true := by constructor <;> decide +kernel
theorem prep0_3 : Prepared 0 3 := Or.inr ⟨base0_3,init0_3⟩
def base0_4 : Nat := baseWord 0 4
theorem init0_4 : initialOK (boxAt 0 4) (cachedGrid 0 4) base0_4 = true ∧
    basicTree 0 4 base0_4 = true := by constructor <;> decide +kernel
theorem prep0_4 : Prepared 0 4 := Or.inr ⟨base0_4,init0_4⟩
def base0_5 : Nat := baseWord 0 5
theorem init0_5 : initialOK (boxAt 0 5) (cachedGrid 0 5) base0_5 = true ∧
    basicTree 0 5 base0_5 = true := by constructor <;> decide +kernel
theorem prep0_5 : Prepared 0 5 := Or.inr ⟨base0_5,init0_5⟩
def base0_6 : Nat := baseWord 0 6
theorem init0_6 : initialOK (boxAt 0 6) (cachedGrid 0 6) base0_6 = true ∧
    basicTree 0 6 base0_6 = true := by constructor <;> decide +kernel
theorem prep0_6 : Prepared 0 6 := Or.inr ⟨base0_6,init0_6⟩
def base0_7 : Nat := baseWord 0 7
theorem init0_7 : initialOK (boxAt 0 7) (cachedGrid 0 7) base0_7 = true ∧
    basicTree 0 7 base0_7 = true := by constructor <;> decide +kernel
theorem prep0_7 : Prepared 0 7 := Or.inr ⟨base0_7,init0_7⟩
def base0_8 : Nat := baseWord 0 8
theorem init0_8 : initialOK (boxAt 0 8) (cachedGrid 0 8) base0_8 = true ∧
    basicTree 0 8 base0_8 = true := by constructor <;> decide +kernel
theorem prep0_8 : Prepared 0 8 := Or.inr ⟨base0_8,init0_8⟩
def base0_9 : Nat := baseWord 0 9
theorem init0_9 : initialOK (boxAt 0 9) (cachedGrid 0 9) base0_9 = true ∧
    basicTree 0 9 base0_9 = true := by constructor <;> decide +kernel
theorem prep0_9 : Prepared 0 9 := Or.inr ⟨base0_9,init0_9⟩
def base0_10 : Nat := baseWord 0 10
theorem init0_10 : initialOK (boxAt 0 10) (cachedGrid 0 10) base0_10 = true ∧
    basicTree 0 10 base0_10 = true := by constructor <;> decide +kernel
theorem prep0_10 : Prepared 0 10 := Or.inr ⟨base0_10,init0_10⟩
def base0_11 : Nat := baseWord 0 11
theorem init0_11 : initialOK (boxAt 0 11) (cachedGrid 0 11) base0_11 = true ∧
    basicTree 0 11 base0_11 = true := by constructor <;> decide +kernel
theorem prep0_11 : Prepared 0 11 := Or.inr ⟨base0_11,init0_11⟩
def base0_12 : Nat := baseWord 0 12
theorem init0_12 : initialOK (boxAt 0 12) (cachedGrid 0 12) base0_12 = true ∧
    basicTree 0 12 base0_12 = true := by constructor <;> decide +kernel
theorem prep0_12 : Prepared 0 12 := Or.inr ⟨base0_12,init0_12⟩
def base0_13 : Nat := baseWord 0 13
theorem init0_13 : initialOK (boxAt 0 13) (cachedGrid 0 13) base0_13 = true ∧
    basicTree 0 13 base0_13 = true := by constructor <;> decide +kernel
theorem prep0_13 : Prepared 0 13 := Or.inr ⟨base0_13,init0_13⟩
def base0_14 : Nat := baseWord 0 14
theorem init0_14 : initialOK (boxAt 0 14) (cachedGrid 0 14) base0_14 = true ∧
    basicTree 0 14 base0_14 = true := by constructor <;> decide +kernel
theorem prep0_14 : Prepared 0 14 := Or.inr ⟨base0_14,init0_14⟩
def base0_15 : Nat := baseWord 0 15
theorem init0_15 : initialOK (boxAt 0 15) (cachedGrid 0 15) base0_15 = true ∧
    basicTree 0 15 base0_15 = true := by constructor <;> decide +kernel
theorem prep0_15 : Prepared 0 15 := Or.inr ⟨base0_15,init0_15⟩
def base0_16 : Nat := baseWord 0 16
theorem init0_16 : initialOK (boxAt 0 16) (cachedGrid 0 16) base0_16 = true ∧
    basicTree 0 16 base0_16 = true := by constructor <;> decide +kernel
theorem prep0_16 : Prepared 0 16 := Or.inr ⟨base0_16,init0_16⟩
def base0_17 : Nat := baseWord 0 17
theorem init0_17 : initialOK (boxAt 0 17) (cachedGrid 0 17) base0_17 = true ∧
    basicTree 0 17 base0_17 = true := by constructor <;> decide +kernel
theorem prep0_17 : Prepared 0 17 := Or.inr ⟨base0_17,init0_17⟩
def base0_18 : Nat := baseWord 0 18
theorem init0_18 : initialOK (boxAt 0 18) (cachedGrid 0 18) base0_18 = true ∧
    basicTree 0 18 base0_18 = true := by constructor <;> decide +kernel
theorem prep0_18 : Prepared 0 18 := Or.inr ⟨base0_18,init0_18⟩
def base0_19 : Nat := baseWord 0 19
theorem init0_19 : initialOK (boxAt 0 19) (cachedGrid 0 19) base0_19 = true ∧
    basicTree 0 19 base0_19 = true := by constructor <;> decide +kernel
theorem prep0_19 : Prepared 0 19 := Or.inr ⟨base0_19,init0_19⟩
def base0_20 : Nat := baseWord 0 20
theorem init0_20 : initialOK (boxAt 0 20) (cachedGrid 0 20) base0_20 = true ∧
    basicTree 0 20 base0_20 = true := by constructor <;> decide +kernel
theorem prep0_20 : Prepared 0 20 := Or.inr ⟨base0_20,init0_20⟩
def base0_21 : Nat := baseWord 0 21
theorem init0_21 : initialOK (boxAt 0 21) (cachedGrid 0 21) base0_21 = true ∧
    basicTree 0 21 base0_21 = true := by constructor <;> decide +kernel
theorem prep0_21 : Prepared 0 21 := Or.inr ⟨base0_21,init0_21⟩
def base0_22 : Nat := baseWord 0 22
theorem init0_22 : initialOK (boxAt 0 22) (cachedGrid 0 22) base0_22 = true ∧
    basicTree 0 22 base0_22 = true := by constructor <;> decide +kernel
theorem prep0_22 : Prepared 0 22 := Or.inr ⟨base0_22,init0_22⟩
def base0_23 : Nat := baseWord 0 23
theorem init0_23 : initialOK (boxAt 0 23) (cachedGrid 0 23) base0_23 = true ∧
    basicTree 0 23 base0_23 = true := by constructor <;> decide +kernel
theorem prep0_23 : Prepared 0 23 := Or.inr ⟨base0_23,init0_23⟩
def base0_24 : Nat := baseWord 0 24
theorem init0_24 : initialOK (boxAt 0 24) (cachedGrid 0 24) base0_24 = true ∧
    basicTree 0 24 base0_24 = true := by constructor <;> decide +kernel
theorem prep0_24 : Prepared 0 24 := Or.inr ⟨base0_24,init0_24⟩
theorem prep0_25 : Prepared 0 25 := Or.inl (by decide +kernel)
theorem prep0_26 : Prepared 0 26 := Or.inl (by decide +kernel)
theorem prep0_27 : Prepared 0 27 := Or.inl (by decide +kernel)
theorem prep0_28 : Prepared 0 28 := Or.inl (by decide +kernel)
theorem prep0_29 : Prepared 0 29 := Or.inl (by decide +kernel)
theorem prep0_30 : Prepared 0 30 := Or.inl (by decide +kernel)
theorem prep0_31 : Prepared 0 31 := Or.inl (by decide +kernel)
theorem prep0_32 : Prepared 0 32 := Or.inl (by decide +kernel)
theorem prep0_33 : Prepared 0 33 := Or.inl (by decide +kernel)
theorem prep0_34 : Prepared 0 34 := Or.inl (by decide +kernel)
theorem prep0_35 : Prepared 0 35 := Or.inl (by decide +kernel)
theorem prep0_36 : Prepared 0 36 := Or.inl (by decide +kernel)
theorem prep0_37 : Prepared 0 37 := Or.inl (by decide +kernel)
theorem prep0_38 : Prepared 0 38 := Or.inl (by decide +kernel)
theorem prep0_39 : Prepared 0 39 := Or.inl (by decide +kernel)
def base0_40 : Nat := baseWord 0 40
theorem init0_40 : initialOK (boxAt 0 40) (cachedGrid 0 40) base0_40 = true ∧
    basicTree 0 40 base0_40 = true := by constructor <;> decide +kernel
theorem prep0_40 : Prepared 0 40 := Or.inr ⟨base0_40,init0_40⟩
def base0_41 : Nat := baseWord 0 41
theorem init0_41 : initialOK (boxAt 0 41) (cachedGrid 0 41) base0_41 = true ∧
    basicTree 0 41 base0_41 = true := by constructor <;> decide +kernel
theorem prep0_41 : Prepared 0 41 := Or.inr ⟨base0_41,init0_41⟩
def base0_42 : Nat := baseWord 0 42
theorem init0_42 : initialOK (boxAt 0 42) (cachedGrid 0 42) base0_42 = true ∧
    basicTree 0 42 base0_42 = true := by constructor <;> decide +kernel
theorem prep0_42 : Prepared 0 42 := Or.inr ⟨base0_42,init0_42⟩
def base0_43 : Nat := baseWord 0 43
theorem init0_43 : initialOK (boxAt 0 43) (cachedGrid 0 43) base0_43 = true ∧
    basicTree 0 43 base0_43 = true := by constructor <;> decide +kernel
theorem prep0_43 : Prepared 0 43 := Or.inr ⟨base0_43,init0_43⟩
def base0_44 : Nat := baseWord 0 44
theorem init0_44 : initialOK (boxAt 0 44) (cachedGrid 0 44) base0_44 = true ∧
    basicTree 0 44 base0_44 = true := by constructor <;> decide +kernel
theorem prep0_44 : Prepared 0 44 := Or.inr ⟨base0_44,init0_44⟩
def base0_45 : Nat := baseWord 0 45
theorem init0_45 : initialOK (boxAt 0 45) (cachedGrid 0 45) base0_45 = true ∧
    basicTree 0 45 base0_45 = true := by constructor <;> decide +kernel
theorem prep0_45 : Prepared 0 45 := Or.inr ⟨base0_45,init0_45⟩
def base0_46 : Nat := baseWord 0 46
theorem init0_46 : initialOK (boxAt 0 46) (cachedGrid 0 46) base0_46 = true ∧
    basicTree 0 46 base0_46 = true := by constructor <;> decide +kernel
theorem prep0_46 : Prepared 0 46 := Or.inr ⟨base0_46,init0_46⟩
def base0_47 : Nat := baseWord 0 47
theorem init0_47 : initialOK (boxAt 0 47) (cachedGrid 0 47) base0_47 = true ∧
    basicTree 0 47 base0_47 = true := by constructor <;> decide +kernel
theorem prep0_47 : Prepared 0 47 := Or.inr ⟨base0_47,init0_47⟩
def base0_48 : Nat := baseWord 0 48
theorem init0_48 : initialOK (boxAt 0 48) (cachedGrid 0 48) base0_48 = true ∧
    basicTree 0 48 base0_48 = true := by constructor <;> decide +kernel
theorem prep0_48 : Prepared 0 48 := Or.inr ⟨base0_48,init0_48⟩
def base0_49 : Nat := baseWord 0 49
theorem init0_49 : initialOK (boxAt 0 49) (cachedGrid 0 49) base0_49 = true ∧
    basicTree 0 49 base0_49 = true := by constructor <;> decide +kernel
theorem prep0_49 : Prepared 0 49 := Or.inr ⟨base0_49,init0_49⟩

theorem prep0 : ∀ j < 50, Prepared 0 j := by
  have h : Segment (Prepared 0) 0 50 :=
    ⟨prep0_0, prep0_1, prep0_2, prep0_3, prep0_4,
     prep0_5, prep0_6, prep0_7, prep0_8, prep0_9,
     prep0_10, prep0_11, prep0_12, prep0_13, prep0_14,
     prep0_15, prep0_16, prep0_17, prep0_18, prep0_19,
     prep0_20, prep0_21, prep0_22, prep0_23, prep0_24,
     prep0_25, prep0_26, prep0_27, prep0_28, prep0_29,
     prep0_30, prep0_31, prep0_32, prep0_33, prep0_34,
     prep0_35, prep0_36, prep0_37, prep0_38, prep0_39,
     prep0_40, prep0_41, prep0_42, prep0_43, prep0_44,
     prep0_45, prep0_46, prep0_47, prep0_48, prep0_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
