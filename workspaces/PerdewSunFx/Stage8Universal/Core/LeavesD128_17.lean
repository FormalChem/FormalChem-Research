import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_0 : Nat := baseWord 17 0
theorem prep17_0 : Prepared 17 0 :=
  prepared 17 0 base17_0 (by decide +kernel) (by decide +kernel)
def base17_1 : Nat := baseWord 17 1
theorem prep17_1 : Prepared 17 1 :=
  prepared 17 1 base17_1 (by decide +kernel) (by decide +kernel)
def base17_2 : Nat := baseWord 17 2
theorem prep17_2 : Prepared 17 2 :=
  prepared 17 2 base17_2 (by decide +kernel) (by decide +kernel)
def base17_3 : Nat := baseWord 17 3
theorem prep17_3 : Prepared 17 3 :=
  prepared 17 3 base17_3 (by decide +kernel) (by decide +kernel)
def base17_4 : Nat := baseWord 17 4
theorem prep17_4 : Prepared 17 4 :=
  prepared 17 4 base17_4 (by decide +kernel) (by decide +kernel)
def base17_5 : Nat := baseWord 17 5
theorem prep17_5 : Prepared 17 5 :=
  prepared 17 5 base17_5 (by decide +kernel) (by decide +kernel)
def base17_6 : Nat := baseWord 17 6
theorem prep17_6 : Prepared 17 6 :=
  prepared 17 6 base17_6 (by decide +kernel) (by decide +kernel)
def base17_7 : Nat := baseWord 17 7
theorem prep17_7 : Prepared 17 7 :=
  prepared 17 7 base17_7 (by decide +kernel) (by decide +kernel)
def base17_8 : Nat := baseWord 17 8
theorem prep17_8 : Prepared 17 8 :=
  prepared 17 8 base17_8 (by decide +kernel) (by decide +kernel)
def base17_9 : Nat := baseWord 17 9
theorem prep17_9 : Prepared 17 9 :=
  prepared 17 9 base17_9 (by decide +kernel) (by decide +kernel)
def base17_10 : Nat := baseWord 17 10
theorem prep17_10 : Prepared 17 10 :=
  prepared 17 10 base17_10 (by decide +kernel) (by decide +kernel)
def base17_11 : Nat := baseWord 17 11
theorem prep17_11 : Prepared 17 11 :=
  prepared 17 11 base17_11 (by decide +kernel) (by decide +kernel)
def base17_12 : Nat := baseWord 17 12
theorem prep17_12 : Prepared 17 12 :=
  prepared 17 12 base17_12 (by decide +kernel) (by decide +kernel)
def base17_13 : Nat := baseWord 17 13
theorem prep17_13 : Prepared 17 13 :=
  prepared 17 13 base17_13 (by decide +kernel) (by decide +kernel)
theorem prep17_14 : Prepared 17 14 := Or.inl (by decide +kernel)
theorem prep17_15 : Prepared 17 15 := Or.inl (by decide +kernel)
theorem prep17_16 : Prepared 17 16 := Or.inl (by decide +kernel)
theorem prep17_17 : Prepared 17 17 := Or.inl (by decide +kernel)
theorem prep17_18 : Prepared 17 18 := Or.inl (by decide +kernel)
theorem prep17_19 : Prepared 17 19 := Or.inl (by decide +kernel)
theorem prep17_20 : Prepared 17 20 := Or.inl (by decide +kernel)
theorem prep17_21 : Prepared 17 21 := Or.inl (by decide +kernel)
theorem prep17_22 : Prepared 17 22 := Or.inl (by decide +kernel)
theorem prep17_23 : Prepared 17 23 := Or.inl (by decide +kernel)
theorem prep17_24 : Prepared 17 24 := Or.inl (by decide +kernel)
theorem prep17_25 : Prepared 17 25 := Or.inl (by decide +kernel)
theorem prep17_26 : Prepared 17 26 := Or.inl (by decide +kernel)
theorem prep17_27 : Prepared 17 27 := Or.inl (by decide +kernel)
theorem prep17_28 : Prepared 17 28 := Or.inl (by decide +kernel)
theorem prep17_29 : Prepared 17 29 := Or.inl (by decide +kernel)
theorem prep17_30 : Prepared 17 30 := Or.inl (by decide +kernel)
theorem prep17_31 : Prepared 17 31 := Or.inl (by decide +kernel)
theorem prep17_32 : Prepared 17 32 := Or.inl (by decide +kernel)
theorem prep17_33 : Prepared 17 33 := Or.inl (by decide +kernel)
theorem prep17_34 : Prepared 17 34 := Or.inl (by decide +kernel)
theorem prep17_35 : Prepared 17 35 := Or.inl (by decide +kernel)
theorem prep17_36 : Prepared 17 36 := Or.inl (by decide +kernel)
theorem prep17_37 : Prepared 17 37 := Or.inl (by decide +kernel)
theorem prep17_38 : Prepared 17 38 := Or.inl (by decide +kernel)
theorem prep17_39 : Prepared 17 39 := Or.inl (by decide +kernel)
theorem prep17_40 : Prepared 17 40 := Or.inl (by decide +kernel)
theorem prep17_41 : Prepared 17 41 := Or.inl (by decide +kernel)
theorem prep17_42 : Prepared 17 42 := Or.inl (by decide +kernel)
theorem prep17_43 : Prepared 17 43 := Or.inl (by decide +kernel)
theorem prep17_44 : Prepared 17 44 := Or.inl (by decide +kernel)
theorem prep17_45 : Prepared 17 45 := Or.inl (by decide +kernel)
theorem prep17_46 : Prepared 17 46 := Or.inl (by decide +kernel)
theorem prep17_47 : Prepared 17 47 := Or.inl (by decide +kernel)
theorem prep17_48 : Prepared 17 48 := Or.inl (by decide +kernel)
theorem prep17_49 : Prepared 17 49 := Or.inl (by decide +kernel)

theorem prep17 : ∀ j < 50, Prepared 17 j := by
  have h : Segment (Prepared 17) 0 50 :=
    ⟨prep17_0, prep17_1, prep17_2, prep17_3, prep17_4,
     prep17_5, prep17_6, prep17_7, prep17_8, prep17_9,
     prep17_10, prep17_11, prep17_12, prep17_13, prep17_14,
     prep17_15, prep17_16, prep17_17, prep17_18, prep17_19,
     prep17_20, prep17_21, prep17_22, prep17_23, prep17_24,
     prep17_25, prep17_26, prep17_27, prep17_28, prep17_29,
     prep17_30, prep17_31, prep17_32, prep17_33, prep17_34,
     prep17_35, prep17_36, prep17_37, prep17_38, prep17_39,
     prep17_40, prep17_41, prep17_42, prep17_43, prep17_44,
     prep17_45, prep17_46, prep17_47, prep17_48, prep17_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
