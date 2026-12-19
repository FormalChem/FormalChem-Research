import Stage8Universal.Core.BaseWord

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_0 : Nat := baseWord 16 0
theorem prep16_0 : Prepared 16 0 :=
  prepared 16 0 base16_0 (by decide +kernel) (by decide +kernel)
def base16_1 : Nat := baseWord 16 1
theorem prep16_1 : Prepared 16 1 :=
  prepared 16 1 base16_1 (by decide +kernel) (by decide +kernel)
def base16_2 : Nat := baseWord 16 2
theorem prep16_2 : Prepared 16 2 :=
  prepared 16 2 base16_2 (by decide +kernel) (by decide +kernel)
def base16_3 : Nat := baseWord 16 3
theorem prep16_3 : Prepared 16 3 :=
  prepared 16 3 base16_3 (by decide +kernel) (by decide +kernel)
def base16_4 : Nat := baseWord 16 4
theorem prep16_4 : Prepared 16 4 :=
  prepared 16 4 base16_4 (by decide +kernel) (by decide +kernel)
def base16_5 : Nat := baseWord 16 5
theorem prep16_5 : Prepared 16 5 :=
  prepared 16 5 base16_5 (by decide +kernel) (by decide +kernel)
def base16_6 : Nat := baseWord 16 6
theorem prep16_6 : Prepared 16 6 :=
  prepared 16 6 base16_6 (by decide +kernel) (by decide +kernel)
def base16_7 : Nat := baseWord 16 7
theorem prep16_7 : Prepared 16 7 :=
  prepared 16 7 base16_7 (by decide +kernel) (by decide +kernel)
def base16_8 : Nat := baseWord 16 8
theorem prep16_8 : Prepared 16 8 :=
  prepared 16 8 base16_8 (by decide +kernel) (by decide +kernel)
def base16_9 : Nat := baseWord 16 9
theorem prep16_9 : Prepared 16 9 :=
  prepared 16 9 base16_9 (by decide +kernel) (by decide +kernel)
def base16_10 : Nat := baseWord 16 10
theorem prep16_10 : Prepared 16 10 :=
  prepared 16 10 base16_10 (by decide +kernel) (by decide +kernel)
def base16_11 : Nat := baseWord 16 11
theorem prep16_11 : Prepared 16 11 :=
  prepared 16 11 base16_11 (by decide +kernel) (by decide +kernel)
def base16_12 : Nat := baseWord 16 12
theorem prep16_12 : Prepared 16 12 :=
  prepared 16 12 base16_12 (by decide +kernel) (by decide +kernel)
def base16_13 : Nat := baseWord 16 13
theorem prep16_13 : Prepared 16 13 :=
  prepared 16 13 base16_13 (by decide +kernel) (by decide +kernel)
def base16_14 : Nat := baseWord 16 14
theorem prep16_14 : Prepared 16 14 :=
  prepared 16 14 base16_14 (by decide +kernel) (by decide +kernel)
def base16_15 : Nat := baseWord 16 15
theorem prep16_15 : Prepared 16 15 :=
  prepared 16 15 base16_15 (by decide +kernel) (by decide +kernel)
theorem prep16_16 : Prepared 16 16 := Or.inl (by decide +kernel)
theorem prep16_17 : Prepared 16 17 := Or.inl (by decide +kernel)
theorem prep16_18 : Prepared 16 18 := Or.inl (by decide +kernel)
theorem prep16_19 : Prepared 16 19 := Or.inl (by decide +kernel)
theorem prep16_20 : Prepared 16 20 := Or.inl (by decide +kernel)
theorem prep16_21 : Prepared 16 21 := Or.inl (by decide +kernel)
theorem prep16_22 : Prepared 16 22 := Or.inl (by decide +kernel)
theorem prep16_23 : Prepared 16 23 := Or.inl (by decide +kernel)
theorem prep16_24 : Prepared 16 24 := Or.inl (by decide +kernel)
theorem prep16_25 : Prepared 16 25 := Or.inl (by decide +kernel)
theorem prep16_26 : Prepared 16 26 := Or.inl (by decide +kernel)
theorem prep16_27 : Prepared 16 27 := Or.inl (by decide +kernel)
theorem prep16_28 : Prepared 16 28 := Or.inl (by decide +kernel)
theorem prep16_29 : Prepared 16 29 := Or.inl (by decide +kernel)
theorem prep16_30 : Prepared 16 30 := Or.inl (by decide +kernel)
theorem prep16_31 : Prepared 16 31 := Or.inl (by decide +kernel)
theorem prep16_32 : Prepared 16 32 := Or.inl (by decide +kernel)
theorem prep16_33 : Prepared 16 33 := Or.inl (by decide +kernel)
theorem prep16_34 : Prepared 16 34 := Or.inl (by decide +kernel)
theorem prep16_35 : Prepared 16 35 := Or.inl (by decide +kernel)
theorem prep16_36 : Prepared 16 36 := Or.inl (by decide +kernel)
theorem prep16_37 : Prepared 16 37 := Or.inl (by decide +kernel)
theorem prep16_38 : Prepared 16 38 := Or.inl (by decide +kernel)
theorem prep16_39 : Prepared 16 39 := Or.inl (by decide +kernel)
theorem prep16_40 : Prepared 16 40 := Or.inl (by decide +kernel)
theorem prep16_41 : Prepared 16 41 := Or.inl (by decide +kernel)
theorem prep16_42 : Prepared 16 42 := Or.inl (by decide +kernel)
theorem prep16_43 : Prepared 16 43 := Or.inl (by decide +kernel)
theorem prep16_44 : Prepared 16 44 := Or.inl (by decide +kernel)
theorem prep16_45 : Prepared 16 45 := Or.inl (by decide +kernel)
theorem prep16_46 : Prepared 16 46 := Or.inl (by decide +kernel)
theorem prep16_47 : Prepared 16 47 := Or.inl (by decide +kernel)
theorem prep16_48 : Prepared 16 48 := Or.inl (by decide +kernel)
theorem prep16_49 : Prepared 16 49 := Or.inl (by decide +kernel)

theorem prep16 : ∀ j < 50, Prepared 16 j := by
  have h : Segment (Prepared 16) 0 50 :=
    ⟨prep16_0, prep16_1, prep16_2, prep16_3, prep16_4,
     prep16_5, prep16_6, prep16_7, prep16_8, prep16_9,
     prep16_10, prep16_11, prep16_12, prep16_13, prep16_14,
     prep16_15, prep16_16, prep16_17, prep16_18, prep16_19,
     prep16_20, prep16_21, prep16_22, prep16_23, prep16_24,
     prep16_25, prep16_26, prep16_27, prep16_28, prep16_29,
     prep16_30, prep16_31, prep16_32, prep16_33, prep16_34,
     prep16_35, prep16_36, prep16_37, prep16_38, prep16_39,
     prep16_40, prep16_41, prep16_42, prep16_43, prep16_44,
     prep16_45, prep16_46, prep16_47, prep16_48, prep16_49, True.intro⟩
  exact fun j hj => fromSegment h j (Nat.zero_le _) hj

end Stage8Universal.D128
