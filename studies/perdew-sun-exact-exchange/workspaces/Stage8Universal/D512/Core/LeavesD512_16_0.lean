import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_0 : Nat := baseWord 16 0
theorem init16_0 : initialOK (boxAt 16 0) (cachedGrid 16 0) base16_0 = true ∧
    basicTree 16 0 base16_0 = true := by
  have h : (initialOK (boxAt 16 0) (cachedGrid 16 0) base16_0 &&
      basicTree 16 0 base16_0) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_0 : Prepared 16 0 := Or.inr ⟨base16_0,init16_0⟩
def base16_1 : Nat := baseWord 16 1
theorem init16_1 : initialOK (boxAt 16 1) (cachedGrid 16 1) base16_1 = true ∧
    basicTree 16 1 base16_1 = true := by
  have h : (initialOK (boxAt 16 1) (cachedGrid 16 1) base16_1 &&
      basicTree 16 1 base16_1) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_1 : Prepared 16 1 := Or.inr ⟨base16_1,init16_1⟩
def base16_2 : Nat := baseWord 16 2
theorem init16_2 : initialOK (boxAt 16 2) (cachedGrid 16 2) base16_2 = true ∧
    basicTree 16 2 base16_2 = true := by
  have h : (initialOK (boxAt 16 2) (cachedGrid 16 2) base16_2 &&
      basicTree 16 2 base16_2) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_2 : Prepared 16 2 := Or.inr ⟨base16_2,init16_2⟩
def base16_3 : Nat := baseWord 16 3
theorem init16_3 : initialOK (boxAt 16 3) (cachedGrid 16 3) base16_3 = true ∧
    basicTree 16 3 base16_3 = true := by
  have h : (initialOK (boxAt 16 3) (cachedGrid 16 3) base16_3 &&
      basicTree 16 3 base16_3) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_3 : Prepared 16 3 := Or.inr ⟨base16_3,init16_3⟩
def base16_4 : Nat := baseWord 16 4
theorem init16_4 : initialOK (boxAt 16 4) (cachedGrid 16 4) base16_4 = true ∧
    basicTree 16 4 base16_4 = true := by
  have h : (initialOK (boxAt 16 4) (cachedGrid 16 4) base16_4 &&
      basicTree 16 4 base16_4) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_4 : Prepared 16 4 := Or.inr ⟨base16_4,init16_4⟩
def base16_5 : Nat := baseWord 16 5
theorem init16_5 : initialOK (boxAt 16 5) (cachedGrid 16 5) base16_5 = true ∧
    basicTree 16 5 base16_5 = true := by
  have h : (initialOK (boxAt 16 5) (cachedGrid 16 5) base16_5 &&
      basicTree 16 5 base16_5) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_5 : Prepared 16 5 := Or.inr ⟨base16_5,init16_5⟩
def base16_6 : Nat := baseWord 16 6
theorem init16_6 : initialOK (boxAt 16 6) (cachedGrid 16 6) base16_6 = true ∧
    basicTree 16 6 base16_6 = true := by
  have h : (initialOK (boxAt 16 6) (cachedGrid 16 6) base16_6 &&
      basicTree 16 6 base16_6) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_6 : Prepared 16 6 := Or.inr ⟨base16_6,init16_6⟩
def base16_7 : Nat := baseWord 16 7
theorem init16_7 : initialOK (boxAt 16 7) (cachedGrid 16 7) base16_7 = true ∧
    basicTree 16 7 base16_7 = true := by
  have h : (initialOK (boxAt 16 7) (cachedGrid 16 7) base16_7 &&
      basicTree 16 7 base16_7) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_7 : Prepared 16 7 := Or.inr ⟨base16_7,init16_7⟩
def base16_8 : Nat := baseWord 16 8
theorem init16_8 : initialOK (boxAt 16 8) (cachedGrid 16 8) base16_8 = true ∧
    basicTree 16 8 base16_8 = true := by
  have h : (initialOK (boxAt 16 8) (cachedGrid 16 8) base16_8 &&
      basicTree 16 8 base16_8) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_8 : Prepared 16 8 := Or.inr ⟨base16_8,init16_8⟩
def base16_9 : Nat := baseWord 16 9
theorem init16_9 : initialOK (boxAt 16 9) (cachedGrid 16 9) base16_9 = true ∧
    basicTree 16 9 base16_9 = true := by
  have h : (initialOK (boxAt 16 9) (cachedGrid 16 9) base16_9 &&
      basicTree 16 9 base16_9) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_9 : Prepared 16 9 := Or.inr ⟨base16_9,init16_9⟩
def base16_10 : Nat := baseWord 16 10
theorem init16_10 : initialOK (boxAt 16 10) (cachedGrid 16 10) base16_10 = true ∧
    basicTree 16 10 base16_10 = true := by
  have h : (initialOK (boxAt 16 10) (cachedGrid 16 10) base16_10 &&
      basicTree 16 10 base16_10) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_10 : Prepared 16 10 := Or.inr ⟨base16_10,init16_10⟩
def base16_11 : Nat := baseWord 16 11
theorem init16_11 : initialOK (boxAt 16 11) (cachedGrid 16 11) base16_11 = true ∧
    basicTree 16 11 base16_11 = true := by
  have h : (initialOK (boxAt 16 11) (cachedGrid 16 11) base16_11 &&
      basicTree 16 11 base16_11) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_11 : Prepared 16 11 := Or.inr ⟨base16_11,init16_11⟩
def base16_12 : Nat := baseWord 16 12
theorem init16_12 : initialOK (boxAt 16 12) (cachedGrid 16 12) base16_12 = true ∧
    basicTree 16 12 base16_12 = true := by
  have h : (initialOK (boxAt 16 12) (cachedGrid 16 12) base16_12 &&
      basicTree 16 12 base16_12) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_12 : Prepared 16 12 := Or.inr ⟨base16_12,init16_12⟩
def base16_13 : Nat := baseWord 16 13
theorem init16_13 : initialOK (boxAt 16 13) (cachedGrid 16 13) base16_13 = true ∧
    basicTree 16 13 base16_13 = true := by
  have h : (initialOK (boxAt 16 13) (cachedGrid 16 13) base16_13 &&
      basicTree 16 13 base16_13) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_13 : Prepared 16 13 := Or.inr ⟨base16_13,init16_13⟩
def base16_14 : Nat := baseWord 16 14
theorem init16_14 : initialOK (boxAt 16 14) (cachedGrid 16 14) base16_14 = true ∧
    basicTree 16 14 base16_14 = true := by
  have h : (initialOK (boxAt 16 14) (cachedGrid 16 14) base16_14 &&
      basicTree 16 14 base16_14) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_14 : Prepared 16 14 := Or.inr ⟨base16_14,init16_14⟩
def base16_15 : Nat := baseWord 16 15
theorem init16_15 : initialOK (boxAt 16 15) (cachedGrid 16 15) base16_15 = true ∧
    basicTree 16 15 base16_15 = true := by
  have h : (initialOK (boxAt 16 15) (cachedGrid 16 15) base16_15 &&
      basicTree 16 15 base16_15) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_15 : Prepared 16 15 := Or.inr ⟨base16_15,init16_15⟩

end Stage8Universal.D512
