import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_0 : Nat := baseWord 0 0
theorem init0_0 : initialOK (boxAt 0 0) (cachedGrid 0 0) base0_0 = true ∧
    basicTree 0 0 base0_0 = true := by
  have h : (initialOK (boxAt 0 0) (cachedGrid 0 0) base0_0 &&
      basicTree 0 0 base0_0) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_0 : Prepared 0 0 := Or.inr ⟨base0_0,init0_0⟩
def base0_1 : Nat := baseWord 0 1
theorem init0_1 : initialOK (boxAt 0 1) (cachedGrid 0 1) base0_1 = true ∧
    basicTree 0 1 base0_1 = true := by
  have h : (initialOK (boxAt 0 1) (cachedGrid 0 1) base0_1 &&
      basicTree 0 1 base0_1) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_1 : Prepared 0 1 := Or.inr ⟨base0_1,init0_1⟩
def base0_2 : Nat := baseWord 0 2
theorem init0_2 : initialOK (boxAt 0 2) (cachedGrid 0 2) base0_2 = true ∧
    basicTree 0 2 base0_2 = true := by
  have h : (initialOK (boxAt 0 2) (cachedGrid 0 2) base0_2 &&
      basicTree 0 2 base0_2) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_2 : Prepared 0 2 := Or.inr ⟨base0_2,init0_2⟩
def base0_3 : Nat := baseWord 0 3
theorem init0_3 : initialOK (boxAt 0 3) (cachedGrid 0 3) base0_3 = true ∧
    basicTree 0 3 base0_3 = true := by
  have h : (initialOK (boxAt 0 3) (cachedGrid 0 3) base0_3 &&
      basicTree 0 3 base0_3) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_3 : Prepared 0 3 := Or.inr ⟨base0_3,init0_3⟩
def base0_4 : Nat := baseWord 0 4
theorem init0_4 : initialOK (boxAt 0 4) (cachedGrid 0 4) base0_4 = true ∧
    basicTree 0 4 base0_4 = true := by
  have h : (initialOK (boxAt 0 4) (cachedGrid 0 4) base0_4 &&
      basicTree 0 4 base0_4) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_4 : Prepared 0 4 := Or.inr ⟨base0_4,init0_4⟩
def base0_5 : Nat := baseWord 0 5
theorem init0_5 : initialOK (boxAt 0 5) (cachedGrid 0 5) base0_5 = true ∧
    basicTree 0 5 base0_5 = true := by
  have h : (initialOK (boxAt 0 5) (cachedGrid 0 5) base0_5 &&
      basicTree 0 5 base0_5) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_5 : Prepared 0 5 := Or.inr ⟨base0_5,init0_5⟩
def base0_6 : Nat := baseWord 0 6
theorem init0_6 : initialOK (boxAt 0 6) (cachedGrid 0 6) base0_6 = true ∧
    basicTree 0 6 base0_6 = true := by
  have h : (initialOK (boxAt 0 6) (cachedGrid 0 6) base0_6 &&
      basicTree 0 6 base0_6) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_6 : Prepared 0 6 := Or.inr ⟨base0_6,init0_6⟩
def base0_7 : Nat := baseWord 0 7
theorem init0_7 : initialOK (boxAt 0 7) (cachedGrid 0 7) base0_7 = true ∧
    basicTree 0 7 base0_7 = true := by
  have h : (initialOK (boxAt 0 7) (cachedGrid 0 7) base0_7 &&
      basicTree 0 7 base0_7) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_7 : Prepared 0 7 := Or.inr ⟨base0_7,init0_7⟩
def base0_8 : Nat := baseWord 0 8
theorem init0_8 : initialOK (boxAt 0 8) (cachedGrid 0 8) base0_8 = true ∧
    basicTree 0 8 base0_8 = true := by
  have h : (initialOK (boxAt 0 8) (cachedGrid 0 8) base0_8 &&
      basicTree 0 8 base0_8) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_8 : Prepared 0 8 := Or.inr ⟨base0_8,init0_8⟩
def base0_9 : Nat := baseWord 0 9
theorem init0_9 : initialOK (boxAt 0 9) (cachedGrid 0 9) base0_9 = true ∧
    basicTree 0 9 base0_9 = true := by
  have h : (initialOK (boxAt 0 9) (cachedGrid 0 9) base0_9 &&
      basicTree 0 9 base0_9) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_9 : Prepared 0 9 := Or.inr ⟨base0_9,init0_9⟩
def base0_10 : Nat := baseWord 0 10
theorem init0_10 : initialOK (boxAt 0 10) (cachedGrid 0 10) base0_10 = true ∧
    basicTree 0 10 base0_10 = true := by
  have h : (initialOK (boxAt 0 10) (cachedGrid 0 10) base0_10 &&
      basicTree 0 10 base0_10) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_10 : Prepared 0 10 := Or.inr ⟨base0_10,init0_10⟩
def base0_11 : Nat := baseWord 0 11
theorem init0_11 : initialOK (boxAt 0 11) (cachedGrid 0 11) base0_11 = true ∧
    basicTree 0 11 base0_11 = true := by
  have h : (initialOK (boxAt 0 11) (cachedGrid 0 11) base0_11 &&
      basicTree 0 11 base0_11) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_11 : Prepared 0 11 := Or.inr ⟨base0_11,init0_11⟩
def base0_12 : Nat := baseWord 0 12
theorem init0_12 : initialOK (boxAt 0 12) (cachedGrid 0 12) base0_12 = true ∧
    basicTree 0 12 base0_12 = true := by
  have h : (initialOK (boxAt 0 12) (cachedGrid 0 12) base0_12 &&
      basicTree 0 12 base0_12) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_12 : Prepared 0 12 := Or.inr ⟨base0_12,init0_12⟩
def base0_13 : Nat := baseWord 0 13
theorem init0_13 : initialOK (boxAt 0 13) (cachedGrid 0 13) base0_13 = true ∧
    basicTree 0 13 base0_13 = true := by
  have h : (initialOK (boxAt 0 13) (cachedGrid 0 13) base0_13 &&
      basicTree 0 13 base0_13) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_13 : Prepared 0 13 := Or.inr ⟨base0_13,init0_13⟩
def base0_14 : Nat := baseWord 0 14
theorem init0_14 : initialOK (boxAt 0 14) (cachedGrid 0 14) base0_14 = true ∧
    basicTree 0 14 base0_14 = true := by
  have h : (initialOK (boxAt 0 14) (cachedGrid 0 14) base0_14 &&
      basicTree 0 14 base0_14) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_14 : Prepared 0 14 := Or.inr ⟨base0_14,init0_14⟩
def base0_15 : Nat := baseWord 0 15
theorem init0_15 : initialOK (boxAt 0 15) (cachedGrid 0 15) base0_15 = true ∧
    basicTree 0 15 base0_15 = true := by
  have h : (initialOK (boxAt 0 15) (cachedGrid 0 15) base0_15 &&
      basicTree 0 15 base0_15) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_15 : Prepared 0 15 := Or.inr ⟨base0_15,init0_15⟩

end Stage8Universal.D512
