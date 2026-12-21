import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base83_0 : Nat := baseWord 83 0
theorem init83_0 : initialOK (boxAt 83 0) (cachedGrid 83 0) base83_0 = true ∧
    basicTree 83 0 base83_0 = true := by
  have h : (initialOK (boxAt 83 0) (cachedGrid 83 0) base83_0 &&
      basicTree 83 0 base83_0) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_0 : Prepared 83 0 := Or.inr ⟨base83_0,init83_0⟩
def base83_1 : Nat := baseWord 83 1
theorem init83_1 : initialOK (boxAt 83 1) (cachedGrid 83 1) base83_1 = true ∧
    basicTree 83 1 base83_1 = true := by
  have h : (initialOK (boxAt 83 1) (cachedGrid 83 1) base83_1 &&
      basicTree 83 1 base83_1) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_1 : Prepared 83 1 := Or.inr ⟨base83_1,init83_1⟩
def base83_2 : Nat := baseWord 83 2
theorem init83_2 : initialOK (boxAt 83 2) (cachedGrid 83 2) base83_2 = true ∧
    basicTree 83 2 base83_2 = true := by
  have h : (initialOK (boxAt 83 2) (cachedGrid 83 2) base83_2 &&
      basicTree 83 2 base83_2) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_2 : Prepared 83 2 := Or.inr ⟨base83_2,init83_2⟩
def base83_3 : Nat := baseWord 83 3
theorem init83_3 : initialOK (boxAt 83 3) (cachedGrid 83 3) base83_3 = true ∧
    basicTree 83 3 base83_3 = true := by
  have h : (initialOK (boxAt 83 3) (cachedGrid 83 3) base83_3 &&
      basicTree 83 3 base83_3) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_3 : Prepared 83 3 := Or.inr ⟨base83_3,init83_3⟩
def base83_4 : Nat := baseWord 83 4
theorem init83_4 : initialOK (boxAt 83 4) (cachedGrid 83 4) base83_4 = true ∧
    basicTree 83 4 base83_4 = true := by
  have h : (initialOK (boxAt 83 4) (cachedGrid 83 4) base83_4 &&
      basicTree 83 4 base83_4) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_4 : Prepared 83 4 := Or.inr ⟨base83_4,init83_4⟩
def base83_5 : Nat := baseWord 83 5
theorem init83_5 : initialOK (boxAt 83 5) (cachedGrid 83 5) base83_5 = true ∧
    basicTree 83 5 base83_5 = true := by
  have h : (initialOK (boxAt 83 5) (cachedGrid 83 5) base83_5 &&
      basicTree 83 5 base83_5) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_5 : Prepared 83 5 := Or.inr ⟨base83_5,init83_5⟩
def base83_6 : Nat := baseWord 83 6
theorem init83_6 : initialOK (boxAt 83 6) (cachedGrid 83 6) base83_6 = true ∧
    basicTree 83 6 base83_6 = true := by
  have h : (initialOK (boxAt 83 6) (cachedGrid 83 6) base83_6 &&
      basicTree 83 6 base83_6) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_6 : Prepared 83 6 := Or.inr ⟨base83_6,init83_6⟩
def base83_7 : Nat := baseWord 83 7
theorem init83_7 : initialOK (boxAt 83 7) (cachedGrid 83 7) base83_7 = true ∧
    basicTree 83 7 base83_7 = true := by
  have h : (initialOK (boxAt 83 7) (cachedGrid 83 7) base83_7 &&
      basicTree 83 7 base83_7) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_7 : Prepared 83 7 := Or.inr ⟨base83_7,init83_7⟩
def base83_8 : Nat := baseWord 83 8
theorem init83_8 : initialOK (boxAt 83 8) (cachedGrid 83 8) base83_8 = true ∧
    basicTree 83 8 base83_8 = true := by
  have h : (initialOK (boxAt 83 8) (cachedGrid 83 8) base83_8 &&
      basicTree 83 8 base83_8) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_8 : Prepared 83 8 := Or.inr ⟨base83_8,init83_8⟩
def base83_9 : Nat := baseWord 83 9
theorem init83_9 : initialOK (boxAt 83 9) (cachedGrid 83 9) base83_9 = true ∧
    basicTree 83 9 base83_9 = true := by
  have h : (initialOK (boxAt 83 9) (cachedGrid 83 9) base83_9 &&
      basicTree 83 9 base83_9) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_9 : Prepared 83 9 := Or.inr ⟨base83_9,init83_9⟩
def base83_10 : Nat := baseWord 83 10
theorem init83_10 : initialOK (boxAt 83 10) (cachedGrid 83 10) base83_10 = true ∧
    basicTree 83 10 base83_10 = true := by
  have h : (initialOK (boxAt 83 10) (cachedGrid 83 10) base83_10 &&
      basicTree 83 10 base83_10) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_10 : Prepared 83 10 := Or.inr ⟨base83_10,init83_10⟩
def base83_11 : Nat := baseWord 83 11
theorem init83_11 : initialOK (boxAt 83 11) (cachedGrid 83 11) base83_11 = true ∧
    basicTree 83 11 base83_11 = true := by
  have h : (initialOK (boxAt 83 11) (cachedGrid 83 11) base83_11 &&
      basicTree 83 11 base83_11) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_11 : Prepared 83 11 := Or.inr ⟨base83_11,init83_11⟩
def base83_12 : Nat := baseWord 83 12
theorem init83_12 : initialOK (boxAt 83 12) (cachedGrid 83 12) base83_12 = true ∧
    basicTree 83 12 base83_12 = true := by
  have h : (initialOK (boxAt 83 12) (cachedGrid 83 12) base83_12 &&
      basicTree 83 12 base83_12) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_12 : Prepared 83 12 := Or.inr ⟨base83_12,init83_12⟩
def base83_13 : Nat := baseWord 83 13
theorem init83_13 : initialOK (boxAt 83 13) (cachedGrid 83 13) base83_13 = true ∧
    basicTree 83 13 base83_13 = true := by
  have h : (initialOK (boxAt 83 13) (cachedGrid 83 13) base83_13 &&
      basicTree 83 13 base83_13) = true := by
    rw [basicTree, treeAt_row 83 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep83_13 : Prepared 83 13 := Or.inr ⟨base83_13,init83_13⟩
theorem prep83_14 : Prepared 83 14 := Or.inl (by decide +kernel)
theorem prep83_15 : Prepared 83 15 := Or.inl (by decide +kernel)

end Stage8Universal.D512
