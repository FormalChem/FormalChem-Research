import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_0 : Nat := baseWord 30 0
theorem init30_0 : initialOK (boxAt 30 0) (cachedGrid 30 0) base30_0 = true ∧
    basicTree 30 0 base30_0 = true := by
  have h : (initialOK (boxAt 30 0) (cachedGrid 30 0) base30_0 &&
      basicTree 30 0 base30_0) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_0 : Prepared 30 0 := Or.inr ⟨base30_0,init30_0⟩
def base30_1 : Nat := baseWord 30 1
theorem init30_1 : initialOK (boxAt 30 1) (cachedGrid 30 1) base30_1 = true ∧
    basicTree 30 1 base30_1 = true := by
  have h : (initialOK (boxAt 30 1) (cachedGrid 30 1) base30_1 &&
      basicTree 30 1 base30_1) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_1 : Prepared 30 1 := Or.inr ⟨base30_1,init30_1⟩
def base30_2 : Nat := baseWord 30 2
theorem init30_2 : initialOK (boxAt 30 2) (cachedGrid 30 2) base30_2 = true ∧
    basicTree 30 2 base30_2 = true := by
  have h : (initialOK (boxAt 30 2) (cachedGrid 30 2) base30_2 &&
      basicTree 30 2 base30_2) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_2 : Prepared 30 2 := Or.inr ⟨base30_2,init30_2⟩
def base30_3 : Nat := baseWord 30 3
theorem init30_3 : initialOK (boxAt 30 3) (cachedGrid 30 3) base30_3 = true ∧
    basicTree 30 3 base30_3 = true := by
  have h : (initialOK (boxAt 30 3) (cachedGrid 30 3) base30_3 &&
      basicTree 30 3 base30_3) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_3 : Prepared 30 3 := Or.inr ⟨base30_3,init30_3⟩
def base30_4 : Nat := baseWord 30 4
theorem init30_4 : initialOK (boxAt 30 4) (cachedGrid 30 4) base30_4 = true ∧
    basicTree 30 4 base30_4 = true := by
  have h : (initialOK (boxAt 30 4) (cachedGrid 30 4) base30_4 &&
      basicTree 30 4 base30_4) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_4 : Prepared 30 4 := Or.inr ⟨base30_4,init30_4⟩
def base30_5 : Nat := baseWord 30 5
theorem init30_5 : initialOK (boxAt 30 5) (cachedGrid 30 5) base30_5 = true ∧
    basicTree 30 5 base30_5 = true := by
  have h : (initialOK (boxAt 30 5) (cachedGrid 30 5) base30_5 &&
      basicTree 30 5 base30_5) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_5 : Prepared 30 5 := Or.inr ⟨base30_5,init30_5⟩
def base30_6 : Nat := baseWord 30 6
theorem init30_6 : initialOK (boxAt 30 6) (cachedGrid 30 6) base30_6 = true ∧
    basicTree 30 6 base30_6 = true := by
  have h : (initialOK (boxAt 30 6) (cachedGrid 30 6) base30_6 &&
      basicTree 30 6 base30_6) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_6 : Prepared 30 6 := Or.inr ⟨base30_6,init30_6⟩
def base30_7 : Nat := baseWord 30 7
theorem init30_7 : initialOK (boxAt 30 7) (cachedGrid 30 7) base30_7 = true ∧
    basicTree 30 7 base30_7 = true := by
  have h : (initialOK (boxAt 30 7) (cachedGrid 30 7) base30_7 &&
      basicTree 30 7 base30_7) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_7 : Prepared 30 7 := Or.inr ⟨base30_7,init30_7⟩
def base30_8 : Nat := baseWord 30 8
theorem init30_8 : initialOK (boxAt 30 8) (cachedGrid 30 8) base30_8 = true ∧
    basicTree 30 8 base30_8 = true := by
  have h : (initialOK (boxAt 30 8) (cachedGrid 30 8) base30_8 &&
      basicTree 30 8 base30_8) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_8 : Prepared 30 8 := Or.inr ⟨base30_8,init30_8⟩
def base30_9 : Nat := baseWord 30 9
theorem init30_9 : initialOK (boxAt 30 9) (cachedGrid 30 9) base30_9 = true ∧
    basicTree 30 9 base30_9 = true := by
  have h : (initialOK (boxAt 30 9) (cachedGrid 30 9) base30_9 &&
      basicTree 30 9 base30_9) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_9 : Prepared 30 9 := Or.inr ⟨base30_9,init30_9⟩
def base30_10 : Nat := baseWord 30 10
theorem init30_10 : initialOK (boxAt 30 10) (cachedGrid 30 10) base30_10 = true ∧
    basicTree 30 10 base30_10 = true := by
  have h : (initialOK (boxAt 30 10) (cachedGrid 30 10) base30_10 &&
      basicTree 30 10 base30_10) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_10 : Prepared 30 10 := Or.inr ⟨base30_10,init30_10⟩
def base30_11 : Nat := baseWord 30 11
theorem init30_11 : initialOK (boxAt 30 11) (cachedGrid 30 11) base30_11 = true ∧
    basicTree 30 11 base30_11 = true := by
  have h : (initialOK (boxAt 30 11) (cachedGrid 30 11) base30_11 &&
      basicTree 30 11 base30_11) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_11 : Prepared 30 11 := Or.inr ⟨base30_11,init30_11⟩
def base30_12 : Nat := baseWord 30 12
theorem init30_12 : initialOK (boxAt 30 12) (cachedGrid 30 12) base30_12 = true ∧
    basicTree 30 12 base30_12 = true := by
  have h : (initialOK (boxAt 30 12) (cachedGrid 30 12) base30_12 &&
      basicTree 30 12 base30_12) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_12 : Prepared 30 12 := Or.inr ⟨base30_12,init30_12⟩
def base30_13 : Nat := baseWord 30 13
theorem init30_13 : initialOK (boxAt 30 13) (cachedGrid 30 13) base30_13 = true ∧
    basicTree 30 13 base30_13 = true := by
  have h : (initialOK (boxAt 30 13) (cachedGrid 30 13) base30_13 &&
      basicTree 30 13 base30_13) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_13 : Prepared 30 13 := Or.inr ⟨base30_13,init30_13⟩
def base30_14 : Nat := baseWord 30 14
theorem init30_14 : initialOK (boxAt 30 14) (cachedGrid 30 14) base30_14 = true ∧
    basicTree 30 14 base30_14 = true := by
  have h : (initialOK (boxAt 30 14) (cachedGrid 30 14) base30_14 &&
      basicTree 30 14 base30_14) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_14 : Prepared 30 14 := Or.inr ⟨base30_14,init30_14⟩
def base30_15 : Nat := baseWord 30 15
theorem init30_15 : initialOK (boxAt 30 15) (cachedGrid 30 15) base30_15 = true ∧
    basicTree 30 15 base30_15 = true := by
  have h : (initialOK (boxAt 30 15) (cachedGrid 30 15) base30_15 &&
      basicTree 30 15 base30_15) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_15 : Prepared 30 15 := Or.inr ⟨base30_15,init30_15⟩

end Stage8Universal.D512
