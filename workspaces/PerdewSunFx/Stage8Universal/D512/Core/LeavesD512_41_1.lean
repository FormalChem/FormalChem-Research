import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_16 : Nat := baseWord 41 16
theorem init41_16 : initialOK (boxAt 41 16) (cachedGrid 41 16) base41_16 = true ∧
    basicTree 41 16 base41_16 = true := by
  have h : (initialOK (boxAt 41 16) (cachedGrid 41 16) base41_16 &&
      basicTree 41 16 base41_16) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_16 : Prepared 41 16 := Or.inr ⟨base41_16,init41_16⟩
def base41_17 : Nat := baseWord 41 17
theorem init41_17 : initialOK (boxAt 41 17) (cachedGrid 41 17) base41_17 = true ∧
    basicTree 41 17 base41_17 = true := by
  have h : (initialOK (boxAt 41 17) (cachedGrid 41 17) base41_17 &&
      basicTree 41 17 base41_17) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_17 : Prepared 41 17 := Or.inr ⟨base41_17,init41_17⟩
def base41_18 : Nat := baseWord 41 18
theorem init41_18 : initialOK (boxAt 41 18) (cachedGrid 41 18) base41_18 = true ∧
    basicTree 41 18 base41_18 = true := by
  have h : (initialOK (boxAt 41 18) (cachedGrid 41 18) base41_18 &&
      basicTree 41 18 base41_18) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_18 : Prepared 41 18 := Or.inr ⟨base41_18,init41_18⟩
def base41_19 : Nat := baseWord 41 19
theorem init41_19 : initialOK (boxAt 41 19) (cachedGrid 41 19) base41_19 = true ∧
    basicTree 41 19 base41_19 = true := by
  have h : (initialOK (boxAt 41 19) (cachedGrid 41 19) base41_19 &&
      basicTree 41 19 base41_19) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_19 : Prepared 41 19 := Or.inr ⟨base41_19,init41_19⟩
def base41_20 : Nat := baseWord 41 20
theorem init41_20 : initialOK (boxAt 41 20) (cachedGrid 41 20) base41_20 = true ∧
    basicTree 41 20 base41_20 = true := by
  have h : (initialOK (boxAt 41 20) (cachedGrid 41 20) base41_20 &&
      basicTree 41 20 base41_20) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_20 : Prepared 41 20 := Or.inr ⟨base41_20,init41_20⟩
def base41_21 : Nat := baseWord 41 21
theorem init41_21 : initialOK (boxAt 41 21) (cachedGrid 41 21) base41_21 = true ∧
    basicTree 41 21 base41_21 = true := by
  have h : (initialOK (boxAt 41 21) (cachedGrid 41 21) base41_21 &&
      basicTree 41 21 base41_21) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_21 : Prepared 41 21 := Or.inr ⟨base41_21,init41_21⟩
def base41_22 : Nat := baseWord 41 22
theorem init41_22 : initialOK (boxAt 41 22) (cachedGrid 41 22) base41_22 = true ∧
    basicTree 41 22 base41_22 = true := by
  have h : (initialOK (boxAt 41 22) (cachedGrid 41 22) base41_22 &&
      basicTree 41 22 base41_22) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_22 : Prepared 41 22 := Or.inr ⟨base41_22,init41_22⟩
def base41_23 : Nat := baseWord 41 23
theorem init41_23 : initialOK (boxAt 41 23) (cachedGrid 41 23) base41_23 = true ∧
    basicTree 41 23 base41_23 = true := by
  have h : (initialOK (boxAt 41 23) (cachedGrid 41 23) base41_23 &&
      basicTree 41 23 base41_23) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_23 : Prepared 41 23 := Or.inr ⟨base41_23,init41_23⟩
def base41_24 : Nat := baseWord 41 24
theorem init41_24 : initialOK (boxAt 41 24) (cachedGrid 41 24) base41_24 = true ∧
    basicTree 41 24 base41_24 = true := by
  have h : (initialOK (boxAt 41 24) (cachedGrid 41 24) base41_24 &&
      basicTree 41 24 base41_24) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_24 : Prepared 41 24 := Or.inr ⟨base41_24,init41_24⟩
def base41_25 : Nat := baseWord 41 25
theorem init41_25 : initialOK (boxAt 41 25) (cachedGrid 41 25) base41_25 = true ∧
    basicTree 41 25 base41_25 = true := by
  have h : (initialOK (boxAt 41 25) (cachedGrid 41 25) base41_25 &&
      basicTree 41 25 base41_25) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_25 : Prepared 41 25 := Or.inr ⟨base41_25,init41_25⟩
def base41_26 : Nat := baseWord 41 26
theorem init41_26 : initialOK (boxAt 41 26) (cachedGrid 41 26) base41_26 = true ∧
    basicTree 41 26 base41_26 = true := by
  have h : (initialOK (boxAt 41 26) (cachedGrid 41 26) base41_26 &&
      basicTree 41 26 base41_26) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_26 : Prepared 41 26 := Or.inr ⟨base41_26,init41_26⟩
def base41_27 : Nat := baseWord 41 27
theorem init41_27 : initialOK (boxAt 41 27) (cachedGrid 41 27) base41_27 = true ∧
    basicTree 41 27 base41_27 = true := by
  have h : (initialOK (boxAt 41 27) (cachedGrid 41 27) base41_27 &&
      basicTree 41 27 base41_27) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_27 : Prepared 41 27 := Or.inr ⟨base41_27,init41_27⟩
def base41_28 : Nat := baseWord 41 28
theorem init41_28 : initialOK (boxAt 41 28) (cachedGrid 41 28) base41_28 = true ∧
    basicTree 41 28 base41_28 = true := by
  have h : (initialOK (boxAt 41 28) (cachedGrid 41 28) base41_28 &&
      basicTree 41 28 base41_28) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_28 : Prepared 41 28 := Or.inr ⟨base41_28,init41_28⟩
def base41_29 : Nat := baseWord 41 29
theorem init41_29 : initialOK (boxAt 41 29) (cachedGrid 41 29) base41_29 = true ∧
    basicTree 41 29 base41_29 = true := by
  have h : (initialOK (boxAt 41 29) (cachedGrid 41 29) base41_29 &&
      basicTree 41 29 base41_29) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_29 : Prepared 41 29 := Or.inr ⟨base41_29,init41_29⟩
def base41_30 : Nat := baseWord 41 30
theorem init41_30 : initialOK (boxAt 41 30) (cachedGrid 41 30) base41_30 = true ∧
    basicTree 41 30 base41_30 = true := by
  have h : (initialOK (boxAt 41 30) (cachedGrid 41 30) base41_30 &&
      basicTree 41 30 base41_30) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_30 : Prepared 41 30 := Or.inr ⟨base41_30,init41_30⟩
def base41_31 : Nat := baseWord 41 31
theorem init41_31 : initialOK (boxAt 41 31) (cachedGrid 41 31) base41_31 = true ∧
    basicTree 41 31 base41_31 = true := by
  have h : (initialOK (boxAt 41 31) (cachedGrid 41 31) base41_31 &&
      basicTree 41 31 base41_31) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_31 : Prepared 41 31 := Or.inr ⟨base41_31,init41_31⟩

end Stage8Universal.D512
