import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base12_16 : Nat := baseWord 12 16
theorem init12_16 : initialOK (boxAt 12 16) (cachedGrid 12 16) base12_16 = true ∧
    basicTree 12 16 base12_16 = true := by
  have h : (initialOK (boxAt 12 16) (cachedGrid 12 16) base12_16 &&
      basicTree 12 16 base12_16) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_16 : Prepared 12 16 := Or.inr ⟨base12_16,init12_16⟩
def base12_17 : Nat := baseWord 12 17
theorem init12_17 : initialOK (boxAt 12 17) (cachedGrid 12 17) base12_17 = true ∧
    basicTree 12 17 base12_17 = true := by
  have h : (initialOK (boxAt 12 17) (cachedGrid 12 17) base12_17 &&
      basicTree 12 17 base12_17) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_17 : Prepared 12 17 := Or.inr ⟨base12_17,init12_17⟩
def base12_18 : Nat := baseWord 12 18
theorem init12_18 : initialOK (boxAt 12 18) (cachedGrid 12 18) base12_18 = true ∧
    basicTree 12 18 base12_18 = true := by
  have h : (initialOK (boxAt 12 18) (cachedGrid 12 18) base12_18 &&
      basicTree 12 18 base12_18) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_18 : Prepared 12 18 := Or.inr ⟨base12_18,init12_18⟩
def base12_19 : Nat := baseWord 12 19
theorem init12_19 : initialOK (boxAt 12 19) (cachedGrid 12 19) base12_19 = true ∧
    basicTree 12 19 base12_19 = true := by
  have h : (initialOK (boxAt 12 19) (cachedGrid 12 19) base12_19 &&
      basicTree 12 19 base12_19) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_19 : Prepared 12 19 := Or.inr ⟨base12_19,init12_19⟩
def base12_20 : Nat := baseWord 12 20
theorem init12_20 : initialOK (boxAt 12 20) (cachedGrid 12 20) base12_20 = true ∧
    basicTree 12 20 base12_20 = true := by
  have h : (initialOK (boxAt 12 20) (cachedGrid 12 20) base12_20 &&
      basicTree 12 20 base12_20) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_20 : Prepared 12 20 := Or.inr ⟨base12_20,init12_20⟩
def base12_21 : Nat := baseWord 12 21
theorem init12_21 : initialOK (boxAt 12 21) (cachedGrid 12 21) base12_21 = true ∧
    basicTree 12 21 base12_21 = true := by
  have h : (initialOK (boxAt 12 21) (cachedGrid 12 21) base12_21 &&
      basicTree 12 21 base12_21) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_21 : Prepared 12 21 := Or.inr ⟨base12_21,init12_21⟩
def base12_22 : Nat := baseWord 12 22
theorem init12_22 : initialOK (boxAt 12 22) (cachedGrid 12 22) base12_22 = true ∧
    basicTree 12 22 base12_22 = true := by
  have h : (initialOK (boxAt 12 22) (cachedGrid 12 22) base12_22 &&
      basicTree 12 22 base12_22) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_22 : Prepared 12 22 := Or.inr ⟨base12_22,init12_22⟩
def base12_23 : Nat := baseWord 12 23
theorem init12_23 : initialOK (boxAt 12 23) (cachedGrid 12 23) base12_23 = true ∧
    basicTree 12 23 base12_23 = true := by
  have h : (initialOK (boxAt 12 23) (cachedGrid 12 23) base12_23 &&
      basicTree 12 23 base12_23) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_23 : Prepared 12 23 := Or.inr ⟨base12_23,init12_23⟩
def base12_24 : Nat := baseWord 12 24
theorem init12_24 : initialOK (boxAt 12 24) (cachedGrid 12 24) base12_24 = true ∧
    basicTree 12 24 base12_24 = true := by
  have h : (initialOK (boxAt 12 24) (cachedGrid 12 24) base12_24 &&
      basicTree 12 24 base12_24) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_24 : Prepared 12 24 := Or.inr ⟨base12_24,init12_24⟩
def base12_25 : Nat := baseWord 12 25
theorem init12_25 : initialOK (boxAt 12 25) (cachedGrid 12 25) base12_25 = true ∧
    basicTree 12 25 base12_25 = true := by
  have h : (initialOK (boxAt 12 25) (cachedGrid 12 25) base12_25 &&
      basicTree 12 25 base12_25) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_25 : Prepared 12 25 := Or.inr ⟨base12_25,init12_25⟩
def base12_26 : Nat := baseWord 12 26
theorem init12_26 : initialOK (boxAt 12 26) (cachedGrid 12 26) base12_26 = true ∧
    basicTree 12 26 base12_26 = true := by
  have h : (initialOK (boxAt 12 26) (cachedGrid 12 26) base12_26 &&
      basicTree 12 26 base12_26) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_26 : Prepared 12 26 := Or.inr ⟨base12_26,init12_26⟩
def base12_27 : Nat := baseWord 12 27
theorem init12_27 : initialOK (boxAt 12 27) (cachedGrid 12 27) base12_27 = true ∧
    basicTree 12 27 base12_27 = true := by
  have h : (initialOK (boxAt 12 27) (cachedGrid 12 27) base12_27 &&
      basicTree 12 27 base12_27) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_27 : Prepared 12 27 := Or.inr ⟨base12_27,init12_27⟩
def base12_28 : Nat := baseWord 12 28
theorem init12_28 : initialOK (boxAt 12 28) (cachedGrid 12 28) base12_28 = true ∧
    basicTree 12 28 base12_28 = true := by
  have h : (initialOK (boxAt 12 28) (cachedGrid 12 28) base12_28 &&
      basicTree 12 28 base12_28) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_28 : Prepared 12 28 := Or.inr ⟨base12_28,init12_28⟩
def base12_29 : Nat := baseWord 12 29
theorem init12_29 : initialOK (boxAt 12 29) (cachedGrid 12 29) base12_29 = true ∧
    basicTree 12 29 base12_29 = true := by
  have h : (initialOK (boxAt 12 29) (cachedGrid 12 29) base12_29 &&
      basicTree 12 29 base12_29) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_29 : Prepared 12 29 := Or.inr ⟨base12_29,init12_29⟩
def base12_30 : Nat := baseWord 12 30
theorem init12_30 : initialOK (boxAt 12 30) (cachedGrid 12 30) base12_30 = true ∧
    basicTree 12 30 base12_30 = true := by
  have h : (initialOK (boxAt 12 30) (cachedGrid 12 30) base12_30 &&
      basicTree 12 30 base12_30) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_30 : Prepared 12 30 := Or.inr ⟨base12_30,init12_30⟩
def base12_31 : Nat := baseWord 12 31
theorem init12_31 : initialOK (boxAt 12 31) (cachedGrid 12 31) base12_31 = true ∧
    basicTree 12 31 base12_31 = true := by
  have h : (initialOK (boxAt 12 31) (cachedGrid 12 31) base12_31 &&
      basicTree 12 31 base12_31) = true := by
    rw [basicTree, treeAt_row 12 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep12_31 : Prepared 12 31 := Or.inr ⟨base12_31,init12_31⟩

end Stage8Universal.D512
