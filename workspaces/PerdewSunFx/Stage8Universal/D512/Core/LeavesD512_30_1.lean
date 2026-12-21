import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_16 : Nat := baseWord 30 16
theorem init30_16 : initialOK (boxAt 30 16) (cachedGrid 30 16) base30_16 = true ∧
    basicTree 30 16 base30_16 = true := by
  have h : (initialOK (boxAt 30 16) (cachedGrid 30 16) base30_16 &&
      basicTree 30 16 base30_16) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_16 : Prepared 30 16 := Or.inr ⟨base30_16,init30_16⟩
def base30_17 : Nat := baseWord 30 17
theorem init30_17 : initialOK (boxAt 30 17) (cachedGrid 30 17) base30_17 = true ∧
    basicTree 30 17 base30_17 = true := by
  have h : (initialOK (boxAt 30 17) (cachedGrid 30 17) base30_17 &&
      basicTree 30 17 base30_17) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_17 : Prepared 30 17 := Or.inr ⟨base30_17,init30_17⟩
def base30_18 : Nat := baseWord 30 18
theorem init30_18 : initialOK (boxAt 30 18) (cachedGrid 30 18) base30_18 = true ∧
    basicTree 30 18 base30_18 = true := by
  have h : (initialOK (boxAt 30 18) (cachedGrid 30 18) base30_18 &&
      basicTree 30 18 base30_18) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_18 : Prepared 30 18 := Or.inr ⟨base30_18,init30_18⟩
def base30_19 : Nat := baseWord 30 19
theorem init30_19 : initialOK (boxAt 30 19) (cachedGrid 30 19) base30_19 = true ∧
    basicTree 30 19 base30_19 = true := by
  have h : (initialOK (boxAt 30 19) (cachedGrid 30 19) base30_19 &&
      basicTree 30 19 base30_19) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_19 : Prepared 30 19 := Or.inr ⟨base30_19,init30_19⟩
def base30_20 : Nat := baseWord 30 20
theorem init30_20 : initialOK (boxAt 30 20) (cachedGrid 30 20) base30_20 = true ∧
    basicTree 30 20 base30_20 = true := by
  have h : (initialOK (boxAt 30 20) (cachedGrid 30 20) base30_20 &&
      basicTree 30 20 base30_20) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_20 : Prepared 30 20 := Or.inr ⟨base30_20,init30_20⟩
def base30_21 : Nat := baseWord 30 21
theorem init30_21 : initialOK (boxAt 30 21) (cachedGrid 30 21) base30_21 = true ∧
    basicTree 30 21 base30_21 = true := by
  have h : (initialOK (boxAt 30 21) (cachedGrid 30 21) base30_21 &&
      basicTree 30 21 base30_21) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_21 : Prepared 30 21 := Or.inr ⟨base30_21,init30_21⟩
def base30_22 : Nat := baseWord 30 22
theorem init30_22 : initialOK (boxAt 30 22) (cachedGrid 30 22) base30_22 = true ∧
    basicTree 30 22 base30_22 = true := by
  have h : (initialOK (boxAt 30 22) (cachedGrid 30 22) base30_22 &&
      basicTree 30 22 base30_22) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_22 : Prepared 30 22 := Or.inr ⟨base30_22,init30_22⟩
def base30_23 : Nat := baseWord 30 23
theorem init30_23 : initialOK (boxAt 30 23) (cachedGrid 30 23) base30_23 = true ∧
    basicTree 30 23 base30_23 = true := by
  have h : (initialOK (boxAt 30 23) (cachedGrid 30 23) base30_23 &&
      basicTree 30 23 base30_23) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_23 : Prepared 30 23 := Or.inr ⟨base30_23,init30_23⟩
def base30_24 : Nat := baseWord 30 24
theorem init30_24 : initialOK (boxAt 30 24) (cachedGrid 30 24) base30_24 = true ∧
    basicTree 30 24 base30_24 = true := by
  have h : (initialOK (boxAt 30 24) (cachedGrid 30 24) base30_24 &&
      basicTree 30 24 base30_24) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_24 : Prepared 30 24 := Or.inr ⟨base30_24,init30_24⟩
def base30_25 : Nat := baseWord 30 25
theorem init30_25 : initialOK (boxAt 30 25) (cachedGrid 30 25) base30_25 = true ∧
    basicTree 30 25 base30_25 = true := by
  have h : (initialOK (boxAt 30 25) (cachedGrid 30 25) base30_25 &&
      basicTree 30 25 base30_25) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_25 : Prepared 30 25 := Or.inr ⟨base30_25,init30_25⟩
def base30_26 : Nat := baseWord 30 26
theorem init30_26 : initialOK (boxAt 30 26) (cachedGrid 30 26) base30_26 = true ∧
    basicTree 30 26 base30_26 = true := by
  have h : (initialOK (boxAt 30 26) (cachedGrid 30 26) base30_26 &&
      basicTree 30 26 base30_26) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_26 : Prepared 30 26 := Or.inr ⟨base30_26,init30_26⟩
def base30_27 : Nat := baseWord 30 27
theorem init30_27 : initialOK (boxAt 30 27) (cachedGrid 30 27) base30_27 = true ∧
    basicTree 30 27 base30_27 = true := by
  have h : (initialOK (boxAt 30 27) (cachedGrid 30 27) base30_27 &&
      basicTree 30 27 base30_27) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_27 : Prepared 30 27 := Or.inr ⟨base30_27,init30_27⟩
def base30_28 : Nat := baseWord 30 28
theorem init30_28 : initialOK (boxAt 30 28) (cachedGrid 30 28) base30_28 = true ∧
    basicTree 30 28 base30_28 = true := by
  have h : (initialOK (boxAt 30 28) (cachedGrid 30 28) base30_28 &&
      basicTree 30 28 base30_28) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_28 : Prepared 30 28 := Or.inr ⟨base30_28,init30_28⟩
def base30_29 : Nat := baseWord 30 29
theorem init30_29 : initialOK (boxAt 30 29) (cachedGrid 30 29) base30_29 = true ∧
    basicTree 30 29 base30_29 = true := by
  have h : (initialOK (boxAt 30 29) (cachedGrid 30 29) base30_29 &&
      basicTree 30 29 base30_29) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_29 : Prepared 30 29 := Or.inr ⟨base30_29,init30_29⟩
def base30_30 : Nat := baseWord 30 30
theorem init30_30 : initialOK (boxAt 30 30) (cachedGrid 30 30) base30_30 = true ∧
    basicTree 30 30 base30_30 = true := by
  have h : (initialOK (boxAt 30 30) (cachedGrid 30 30) base30_30 &&
      basicTree 30 30 base30_30) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_30 : Prepared 30 30 := Or.inr ⟨base30_30,init30_30⟩
def base30_31 : Nat := baseWord 30 31
theorem init30_31 : initialOK (boxAt 30 31) (cachedGrid 30 31) base30_31 = true ∧
    basicTree 30 31 base30_31 = true := by
  have h : (initialOK (boxAt 30 31) (cachedGrid 30 31) base30_31 &&
      basicTree 30 31 base30_31) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_31 : Prepared 30 31 := Or.inr ⟨base30_31,init30_31⟩

end Stage8Universal.D512
