import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base68_16 : Nat := baseWord 68 16
theorem init68_16 : initialOK (boxAt 68 16) (cachedGrid 68 16) base68_16 = true ∧
    basicTree 68 16 base68_16 = true := by
  have h : (initialOK (boxAt 68 16) (cachedGrid 68 16) base68_16 &&
      basicTree 68 16 base68_16) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_16 : Prepared 68 16 := Or.inr ⟨base68_16,init68_16⟩
def base68_17 : Nat := baseWord 68 17
theorem init68_17 : initialOK (boxAt 68 17) (cachedGrid 68 17) base68_17 = true ∧
    basicTree 68 17 base68_17 = true := by
  have h : (initialOK (boxAt 68 17) (cachedGrid 68 17) base68_17 &&
      basicTree 68 17 base68_17) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_17 : Prepared 68 17 := Or.inr ⟨base68_17,init68_17⟩
def base68_18 : Nat := baseWord 68 18
theorem init68_18 : initialOK (boxAt 68 18) (cachedGrid 68 18) base68_18 = true ∧
    basicTree 68 18 base68_18 = true := by
  have h : (initialOK (boxAt 68 18) (cachedGrid 68 18) base68_18 &&
      basicTree 68 18 base68_18) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_18 : Prepared 68 18 := Or.inr ⟨base68_18,init68_18⟩
def base68_19 : Nat := baseWord 68 19
theorem init68_19 : initialOK (boxAt 68 19) (cachedGrid 68 19) base68_19 = true ∧
    basicTree 68 19 base68_19 = true := by
  have h : (initialOK (boxAt 68 19) (cachedGrid 68 19) base68_19 &&
      basicTree 68 19 base68_19) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_19 : Prepared 68 19 := Or.inr ⟨base68_19,init68_19⟩
def base68_20 : Nat := baseWord 68 20
theorem init68_20 : initialOK (boxAt 68 20) (cachedGrid 68 20) base68_20 = true ∧
    basicTree 68 20 base68_20 = true := by
  have h : (initialOK (boxAt 68 20) (cachedGrid 68 20) base68_20 &&
      basicTree 68 20 base68_20) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_20 : Prepared 68 20 := Or.inr ⟨base68_20,init68_20⟩
def base68_21 : Nat := baseWord 68 21
theorem init68_21 : initialOK (boxAt 68 21) (cachedGrid 68 21) base68_21 = true ∧
    basicTree 68 21 base68_21 = true := by
  have h : (initialOK (boxAt 68 21) (cachedGrid 68 21) base68_21 &&
      basicTree 68 21 base68_21) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_21 : Prepared 68 21 := Or.inr ⟨base68_21,init68_21⟩
def base68_22 : Nat := baseWord 68 22
theorem init68_22 : initialOK (boxAt 68 22) (cachedGrid 68 22) base68_22 = true ∧
    basicTree 68 22 base68_22 = true := by
  have h : (initialOK (boxAt 68 22) (cachedGrid 68 22) base68_22 &&
      basicTree 68 22 base68_22) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_22 : Prepared 68 22 := Or.inr ⟨base68_22,init68_22⟩
def base68_23 : Nat := baseWord 68 23
theorem init68_23 : initialOK (boxAt 68 23) (cachedGrid 68 23) base68_23 = true ∧
    basicTree 68 23 base68_23 = true := by
  have h : (initialOK (boxAt 68 23) (cachedGrid 68 23) base68_23 &&
      basicTree 68 23 base68_23) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_23 : Prepared 68 23 := Or.inr ⟨base68_23,init68_23⟩
def base68_24 : Nat := baseWord 68 24
theorem init68_24 : initialOK (boxAt 68 24) (cachedGrid 68 24) base68_24 = true ∧
    basicTree 68 24 base68_24 = true := by
  have h : (initialOK (boxAt 68 24) (cachedGrid 68 24) base68_24 &&
      basicTree 68 24 base68_24) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_24 : Prepared 68 24 := Or.inr ⟨base68_24,init68_24⟩
def base68_25 : Nat := baseWord 68 25
theorem init68_25 : initialOK (boxAt 68 25) (cachedGrid 68 25) base68_25 = true ∧
    basicTree 68 25 base68_25 = true := by
  have h : (initialOK (boxAt 68 25) (cachedGrid 68 25) base68_25 &&
      basicTree 68 25 base68_25) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_25 : Prepared 68 25 := Or.inr ⟨base68_25,init68_25⟩
def base68_26 : Nat := baseWord 68 26
theorem init68_26 : initialOK (boxAt 68 26) (cachedGrid 68 26) base68_26 = true ∧
    basicTree 68 26 base68_26 = true := by
  have h : (initialOK (boxAt 68 26) (cachedGrid 68 26) base68_26 &&
      basicTree 68 26 base68_26) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_26 : Prepared 68 26 := Or.inr ⟨base68_26,init68_26⟩
def base68_27 : Nat := baseWord 68 27
theorem init68_27 : initialOK (boxAt 68 27) (cachedGrid 68 27) base68_27 = true ∧
    basicTree 68 27 base68_27 = true := by
  have h : (initialOK (boxAt 68 27) (cachedGrid 68 27) base68_27 &&
      basicTree 68 27 base68_27) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_27 : Prepared 68 27 := Or.inr ⟨base68_27,init68_27⟩
def base68_28 : Nat := baseWord 68 28
theorem init68_28 : initialOK (boxAt 68 28) (cachedGrid 68 28) base68_28 = true ∧
    basicTree 68 28 base68_28 = true := by
  have h : (initialOK (boxAt 68 28) (cachedGrid 68 28) base68_28 &&
      basicTree 68 28 base68_28) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_28 : Prepared 68 28 := Or.inr ⟨base68_28,init68_28⟩
def base68_29 : Nat := baseWord 68 29
theorem init68_29 : initialOK (boxAt 68 29) (cachedGrid 68 29) base68_29 = true ∧
    basicTree 68 29 base68_29 = true := by
  have h : (initialOK (boxAt 68 29) (cachedGrid 68 29) base68_29 &&
      basicTree 68 29 base68_29) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_29 : Prepared 68 29 := Or.inr ⟨base68_29,init68_29⟩
def base68_30 : Nat := baseWord 68 30
theorem init68_30 : initialOK (boxAt 68 30) (cachedGrid 68 30) base68_30 = true ∧
    basicTree 68 30 base68_30 = true := by
  have h : (initialOK (boxAt 68 30) (cachedGrid 68 30) base68_30 &&
      basicTree 68 30 base68_30) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_30 : Prepared 68 30 := Or.inr ⟨base68_30,init68_30⟩
def base68_31 : Nat := baseWord 68 31
theorem init68_31 : initialOK (boxAt 68 31) (cachedGrid 68 31) base68_31 = true ∧
    basicTree 68 31 base68_31 = true := by
  have h : (initialOK (boxAt 68 31) (cachedGrid 68 31) base68_31 &&
      basicTree 68 31 base68_31) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_31 : Prepared 68 31 := Or.inr ⟨base68_31,init68_31⟩

end Stage8Universal.D512
