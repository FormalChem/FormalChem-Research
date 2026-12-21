import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base26_16 : Nat := baseWord 26 16
theorem init26_16 : initialOK (boxAt 26 16) (cachedGrid 26 16) base26_16 = true ∧
    basicTree 26 16 base26_16 = true := by
  have h : (initialOK (boxAt 26 16) (cachedGrid 26 16) base26_16 &&
      basicTree 26 16 base26_16) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_16 : Prepared 26 16 := Or.inr ⟨base26_16,init26_16⟩
def base26_17 : Nat := baseWord 26 17
theorem init26_17 : initialOK (boxAt 26 17) (cachedGrid 26 17) base26_17 = true ∧
    basicTree 26 17 base26_17 = true := by
  have h : (initialOK (boxAt 26 17) (cachedGrid 26 17) base26_17 &&
      basicTree 26 17 base26_17) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_17 : Prepared 26 17 := Or.inr ⟨base26_17,init26_17⟩
def base26_18 : Nat := baseWord 26 18
theorem init26_18 : initialOK (boxAt 26 18) (cachedGrid 26 18) base26_18 = true ∧
    basicTree 26 18 base26_18 = true := by
  have h : (initialOK (boxAt 26 18) (cachedGrid 26 18) base26_18 &&
      basicTree 26 18 base26_18) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_18 : Prepared 26 18 := Or.inr ⟨base26_18,init26_18⟩
def base26_19 : Nat := baseWord 26 19
theorem init26_19 : initialOK (boxAt 26 19) (cachedGrid 26 19) base26_19 = true ∧
    basicTree 26 19 base26_19 = true := by
  have h : (initialOK (boxAt 26 19) (cachedGrid 26 19) base26_19 &&
      basicTree 26 19 base26_19) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_19 : Prepared 26 19 := Or.inr ⟨base26_19,init26_19⟩
def base26_20 : Nat := baseWord 26 20
theorem init26_20 : initialOK (boxAt 26 20) (cachedGrid 26 20) base26_20 = true ∧
    basicTree 26 20 base26_20 = true := by
  have h : (initialOK (boxAt 26 20) (cachedGrid 26 20) base26_20 &&
      basicTree 26 20 base26_20) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_20 : Prepared 26 20 := Or.inr ⟨base26_20,init26_20⟩
def base26_21 : Nat := baseWord 26 21
theorem init26_21 : initialOK (boxAt 26 21) (cachedGrid 26 21) base26_21 = true ∧
    basicTree 26 21 base26_21 = true := by
  have h : (initialOK (boxAt 26 21) (cachedGrid 26 21) base26_21 &&
      basicTree 26 21 base26_21) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_21 : Prepared 26 21 := Or.inr ⟨base26_21,init26_21⟩
def base26_22 : Nat := baseWord 26 22
theorem init26_22 : initialOK (boxAt 26 22) (cachedGrid 26 22) base26_22 = true ∧
    basicTree 26 22 base26_22 = true := by
  have h : (initialOK (boxAt 26 22) (cachedGrid 26 22) base26_22 &&
      basicTree 26 22 base26_22) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_22 : Prepared 26 22 := Or.inr ⟨base26_22,init26_22⟩
def base26_23 : Nat := baseWord 26 23
theorem init26_23 : initialOK (boxAt 26 23) (cachedGrid 26 23) base26_23 = true ∧
    basicTree 26 23 base26_23 = true := by
  have h : (initialOK (boxAt 26 23) (cachedGrid 26 23) base26_23 &&
      basicTree 26 23 base26_23) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_23 : Prepared 26 23 := Or.inr ⟨base26_23,init26_23⟩
def base26_24 : Nat := baseWord 26 24
theorem init26_24 : initialOK (boxAt 26 24) (cachedGrid 26 24) base26_24 = true ∧
    basicTree 26 24 base26_24 = true := by
  have h : (initialOK (boxAt 26 24) (cachedGrid 26 24) base26_24 &&
      basicTree 26 24 base26_24) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_24 : Prepared 26 24 := Or.inr ⟨base26_24,init26_24⟩
def base26_25 : Nat := baseWord 26 25
theorem init26_25 : initialOK (boxAt 26 25) (cachedGrid 26 25) base26_25 = true ∧
    basicTree 26 25 base26_25 = true := by
  have h : (initialOK (boxAt 26 25) (cachedGrid 26 25) base26_25 &&
      basicTree 26 25 base26_25) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_25 : Prepared 26 25 := Or.inr ⟨base26_25,init26_25⟩
def base26_26 : Nat := baseWord 26 26
theorem init26_26 : initialOK (boxAt 26 26) (cachedGrid 26 26) base26_26 = true ∧
    basicTree 26 26 base26_26 = true := by
  have h : (initialOK (boxAt 26 26) (cachedGrid 26 26) base26_26 &&
      basicTree 26 26 base26_26) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_26 : Prepared 26 26 := Or.inr ⟨base26_26,init26_26⟩
def base26_27 : Nat := baseWord 26 27
theorem init26_27 : initialOK (boxAt 26 27) (cachedGrid 26 27) base26_27 = true ∧
    basicTree 26 27 base26_27 = true := by
  have h : (initialOK (boxAt 26 27) (cachedGrid 26 27) base26_27 &&
      basicTree 26 27 base26_27) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_27 : Prepared 26 27 := Or.inr ⟨base26_27,init26_27⟩
def base26_28 : Nat := baseWord 26 28
theorem init26_28 : initialOK (boxAt 26 28) (cachedGrid 26 28) base26_28 = true ∧
    basicTree 26 28 base26_28 = true := by
  have h : (initialOK (boxAt 26 28) (cachedGrid 26 28) base26_28 &&
      basicTree 26 28 base26_28) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_28 : Prepared 26 28 := Or.inr ⟨base26_28,init26_28⟩
def base26_29 : Nat := baseWord 26 29
theorem init26_29 : initialOK (boxAt 26 29) (cachedGrid 26 29) base26_29 = true ∧
    basicTree 26 29 base26_29 = true := by
  have h : (initialOK (boxAt 26 29) (cachedGrid 26 29) base26_29 &&
      basicTree 26 29 base26_29) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_29 : Prepared 26 29 := Or.inr ⟨base26_29,init26_29⟩
def base26_30 : Nat := baseWord 26 30
theorem init26_30 : initialOK (boxAt 26 30) (cachedGrid 26 30) base26_30 = true ∧
    basicTree 26 30 base26_30 = true := by
  have h : (initialOK (boxAt 26 30) (cachedGrid 26 30) base26_30 &&
      basicTree 26 30 base26_30) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_30 : Prepared 26 30 := Or.inr ⟨base26_30,init26_30⟩
def base26_31 : Nat := baseWord 26 31
theorem init26_31 : initialOK (boxAt 26 31) (cachedGrid 26 31) base26_31 = true ∧
    basicTree 26 31 base26_31 = true := by
  have h : (initialOK (boxAt 26 31) (cachedGrid 26 31) base26_31 &&
      basicTree 26 31 base26_31) = true := by
    rw [basicTree, treeAt_row 26 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep26_31 : Prepared 26 31 := Or.inr ⟨base26_31,init26_31⟩

end Stage8Universal.D512
