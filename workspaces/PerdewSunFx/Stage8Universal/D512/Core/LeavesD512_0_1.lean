import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_16 : Nat := baseWord 0 16
theorem init0_16 : initialOK (boxAt 0 16) (cachedGrid 0 16) base0_16 = true ∧
    basicTree 0 16 base0_16 = true := by
  have h : (initialOK (boxAt 0 16) (cachedGrid 0 16) base0_16 &&
      basicTree 0 16 base0_16) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_16 : Prepared 0 16 := Or.inr ⟨base0_16,init0_16⟩
def base0_17 : Nat := baseWord 0 17
theorem init0_17 : initialOK (boxAt 0 17) (cachedGrid 0 17) base0_17 = true ∧
    basicTree 0 17 base0_17 = true := by
  have h : (initialOK (boxAt 0 17) (cachedGrid 0 17) base0_17 &&
      basicTree 0 17 base0_17) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_17 : Prepared 0 17 := Or.inr ⟨base0_17,init0_17⟩
def base0_18 : Nat := baseWord 0 18
theorem init0_18 : initialOK (boxAt 0 18) (cachedGrid 0 18) base0_18 = true ∧
    basicTree 0 18 base0_18 = true := by
  have h : (initialOK (boxAt 0 18) (cachedGrid 0 18) base0_18 &&
      basicTree 0 18 base0_18) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_18 : Prepared 0 18 := Or.inr ⟨base0_18,init0_18⟩
def base0_19 : Nat := baseWord 0 19
theorem init0_19 : initialOK (boxAt 0 19) (cachedGrid 0 19) base0_19 = true ∧
    basicTree 0 19 base0_19 = true := by
  have h : (initialOK (boxAt 0 19) (cachedGrid 0 19) base0_19 &&
      basicTree 0 19 base0_19) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_19 : Prepared 0 19 := Or.inr ⟨base0_19,init0_19⟩
def base0_20 : Nat := baseWord 0 20
theorem init0_20 : initialOK (boxAt 0 20) (cachedGrid 0 20) base0_20 = true ∧
    basicTree 0 20 base0_20 = true := by
  have h : (initialOK (boxAt 0 20) (cachedGrid 0 20) base0_20 &&
      basicTree 0 20 base0_20) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_20 : Prepared 0 20 := Or.inr ⟨base0_20,init0_20⟩
def base0_21 : Nat := baseWord 0 21
theorem init0_21 : initialOK (boxAt 0 21) (cachedGrid 0 21) base0_21 = true ∧
    basicTree 0 21 base0_21 = true := by
  have h : (initialOK (boxAt 0 21) (cachedGrid 0 21) base0_21 &&
      basicTree 0 21 base0_21) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_21 : Prepared 0 21 := Or.inr ⟨base0_21,init0_21⟩
def base0_22 : Nat := baseWord 0 22
theorem init0_22 : initialOK (boxAt 0 22) (cachedGrid 0 22) base0_22 = true ∧
    basicTree 0 22 base0_22 = true := by
  have h : (initialOK (boxAt 0 22) (cachedGrid 0 22) base0_22 &&
      basicTree 0 22 base0_22) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_22 : Prepared 0 22 := Or.inr ⟨base0_22,init0_22⟩
def base0_23 : Nat := baseWord 0 23
theorem init0_23 : initialOK (boxAt 0 23) (cachedGrid 0 23) base0_23 = true ∧
    basicTree 0 23 base0_23 = true := by
  have h : (initialOK (boxAt 0 23) (cachedGrid 0 23) base0_23 &&
      basicTree 0 23 base0_23) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_23 : Prepared 0 23 := Or.inr ⟨base0_23,init0_23⟩
def base0_24 : Nat := baseWord 0 24
theorem init0_24 : initialOK (boxAt 0 24) (cachedGrid 0 24) base0_24 = true ∧
    basicTree 0 24 base0_24 = true := by
  have h : (initialOK (boxAt 0 24) (cachedGrid 0 24) base0_24 &&
      basicTree 0 24 base0_24) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_24 : Prepared 0 24 := Or.inr ⟨base0_24,init0_24⟩
def base0_25 : Nat := baseWord 0 25
theorem init0_25 : initialOK (boxAt 0 25) (cachedGrid 0 25) base0_25 = true ∧
    basicTree 0 25 base0_25 = true := by
  have h : (initialOK (boxAt 0 25) (cachedGrid 0 25) base0_25 &&
      basicTree 0 25 base0_25) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_25 : Prepared 0 25 := Or.inr ⟨base0_25,init0_25⟩
def base0_26 : Nat := baseWord 0 26
theorem init0_26 : initialOK (boxAt 0 26) (cachedGrid 0 26) base0_26 = true ∧
    basicTree 0 26 base0_26 = true := by
  have h : (initialOK (boxAt 0 26) (cachedGrid 0 26) base0_26 &&
      basicTree 0 26 base0_26) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_26 : Prepared 0 26 := Or.inr ⟨base0_26,init0_26⟩
def base0_27 : Nat := baseWord 0 27
theorem init0_27 : initialOK (boxAt 0 27) (cachedGrid 0 27) base0_27 = true ∧
    basicTree 0 27 base0_27 = true := by
  have h : (initialOK (boxAt 0 27) (cachedGrid 0 27) base0_27 &&
      basicTree 0 27 base0_27) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_27 : Prepared 0 27 := Or.inr ⟨base0_27,init0_27⟩
def base0_28 : Nat := baseWord 0 28
theorem init0_28 : initialOK (boxAt 0 28) (cachedGrid 0 28) base0_28 = true ∧
    basicTree 0 28 base0_28 = true := by
  have h : (initialOK (boxAt 0 28) (cachedGrid 0 28) base0_28 &&
      basicTree 0 28 base0_28) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_28 : Prepared 0 28 := Or.inr ⟨base0_28,init0_28⟩
def base0_29 : Nat := baseWord 0 29
theorem init0_29 : initialOK (boxAt 0 29) (cachedGrid 0 29) base0_29 = true ∧
    basicTree 0 29 base0_29 = true := by
  have h : (initialOK (boxAt 0 29) (cachedGrid 0 29) base0_29 &&
      basicTree 0 29 base0_29) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_29 : Prepared 0 29 := Or.inr ⟨base0_29,init0_29⟩
def base0_30 : Nat := baseWord 0 30
theorem init0_30 : initialOK (boxAt 0 30) (cachedGrid 0 30) base0_30 = true ∧
    basicTree 0 30 base0_30 = true := by
  have h : (initialOK (boxAt 0 30) (cachedGrid 0 30) base0_30 &&
      basicTree 0 30 base0_30) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_30 : Prepared 0 30 := Or.inr ⟨base0_30,init0_30⟩
def base0_31 : Nat := baseWord 0 31
theorem init0_31 : initialOK (boxAt 0 31) (cachedGrid 0 31) base0_31 = true ∧
    basicTree 0 31 base0_31 = true := by
  have h : (initialOK (boxAt 0 31) (cachedGrid 0 31) base0_31 &&
      basicTree 0 31 base0_31) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_31 : Prepared 0 31 := Or.inr ⟨base0_31,init0_31⟩

end Stage8Universal.D512
