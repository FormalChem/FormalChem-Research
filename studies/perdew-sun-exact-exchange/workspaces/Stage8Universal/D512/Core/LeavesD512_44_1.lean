import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_16 : Nat := baseWord 44 16
theorem init44_16 : initialOK (boxAt 44 16) (cachedGrid 44 16) base44_16 = true ∧
    basicTree 44 16 base44_16 = true := by
  have h : (initialOK (boxAt 44 16) (cachedGrid 44 16) base44_16 &&
      basicTree 44 16 base44_16) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_16 : Prepared 44 16 := Or.inr ⟨base44_16,init44_16⟩
def base44_17 : Nat := baseWord 44 17
theorem init44_17 : initialOK (boxAt 44 17) (cachedGrid 44 17) base44_17 = true ∧
    basicTree 44 17 base44_17 = true := by
  have h : (initialOK (boxAt 44 17) (cachedGrid 44 17) base44_17 &&
      basicTree 44 17 base44_17) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_17 : Prepared 44 17 := Or.inr ⟨base44_17,init44_17⟩
def base44_18 : Nat := baseWord 44 18
theorem init44_18 : initialOK (boxAt 44 18) (cachedGrid 44 18) base44_18 = true ∧
    basicTree 44 18 base44_18 = true := by
  have h : (initialOK (boxAt 44 18) (cachedGrid 44 18) base44_18 &&
      basicTree 44 18 base44_18) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_18 : Prepared 44 18 := Or.inr ⟨base44_18,init44_18⟩
def base44_19 : Nat := baseWord 44 19
theorem init44_19 : initialOK (boxAt 44 19) (cachedGrid 44 19) base44_19 = true ∧
    basicTree 44 19 base44_19 = true := by
  have h : (initialOK (boxAt 44 19) (cachedGrid 44 19) base44_19 &&
      basicTree 44 19 base44_19) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_19 : Prepared 44 19 := Or.inr ⟨base44_19,init44_19⟩
def base44_20 : Nat := baseWord 44 20
theorem init44_20 : initialOK (boxAt 44 20) (cachedGrid 44 20) base44_20 = true ∧
    basicTree 44 20 base44_20 = true := by
  have h : (initialOK (boxAt 44 20) (cachedGrid 44 20) base44_20 &&
      basicTree 44 20 base44_20) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_20 : Prepared 44 20 := Or.inr ⟨base44_20,init44_20⟩
def base44_21 : Nat := baseWord 44 21
theorem init44_21 : initialOK (boxAt 44 21) (cachedGrid 44 21) base44_21 = true ∧
    basicTree 44 21 base44_21 = true := by
  have h : (initialOK (boxAt 44 21) (cachedGrid 44 21) base44_21 &&
      basicTree 44 21 base44_21) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_21 : Prepared 44 21 := Or.inr ⟨base44_21,init44_21⟩
def base44_22 : Nat := baseWord 44 22
theorem init44_22 : initialOK (boxAt 44 22) (cachedGrid 44 22) base44_22 = true ∧
    basicTree 44 22 base44_22 = true := by
  have h : (initialOK (boxAt 44 22) (cachedGrid 44 22) base44_22 &&
      basicTree 44 22 base44_22) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_22 : Prepared 44 22 := Or.inr ⟨base44_22,init44_22⟩
def base44_23 : Nat := baseWord 44 23
theorem init44_23 : initialOK (boxAt 44 23) (cachedGrid 44 23) base44_23 = true ∧
    basicTree 44 23 base44_23 = true := by
  have h : (initialOK (boxAt 44 23) (cachedGrid 44 23) base44_23 &&
      basicTree 44 23 base44_23) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_23 : Prepared 44 23 := Or.inr ⟨base44_23,init44_23⟩
def base44_24 : Nat := baseWord 44 24
theorem init44_24 : initialOK (boxAt 44 24) (cachedGrid 44 24) base44_24 = true ∧
    basicTree 44 24 base44_24 = true := by
  have h : (initialOK (boxAt 44 24) (cachedGrid 44 24) base44_24 &&
      basicTree 44 24 base44_24) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_24 : Prepared 44 24 := Or.inr ⟨base44_24,init44_24⟩
def base44_25 : Nat := baseWord 44 25
theorem init44_25 : initialOK (boxAt 44 25) (cachedGrid 44 25) base44_25 = true ∧
    basicTree 44 25 base44_25 = true := by
  have h : (initialOK (boxAt 44 25) (cachedGrid 44 25) base44_25 &&
      basicTree 44 25 base44_25) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_25 : Prepared 44 25 := Or.inr ⟨base44_25,init44_25⟩
def base44_26 : Nat := baseWord 44 26
theorem init44_26 : initialOK (boxAt 44 26) (cachedGrid 44 26) base44_26 = true ∧
    basicTree 44 26 base44_26 = true := by
  have h : (initialOK (boxAt 44 26) (cachedGrid 44 26) base44_26 &&
      basicTree 44 26 base44_26) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_26 : Prepared 44 26 := Or.inr ⟨base44_26,init44_26⟩
def base44_27 : Nat := baseWord 44 27
theorem init44_27 : initialOK (boxAt 44 27) (cachedGrid 44 27) base44_27 = true ∧
    basicTree 44 27 base44_27 = true := by
  have h : (initialOK (boxAt 44 27) (cachedGrid 44 27) base44_27 &&
      basicTree 44 27 base44_27) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_27 : Prepared 44 27 := Or.inr ⟨base44_27,init44_27⟩
def base44_28 : Nat := baseWord 44 28
theorem init44_28 : initialOK (boxAt 44 28) (cachedGrid 44 28) base44_28 = true ∧
    basicTree 44 28 base44_28 = true := by
  have h : (initialOK (boxAt 44 28) (cachedGrid 44 28) base44_28 &&
      basicTree 44 28 base44_28) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_28 : Prepared 44 28 := Or.inr ⟨base44_28,init44_28⟩
def base44_29 : Nat := baseWord 44 29
theorem init44_29 : initialOK (boxAt 44 29) (cachedGrid 44 29) base44_29 = true ∧
    basicTree 44 29 base44_29 = true := by
  have h : (initialOK (boxAt 44 29) (cachedGrid 44 29) base44_29 &&
      basicTree 44 29 base44_29) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_29 : Prepared 44 29 := Or.inr ⟨base44_29,init44_29⟩
def base44_30 : Nat := baseWord 44 30
theorem init44_30 : initialOK (boxAt 44 30) (cachedGrid 44 30) base44_30 = true ∧
    basicTree 44 30 base44_30 = true := by
  have h : (initialOK (boxAt 44 30) (cachedGrid 44 30) base44_30 &&
      basicTree 44 30 base44_30) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_30 : Prepared 44 30 := Or.inr ⟨base44_30,init44_30⟩
def base44_31 : Nat := baseWord 44 31
theorem init44_31 : initialOK (boxAt 44 31) (cachedGrid 44 31) base44_31 = true ∧
    basicTree 44 31 base44_31 = true := by
  have h : (initialOK (boxAt 44 31) (cachedGrid 44 31) base44_31 &&
      basicTree 44 31 base44_31) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_31 : Prepared 44 31 := Or.inr ⟨base44_31,init44_31⟩

end Stage8Universal.D512
