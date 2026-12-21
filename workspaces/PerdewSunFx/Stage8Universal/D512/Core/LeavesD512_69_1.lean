import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base69_16 : Nat := baseWord 69 16
theorem init69_16 : initialOK (boxAt 69 16) (cachedGrid 69 16) base69_16 = true ∧
    basicTree 69 16 base69_16 = true := by
  have h : (initialOK (boxAt 69 16) (cachedGrid 69 16) base69_16 &&
      basicTree 69 16 base69_16) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_16 : Prepared 69 16 := Or.inr ⟨base69_16,init69_16⟩
def base69_17 : Nat := baseWord 69 17
theorem init69_17 : initialOK (boxAt 69 17) (cachedGrid 69 17) base69_17 = true ∧
    basicTree 69 17 base69_17 = true := by
  have h : (initialOK (boxAt 69 17) (cachedGrid 69 17) base69_17 &&
      basicTree 69 17 base69_17) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_17 : Prepared 69 17 := Or.inr ⟨base69_17,init69_17⟩
def base69_18 : Nat := baseWord 69 18
theorem init69_18 : initialOK (boxAt 69 18) (cachedGrid 69 18) base69_18 = true ∧
    basicTree 69 18 base69_18 = true := by
  have h : (initialOK (boxAt 69 18) (cachedGrid 69 18) base69_18 &&
      basicTree 69 18 base69_18) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_18 : Prepared 69 18 := Or.inr ⟨base69_18,init69_18⟩
def base69_19 : Nat := baseWord 69 19
theorem init69_19 : initialOK (boxAt 69 19) (cachedGrid 69 19) base69_19 = true ∧
    basicTree 69 19 base69_19 = true := by
  have h : (initialOK (boxAt 69 19) (cachedGrid 69 19) base69_19 &&
      basicTree 69 19 base69_19) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_19 : Prepared 69 19 := Or.inr ⟨base69_19,init69_19⟩
def base69_20 : Nat := baseWord 69 20
theorem init69_20 : initialOK (boxAt 69 20) (cachedGrid 69 20) base69_20 = true ∧
    basicTree 69 20 base69_20 = true := by
  have h : (initialOK (boxAt 69 20) (cachedGrid 69 20) base69_20 &&
      basicTree 69 20 base69_20) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_20 : Prepared 69 20 := Or.inr ⟨base69_20,init69_20⟩
def base69_21 : Nat := baseWord 69 21
theorem init69_21 : initialOK (boxAt 69 21) (cachedGrid 69 21) base69_21 = true ∧
    basicTree 69 21 base69_21 = true := by
  have h : (initialOK (boxAt 69 21) (cachedGrid 69 21) base69_21 &&
      basicTree 69 21 base69_21) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_21 : Prepared 69 21 := Or.inr ⟨base69_21,init69_21⟩
def base69_22 : Nat := baseWord 69 22
theorem init69_22 : initialOK (boxAt 69 22) (cachedGrid 69 22) base69_22 = true ∧
    basicTree 69 22 base69_22 = true := by
  have h : (initialOK (boxAt 69 22) (cachedGrid 69 22) base69_22 &&
      basicTree 69 22 base69_22) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_22 : Prepared 69 22 := Or.inr ⟨base69_22,init69_22⟩
def base69_23 : Nat := baseWord 69 23
theorem init69_23 : initialOK (boxAt 69 23) (cachedGrid 69 23) base69_23 = true ∧
    basicTree 69 23 base69_23 = true := by
  have h : (initialOK (boxAt 69 23) (cachedGrid 69 23) base69_23 &&
      basicTree 69 23 base69_23) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_23 : Prepared 69 23 := Or.inr ⟨base69_23,init69_23⟩
def base69_24 : Nat := baseWord 69 24
theorem init69_24 : initialOK (boxAt 69 24) (cachedGrid 69 24) base69_24 = true ∧
    basicTree 69 24 base69_24 = true := by
  have h : (initialOK (boxAt 69 24) (cachedGrid 69 24) base69_24 &&
      basicTree 69 24 base69_24) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_24 : Prepared 69 24 := Or.inr ⟨base69_24,init69_24⟩
def base69_25 : Nat := baseWord 69 25
theorem init69_25 : initialOK (boxAt 69 25) (cachedGrid 69 25) base69_25 = true ∧
    basicTree 69 25 base69_25 = true := by
  have h : (initialOK (boxAt 69 25) (cachedGrid 69 25) base69_25 &&
      basicTree 69 25 base69_25) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_25 : Prepared 69 25 := Or.inr ⟨base69_25,init69_25⟩
def base69_26 : Nat := baseWord 69 26
theorem init69_26 : initialOK (boxAt 69 26) (cachedGrid 69 26) base69_26 = true ∧
    basicTree 69 26 base69_26 = true := by
  have h : (initialOK (boxAt 69 26) (cachedGrid 69 26) base69_26 &&
      basicTree 69 26 base69_26) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_26 : Prepared 69 26 := Or.inr ⟨base69_26,init69_26⟩
def base69_27 : Nat := baseWord 69 27
theorem init69_27 : initialOK (boxAt 69 27) (cachedGrid 69 27) base69_27 = true ∧
    basicTree 69 27 base69_27 = true := by
  have h : (initialOK (boxAt 69 27) (cachedGrid 69 27) base69_27 &&
      basicTree 69 27 base69_27) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_27 : Prepared 69 27 := Or.inr ⟨base69_27,init69_27⟩
def base69_28 : Nat := baseWord 69 28
theorem init69_28 : initialOK (boxAt 69 28) (cachedGrid 69 28) base69_28 = true ∧
    basicTree 69 28 base69_28 = true := by
  have h : (initialOK (boxAt 69 28) (cachedGrid 69 28) base69_28 &&
      basicTree 69 28 base69_28) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_28 : Prepared 69 28 := Or.inr ⟨base69_28,init69_28⟩
def base69_29 : Nat := baseWord 69 29
theorem init69_29 : initialOK (boxAt 69 29) (cachedGrid 69 29) base69_29 = true ∧
    basicTree 69 29 base69_29 = true := by
  have h : (initialOK (boxAt 69 29) (cachedGrid 69 29) base69_29 &&
      basicTree 69 29 base69_29) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_29 : Prepared 69 29 := Or.inr ⟨base69_29,init69_29⟩
def base69_30 : Nat := baseWord 69 30
theorem init69_30 : initialOK (boxAt 69 30) (cachedGrid 69 30) base69_30 = true ∧
    basicTree 69 30 base69_30 = true := by
  have h : (initialOK (boxAt 69 30) (cachedGrid 69 30) base69_30 &&
      basicTree 69 30 base69_30) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_30 : Prepared 69 30 := Or.inr ⟨base69_30,init69_30⟩
def base69_31 : Nat := baseWord 69 31
theorem init69_31 : initialOK (boxAt 69 31) (cachedGrid 69 31) base69_31 = true ∧
    basicTree 69 31 base69_31 = true := by
  have h : (initialOK (boxAt 69 31) (cachedGrid 69 31) base69_31 &&
      basicTree 69 31 base69_31) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_31 : Prepared 69 31 := Or.inr ⟨base69_31,init69_31⟩

end Stage8Universal.D512
