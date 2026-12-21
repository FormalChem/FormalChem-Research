import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base43_16 : Nat := baseWord 43 16
theorem init43_16 : initialOK (boxAt 43 16) (cachedGrid 43 16) base43_16 = true ∧
    basicTree 43 16 base43_16 = true := by
  have h : (initialOK (boxAt 43 16) (cachedGrid 43 16) base43_16 &&
      basicTree 43 16 base43_16) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_16 : Prepared 43 16 := Or.inr ⟨base43_16,init43_16⟩
def base43_17 : Nat := baseWord 43 17
theorem init43_17 : initialOK (boxAt 43 17) (cachedGrid 43 17) base43_17 = true ∧
    basicTree 43 17 base43_17 = true := by
  have h : (initialOK (boxAt 43 17) (cachedGrid 43 17) base43_17 &&
      basicTree 43 17 base43_17) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_17 : Prepared 43 17 := Or.inr ⟨base43_17,init43_17⟩
def base43_18 : Nat := baseWord 43 18
theorem init43_18 : initialOK (boxAt 43 18) (cachedGrid 43 18) base43_18 = true ∧
    basicTree 43 18 base43_18 = true := by
  have h : (initialOK (boxAt 43 18) (cachedGrid 43 18) base43_18 &&
      basicTree 43 18 base43_18) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_18 : Prepared 43 18 := Or.inr ⟨base43_18,init43_18⟩
def base43_19 : Nat := baseWord 43 19
theorem init43_19 : initialOK (boxAt 43 19) (cachedGrid 43 19) base43_19 = true ∧
    basicTree 43 19 base43_19 = true := by
  have h : (initialOK (boxAt 43 19) (cachedGrid 43 19) base43_19 &&
      basicTree 43 19 base43_19) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_19 : Prepared 43 19 := Or.inr ⟨base43_19,init43_19⟩
def base43_20 : Nat := baseWord 43 20
theorem init43_20 : initialOK (boxAt 43 20) (cachedGrid 43 20) base43_20 = true ∧
    basicTree 43 20 base43_20 = true := by
  have h : (initialOK (boxAt 43 20) (cachedGrid 43 20) base43_20 &&
      basicTree 43 20 base43_20) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_20 : Prepared 43 20 := Or.inr ⟨base43_20,init43_20⟩
def base43_21 : Nat := baseWord 43 21
theorem init43_21 : initialOK (boxAt 43 21) (cachedGrid 43 21) base43_21 = true ∧
    basicTree 43 21 base43_21 = true := by
  have h : (initialOK (boxAt 43 21) (cachedGrid 43 21) base43_21 &&
      basicTree 43 21 base43_21) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_21 : Prepared 43 21 := Or.inr ⟨base43_21,init43_21⟩
def base43_22 : Nat := baseWord 43 22
theorem init43_22 : initialOK (boxAt 43 22) (cachedGrid 43 22) base43_22 = true ∧
    basicTree 43 22 base43_22 = true := by
  have h : (initialOK (boxAt 43 22) (cachedGrid 43 22) base43_22 &&
      basicTree 43 22 base43_22) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_22 : Prepared 43 22 := Or.inr ⟨base43_22,init43_22⟩
def base43_23 : Nat := baseWord 43 23
theorem init43_23 : initialOK (boxAt 43 23) (cachedGrid 43 23) base43_23 = true ∧
    basicTree 43 23 base43_23 = true := by
  have h : (initialOK (boxAt 43 23) (cachedGrid 43 23) base43_23 &&
      basicTree 43 23 base43_23) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_23 : Prepared 43 23 := Or.inr ⟨base43_23,init43_23⟩
def base43_24 : Nat := baseWord 43 24
theorem init43_24 : initialOK (boxAt 43 24) (cachedGrid 43 24) base43_24 = true ∧
    basicTree 43 24 base43_24 = true := by
  have h : (initialOK (boxAt 43 24) (cachedGrid 43 24) base43_24 &&
      basicTree 43 24 base43_24) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_24 : Prepared 43 24 := Or.inr ⟨base43_24,init43_24⟩
def base43_25 : Nat := baseWord 43 25
theorem init43_25 : initialOK (boxAt 43 25) (cachedGrid 43 25) base43_25 = true ∧
    basicTree 43 25 base43_25 = true := by
  have h : (initialOK (boxAt 43 25) (cachedGrid 43 25) base43_25 &&
      basicTree 43 25 base43_25) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_25 : Prepared 43 25 := Or.inr ⟨base43_25,init43_25⟩
def base43_26 : Nat := baseWord 43 26
theorem init43_26 : initialOK (boxAt 43 26) (cachedGrid 43 26) base43_26 = true ∧
    basicTree 43 26 base43_26 = true := by
  have h : (initialOK (boxAt 43 26) (cachedGrid 43 26) base43_26 &&
      basicTree 43 26 base43_26) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_26 : Prepared 43 26 := Or.inr ⟨base43_26,init43_26⟩
def base43_27 : Nat := baseWord 43 27
theorem init43_27 : initialOK (boxAt 43 27) (cachedGrid 43 27) base43_27 = true ∧
    basicTree 43 27 base43_27 = true := by
  have h : (initialOK (boxAt 43 27) (cachedGrid 43 27) base43_27 &&
      basicTree 43 27 base43_27) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_27 : Prepared 43 27 := Or.inr ⟨base43_27,init43_27⟩
def base43_28 : Nat := baseWord 43 28
theorem init43_28 : initialOK (boxAt 43 28) (cachedGrid 43 28) base43_28 = true ∧
    basicTree 43 28 base43_28 = true := by
  have h : (initialOK (boxAt 43 28) (cachedGrid 43 28) base43_28 &&
      basicTree 43 28 base43_28) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_28 : Prepared 43 28 := Or.inr ⟨base43_28,init43_28⟩
def base43_29 : Nat := baseWord 43 29
theorem init43_29 : initialOK (boxAt 43 29) (cachedGrid 43 29) base43_29 = true ∧
    basicTree 43 29 base43_29 = true := by
  have h : (initialOK (boxAt 43 29) (cachedGrid 43 29) base43_29 &&
      basicTree 43 29 base43_29) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_29 : Prepared 43 29 := Or.inr ⟨base43_29,init43_29⟩
def base43_30 : Nat := baseWord 43 30
theorem init43_30 : initialOK (boxAt 43 30) (cachedGrid 43 30) base43_30 = true ∧
    basicTree 43 30 base43_30 = true := by
  have h : (initialOK (boxAt 43 30) (cachedGrid 43 30) base43_30 &&
      basicTree 43 30 base43_30) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_30 : Prepared 43 30 := Or.inr ⟨base43_30,init43_30⟩
def base43_31 : Nat := baseWord 43 31
theorem init43_31 : initialOK (boxAt 43 31) (cachedGrid 43 31) base43_31 = true ∧
    basicTree 43 31 base43_31 = true := by
  have h : (initialOK (boxAt 43 31) (cachedGrid 43 31) base43_31 &&
      basicTree 43 31 base43_31) = true := by
    rw [basicTree, treeAt_row 43 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep43_31 : Prepared 43 31 := Or.inr ⟨base43_31,init43_31⟩

end Stage8Universal.D512
