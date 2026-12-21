import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base62_16 : Nat := baseWord 62 16
theorem init62_16 : initialOK (boxAt 62 16) (cachedGrid 62 16) base62_16 = true ∧
    basicTree 62 16 base62_16 = true := by
  have h : (initialOK (boxAt 62 16) (cachedGrid 62 16) base62_16 &&
      basicTree 62 16 base62_16) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_16 : Prepared 62 16 := Or.inr ⟨base62_16,init62_16⟩
def base62_17 : Nat := baseWord 62 17
theorem init62_17 : initialOK (boxAt 62 17) (cachedGrid 62 17) base62_17 = true ∧
    basicTree 62 17 base62_17 = true := by
  have h : (initialOK (boxAt 62 17) (cachedGrid 62 17) base62_17 &&
      basicTree 62 17 base62_17) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_17 : Prepared 62 17 := Or.inr ⟨base62_17,init62_17⟩
def base62_18 : Nat := baseWord 62 18
theorem init62_18 : initialOK (boxAt 62 18) (cachedGrid 62 18) base62_18 = true ∧
    basicTree 62 18 base62_18 = true := by
  have h : (initialOK (boxAt 62 18) (cachedGrid 62 18) base62_18 &&
      basicTree 62 18 base62_18) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_18 : Prepared 62 18 := Or.inr ⟨base62_18,init62_18⟩
def base62_19 : Nat := baseWord 62 19
theorem init62_19 : initialOK (boxAt 62 19) (cachedGrid 62 19) base62_19 = true ∧
    basicTree 62 19 base62_19 = true := by
  have h : (initialOK (boxAt 62 19) (cachedGrid 62 19) base62_19 &&
      basicTree 62 19 base62_19) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_19 : Prepared 62 19 := Or.inr ⟨base62_19,init62_19⟩
def base62_20 : Nat := baseWord 62 20
theorem init62_20 : initialOK (boxAt 62 20) (cachedGrid 62 20) base62_20 = true ∧
    basicTree 62 20 base62_20 = true := by
  have h : (initialOK (boxAt 62 20) (cachedGrid 62 20) base62_20 &&
      basicTree 62 20 base62_20) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_20 : Prepared 62 20 := Or.inr ⟨base62_20,init62_20⟩
def base62_21 : Nat := baseWord 62 21
theorem init62_21 : initialOK (boxAt 62 21) (cachedGrid 62 21) base62_21 = true ∧
    basicTree 62 21 base62_21 = true := by
  have h : (initialOK (boxAt 62 21) (cachedGrid 62 21) base62_21 &&
      basicTree 62 21 base62_21) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_21 : Prepared 62 21 := Or.inr ⟨base62_21,init62_21⟩
def base62_22 : Nat := baseWord 62 22
theorem init62_22 : initialOK (boxAt 62 22) (cachedGrid 62 22) base62_22 = true ∧
    basicTree 62 22 base62_22 = true := by
  have h : (initialOK (boxAt 62 22) (cachedGrid 62 22) base62_22 &&
      basicTree 62 22 base62_22) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_22 : Prepared 62 22 := Or.inr ⟨base62_22,init62_22⟩
def base62_23 : Nat := baseWord 62 23
theorem init62_23 : initialOK (boxAt 62 23) (cachedGrid 62 23) base62_23 = true ∧
    basicTree 62 23 base62_23 = true := by
  have h : (initialOK (boxAt 62 23) (cachedGrid 62 23) base62_23 &&
      basicTree 62 23 base62_23) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_23 : Prepared 62 23 := Or.inr ⟨base62_23,init62_23⟩
def base62_24 : Nat := baseWord 62 24
theorem init62_24 : initialOK (boxAt 62 24) (cachedGrid 62 24) base62_24 = true ∧
    basicTree 62 24 base62_24 = true := by
  have h : (initialOK (boxAt 62 24) (cachedGrid 62 24) base62_24 &&
      basicTree 62 24 base62_24) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_24 : Prepared 62 24 := Or.inr ⟨base62_24,init62_24⟩
def base62_25 : Nat := baseWord 62 25
theorem init62_25 : initialOK (boxAt 62 25) (cachedGrid 62 25) base62_25 = true ∧
    basicTree 62 25 base62_25 = true := by
  have h : (initialOK (boxAt 62 25) (cachedGrid 62 25) base62_25 &&
      basicTree 62 25 base62_25) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_25 : Prepared 62 25 := Or.inr ⟨base62_25,init62_25⟩
def base62_26 : Nat := baseWord 62 26
theorem init62_26 : initialOK (boxAt 62 26) (cachedGrid 62 26) base62_26 = true ∧
    basicTree 62 26 base62_26 = true := by
  have h : (initialOK (boxAt 62 26) (cachedGrid 62 26) base62_26 &&
      basicTree 62 26 base62_26) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_26 : Prepared 62 26 := Or.inr ⟨base62_26,init62_26⟩
def base62_27 : Nat := baseWord 62 27
theorem init62_27 : initialOK (boxAt 62 27) (cachedGrid 62 27) base62_27 = true ∧
    basicTree 62 27 base62_27 = true := by
  have h : (initialOK (boxAt 62 27) (cachedGrid 62 27) base62_27 &&
      basicTree 62 27 base62_27) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_27 : Prepared 62 27 := Or.inr ⟨base62_27,init62_27⟩
def base62_28 : Nat := baseWord 62 28
theorem init62_28 : initialOK (boxAt 62 28) (cachedGrid 62 28) base62_28 = true ∧
    basicTree 62 28 base62_28 = true := by
  have h : (initialOK (boxAt 62 28) (cachedGrid 62 28) base62_28 &&
      basicTree 62 28 base62_28) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_28 : Prepared 62 28 := Or.inr ⟨base62_28,init62_28⟩
def base62_29 : Nat := baseWord 62 29
theorem init62_29 : initialOK (boxAt 62 29) (cachedGrid 62 29) base62_29 = true ∧
    basicTree 62 29 base62_29 = true := by
  have h : (initialOK (boxAt 62 29) (cachedGrid 62 29) base62_29 &&
      basicTree 62 29 base62_29) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_29 : Prepared 62 29 := Or.inr ⟨base62_29,init62_29⟩
def base62_30 : Nat := baseWord 62 30
theorem init62_30 : initialOK (boxAt 62 30) (cachedGrid 62 30) base62_30 = true ∧
    basicTree 62 30 base62_30 = true := by
  have h : (initialOK (boxAt 62 30) (cachedGrid 62 30) base62_30 &&
      basicTree 62 30 base62_30) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_30 : Prepared 62 30 := Or.inr ⟨base62_30,init62_30⟩
def base62_31 : Nat := baseWord 62 31
theorem init62_31 : initialOK (boxAt 62 31) (cachedGrid 62 31) base62_31 = true ∧
    basicTree 62 31 base62_31 = true := by
  have h : (initialOK (boxAt 62 31) (cachedGrid 62 31) base62_31 &&
      basicTree 62 31 base62_31) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_31 : Prepared 62 31 := Or.inr ⟨base62_31,init62_31⟩

end Stage8Universal.D512
