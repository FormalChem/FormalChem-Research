import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base61_16 : Nat := baseWord 61 16
theorem init61_16 : initialOK (boxAt 61 16) (cachedGrid 61 16) base61_16 = true ∧
    basicTree 61 16 base61_16 = true := by
  have h : (initialOK (boxAt 61 16) (cachedGrid 61 16) base61_16 &&
      basicTree 61 16 base61_16) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_16 : Prepared 61 16 := Or.inr ⟨base61_16,init61_16⟩
def base61_17 : Nat := baseWord 61 17
theorem init61_17 : initialOK (boxAt 61 17) (cachedGrid 61 17) base61_17 = true ∧
    basicTree 61 17 base61_17 = true := by
  have h : (initialOK (boxAt 61 17) (cachedGrid 61 17) base61_17 &&
      basicTree 61 17 base61_17) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_17 : Prepared 61 17 := Or.inr ⟨base61_17,init61_17⟩
def base61_18 : Nat := baseWord 61 18
theorem init61_18 : initialOK (boxAt 61 18) (cachedGrid 61 18) base61_18 = true ∧
    basicTree 61 18 base61_18 = true := by
  have h : (initialOK (boxAt 61 18) (cachedGrid 61 18) base61_18 &&
      basicTree 61 18 base61_18) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_18 : Prepared 61 18 := Or.inr ⟨base61_18,init61_18⟩
def base61_19 : Nat := baseWord 61 19
theorem init61_19 : initialOK (boxAt 61 19) (cachedGrid 61 19) base61_19 = true ∧
    basicTree 61 19 base61_19 = true := by
  have h : (initialOK (boxAt 61 19) (cachedGrid 61 19) base61_19 &&
      basicTree 61 19 base61_19) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_19 : Prepared 61 19 := Or.inr ⟨base61_19,init61_19⟩
def base61_20 : Nat := baseWord 61 20
theorem init61_20 : initialOK (boxAt 61 20) (cachedGrid 61 20) base61_20 = true ∧
    basicTree 61 20 base61_20 = true := by
  have h : (initialOK (boxAt 61 20) (cachedGrid 61 20) base61_20 &&
      basicTree 61 20 base61_20) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_20 : Prepared 61 20 := Or.inr ⟨base61_20,init61_20⟩
def base61_21 : Nat := baseWord 61 21
theorem init61_21 : initialOK (boxAt 61 21) (cachedGrid 61 21) base61_21 = true ∧
    basicTree 61 21 base61_21 = true := by
  have h : (initialOK (boxAt 61 21) (cachedGrid 61 21) base61_21 &&
      basicTree 61 21 base61_21) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_21 : Prepared 61 21 := Or.inr ⟨base61_21,init61_21⟩
def base61_22 : Nat := baseWord 61 22
theorem init61_22 : initialOK (boxAt 61 22) (cachedGrid 61 22) base61_22 = true ∧
    basicTree 61 22 base61_22 = true := by
  have h : (initialOK (boxAt 61 22) (cachedGrid 61 22) base61_22 &&
      basicTree 61 22 base61_22) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_22 : Prepared 61 22 := Or.inr ⟨base61_22,init61_22⟩
def base61_23 : Nat := baseWord 61 23
theorem init61_23 : initialOK (boxAt 61 23) (cachedGrid 61 23) base61_23 = true ∧
    basicTree 61 23 base61_23 = true := by
  have h : (initialOK (boxAt 61 23) (cachedGrid 61 23) base61_23 &&
      basicTree 61 23 base61_23) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_23 : Prepared 61 23 := Or.inr ⟨base61_23,init61_23⟩
def base61_24 : Nat := baseWord 61 24
theorem init61_24 : initialOK (boxAt 61 24) (cachedGrid 61 24) base61_24 = true ∧
    basicTree 61 24 base61_24 = true := by
  have h : (initialOK (boxAt 61 24) (cachedGrid 61 24) base61_24 &&
      basicTree 61 24 base61_24) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_24 : Prepared 61 24 := Or.inr ⟨base61_24,init61_24⟩
def base61_25 : Nat := baseWord 61 25
theorem init61_25 : initialOK (boxAt 61 25) (cachedGrid 61 25) base61_25 = true ∧
    basicTree 61 25 base61_25 = true := by
  have h : (initialOK (boxAt 61 25) (cachedGrid 61 25) base61_25 &&
      basicTree 61 25 base61_25) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_25 : Prepared 61 25 := Or.inr ⟨base61_25,init61_25⟩
def base61_26 : Nat := baseWord 61 26
theorem init61_26 : initialOK (boxAt 61 26) (cachedGrid 61 26) base61_26 = true ∧
    basicTree 61 26 base61_26 = true := by
  have h : (initialOK (boxAt 61 26) (cachedGrid 61 26) base61_26 &&
      basicTree 61 26 base61_26) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_26 : Prepared 61 26 := Or.inr ⟨base61_26,init61_26⟩
def base61_27 : Nat := baseWord 61 27
theorem init61_27 : initialOK (boxAt 61 27) (cachedGrid 61 27) base61_27 = true ∧
    basicTree 61 27 base61_27 = true := by
  have h : (initialOK (boxAt 61 27) (cachedGrid 61 27) base61_27 &&
      basicTree 61 27 base61_27) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_27 : Prepared 61 27 := Or.inr ⟨base61_27,init61_27⟩
def base61_28 : Nat := baseWord 61 28
theorem init61_28 : initialOK (boxAt 61 28) (cachedGrid 61 28) base61_28 = true ∧
    basicTree 61 28 base61_28 = true := by
  have h : (initialOK (boxAt 61 28) (cachedGrid 61 28) base61_28 &&
      basicTree 61 28 base61_28) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_28 : Prepared 61 28 := Or.inr ⟨base61_28,init61_28⟩
def base61_29 : Nat := baseWord 61 29
theorem init61_29 : initialOK (boxAt 61 29) (cachedGrid 61 29) base61_29 = true ∧
    basicTree 61 29 base61_29 = true := by
  have h : (initialOK (boxAt 61 29) (cachedGrid 61 29) base61_29 &&
      basicTree 61 29 base61_29) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_29 : Prepared 61 29 := Or.inr ⟨base61_29,init61_29⟩
def base61_30 : Nat := baseWord 61 30
theorem init61_30 : initialOK (boxAt 61 30) (cachedGrid 61 30) base61_30 = true ∧
    basicTree 61 30 base61_30 = true := by
  have h : (initialOK (boxAt 61 30) (cachedGrid 61 30) base61_30 &&
      basicTree 61 30 base61_30) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_30 : Prepared 61 30 := Or.inr ⟨base61_30,init61_30⟩
def base61_31 : Nat := baseWord 61 31
theorem init61_31 : initialOK (boxAt 61 31) (cachedGrid 61 31) base61_31 = true ∧
    basicTree 61 31 base61_31 = true := by
  have h : (initialOK (boxAt 61 31) (cachedGrid 61 31) base61_31 &&
      basicTree 61 31 base61_31) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_31 : Prepared 61 31 := Or.inr ⟨base61_31,init61_31⟩

end Stage8Universal.D512
