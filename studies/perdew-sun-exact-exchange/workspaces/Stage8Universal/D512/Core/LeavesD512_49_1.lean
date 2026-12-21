import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_16 : Nat := baseWord 49 16
theorem init49_16 : initialOK (boxAt 49 16) (cachedGrid 49 16) base49_16 = true ∧
    basicTree 49 16 base49_16 = true := by
  have h : (initialOK (boxAt 49 16) (cachedGrid 49 16) base49_16 &&
      basicTree 49 16 base49_16) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_16 : Prepared 49 16 := Or.inr ⟨base49_16,init49_16⟩
def base49_17 : Nat := baseWord 49 17
theorem init49_17 : initialOK (boxAt 49 17) (cachedGrid 49 17) base49_17 = true ∧
    basicTree 49 17 base49_17 = true := by
  have h : (initialOK (boxAt 49 17) (cachedGrid 49 17) base49_17 &&
      basicTree 49 17 base49_17) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_17 : Prepared 49 17 := Or.inr ⟨base49_17,init49_17⟩
def base49_18 : Nat := baseWord 49 18
theorem init49_18 : initialOK (boxAt 49 18) (cachedGrid 49 18) base49_18 = true ∧
    basicTree 49 18 base49_18 = true := by
  have h : (initialOK (boxAt 49 18) (cachedGrid 49 18) base49_18 &&
      basicTree 49 18 base49_18) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_18 : Prepared 49 18 := Or.inr ⟨base49_18,init49_18⟩
def base49_19 : Nat := baseWord 49 19
theorem init49_19 : initialOK (boxAt 49 19) (cachedGrid 49 19) base49_19 = true ∧
    basicTree 49 19 base49_19 = true := by
  have h : (initialOK (boxAt 49 19) (cachedGrid 49 19) base49_19 &&
      basicTree 49 19 base49_19) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_19 : Prepared 49 19 := Or.inr ⟨base49_19,init49_19⟩
def base49_20 : Nat := baseWord 49 20
theorem init49_20 : initialOK (boxAt 49 20) (cachedGrid 49 20) base49_20 = true ∧
    basicTree 49 20 base49_20 = true := by
  have h : (initialOK (boxAt 49 20) (cachedGrid 49 20) base49_20 &&
      basicTree 49 20 base49_20) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_20 : Prepared 49 20 := Or.inr ⟨base49_20,init49_20⟩
def base49_21 : Nat := baseWord 49 21
theorem init49_21 : initialOK (boxAt 49 21) (cachedGrid 49 21) base49_21 = true ∧
    basicTree 49 21 base49_21 = true := by
  have h : (initialOK (boxAt 49 21) (cachedGrid 49 21) base49_21 &&
      basicTree 49 21 base49_21) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_21 : Prepared 49 21 := Or.inr ⟨base49_21,init49_21⟩
def base49_22 : Nat := baseWord 49 22
theorem init49_22 : initialOK (boxAt 49 22) (cachedGrid 49 22) base49_22 = true ∧
    basicTree 49 22 base49_22 = true := by
  have h : (initialOK (boxAt 49 22) (cachedGrid 49 22) base49_22 &&
      basicTree 49 22 base49_22) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_22 : Prepared 49 22 := Or.inr ⟨base49_22,init49_22⟩
def base49_23 : Nat := baseWord 49 23
theorem init49_23 : initialOK (boxAt 49 23) (cachedGrid 49 23) base49_23 = true ∧
    basicTree 49 23 base49_23 = true := by
  have h : (initialOK (boxAt 49 23) (cachedGrid 49 23) base49_23 &&
      basicTree 49 23 base49_23) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_23 : Prepared 49 23 := Or.inr ⟨base49_23,init49_23⟩
def base49_24 : Nat := baseWord 49 24
theorem init49_24 : initialOK (boxAt 49 24) (cachedGrid 49 24) base49_24 = true ∧
    basicTree 49 24 base49_24 = true := by
  have h : (initialOK (boxAt 49 24) (cachedGrid 49 24) base49_24 &&
      basicTree 49 24 base49_24) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_24 : Prepared 49 24 := Or.inr ⟨base49_24,init49_24⟩
def base49_25 : Nat := baseWord 49 25
theorem init49_25 : initialOK (boxAt 49 25) (cachedGrid 49 25) base49_25 = true ∧
    basicTree 49 25 base49_25 = true := by
  have h : (initialOK (boxAt 49 25) (cachedGrid 49 25) base49_25 &&
      basicTree 49 25 base49_25) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_25 : Prepared 49 25 := Or.inr ⟨base49_25,init49_25⟩
def base49_26 : Nat := baseWord 49 26
theorem init49_26 : initialOK (boxAt 49 26) (cachedGrid 49 26) base49_26 = true ∧
    basicTree 49 26 base49_26 = true := by
  have h : (initialOK (boxAt 49 26) (cachedGrid 49 26) base49_26 &&
      basicTree 49 26 base49_26) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_26 : Prepared 49 26 := Or.inr ⟨base49_26,init49_26⟩
def base49_27 : Nat := baseWord 49 27
theorem init49_27 : initialOK (boxAt 49 27) (cachedGrid 49 27) base49_27 = true ∧
    basicTree 49 27 base49_27 = true := by
  have h : (initialOK (boxAt 49 27) (cachedGrid 49 27) base49_27 &&
      basicTree 49 27 base49_27) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_27 : Prepared 49 27 := Or.inr ⟨base49_27,init49_27⟩
def base49_28 : Nat := baseWord 49 28
theorem init49_28 : initialOK (boxAt 49 28) (cachedGrid 49 28) base49_28 = true ∧
    basicTree 49 28 base49_28 = true := by
  have h : (initialOK (boxAt 49 28) (cachedGrid 49 28) base49_28 &&
      basicTree 49 28 base49_28) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_28 : Prepared 49 28 := Or.inr ⟨base49_28,init49_28⟩
def base49_29 : Nat := baseWord 49 29
theorem init49_29 : initialOK (boxAt 49 29) (cachedGrid 49 29) base49_29 = true ∧
    basicTree 49 29 base49_29 = true := by
  have h : (initialOK (boxAt 49 29) (cachedGrid 49 29) base49_29 &&
      basicTree 49 29 base49_29) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_29 : Prepared 49 29 := Or.inr ⟨base49_29,init49_29⟩
def base49_30 : Nat := baseWord 49 30
theorem init49_30 : initialOK (boxAt 49 30) (cachedGrid 49 30) base49_30 = true ∧
    basicTree 49 30 base49_30 = true := by
  have h : (initialOK (boxAt 49 30) (cachedGrid 49 30) base49_30 &&
      basicTree 49 30 base49_30) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_30 : Prepared 49 30 := Or.inr ⟨base49_30,init49_30⟩
def base49_31 : Nat := baseWord 49 31
theorem init49_31 : initialOK (boxAt 49 31) (cachedGrid 49 31) base49_31 = true ∧
    basicTree 49 31 base49_31 = true := by
  have h : (initialOK (boxAt 49 31) (cachedGrid 49 31) base49_31 &&
      basicTree 49 31 base49_31) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_31 : Prepared 49 31 := Or.inr ⟨base49_31,init49_31⟩

end Stage8Universal.D512
