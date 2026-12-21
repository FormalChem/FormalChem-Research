import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_16 : Nat := baseWord 25 16
theorem init25_16 : initialOK (boxAt 25 16) (cachedGrid 25 16) base25_16 = true ∧
    basicTree 25 16 base25_16 = true := by
  have h : (initialOK (boxAt 25 16) (cachedGrid 25 16) base25_16 &&
      basicTree 25 16 base25_16) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_16 : Prepared 25 16 := Or.inr ⟨base25_16,init25_16⟩
def base25_17 : Nat := baseWord 25 17
theorem init25_17 : initialOK (boxAt 25 17) (cachedGrid 25 17) base25_17 = true ∧
    basicTree 25 17 base25_17 = true := by
  have h : (initialOK (boxAt 25 17) (cachedGrid 25 17) base25_17 &&
      basicTree 25 17 base25_17) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_17 : Prepared 25 17 := Or.inr ⟨base25_17,init25_17⟩
def base25_18 : Nat := baseWord 25 18
theorem init25_18 : initialOK (boxAt 25 18) (cachedGrid 25 18) base25_18 = true ∧
    basicTree 25 18 base25_18 = true := by
  have h : (initialOK (boxAt 25 18) (cachedGrid 25 18) base25_18 &&
      basicTree 25 18 base25_18) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_18 : Prepared 25 18 := Or.inr ⟨base25_18,init25_18⟩
def base25_19 : Nat := baseWord 25 19
theorem init25_19 : initialOK (boxAt 25 19) (cachedGrid 25 19) base25_19 = true ∧
    basicTree 25 19 base25_19 = true := by
  have h : (initialOK (boxAt 25 19) (cachedGrid 25 19) base25_19 &&
      basicTree 25 19 base25_19) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_19 : Prepared 25 19 := Or.inr ⟨base25_19,init25_19⟩
def base25_20 : Nat := baseWord 25 20
theorem init25_20 : initialOK (boxAt 25 20) (cachedGrid 25 20) base25_20 = true ∧
    basicTree 25 20 base25_20 = true := by
  have h : (initialOK (boxAt 25 20) (cachedGrid 25 20) base25_20 &&
      basicTree 25 20 base25_20) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_20 : Prepared 25 20 := Or.inr ⟨base25_20,init25_20⟩
def base25_21 : Nat := baseWord 25 21
theorem init25_21 : initialOK (boxAt 25 21) (cachedGrid 25 21) base25_21 = true ∧
    basicTree 25 21 base25_21 = true := by
  have h : (initialOK (boxAt 25 21) (cachedGrid 25 21) base25_21 &&
      basicTree 25 21 base25_21) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_21 : Prepared 25 21 := Or.inr ⟨base25_21,init25_21⟩
def base25_22 : Nat := baseWord 25 22
theorem init25_22 : initialOK (boxAt 25 22) (cachedGrid 25 22) base25_22 = true ∧
    basicTree 25 22 base25_22 = true := by
  have h : (initialOK (boxAt 25 22) (cachedGrid 25 22) base25_22 &&
      basicTree 25 22 base25_22) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_22 : Prepared 25 22 := Or.inr ⟨base25_22,init25_22⟩
def base25_23 : Nat := baseWord 25 23
theorem init25_23 : initialOK (boxAt 25 23) (cachedGrid 25 23) base25_23 = true ∧
    basicTree 25 23 base25_23 = true := by
  have h : (initialOK (boxAt 25 23) (cachedGrid 25 23) base25_23 &&
      basicTree 25 23 base25_23) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_23 : Prepared 25 23 := Or.inr ⟨base25_23,init25_23⟩
def base25_24 : Nat := baseWord 25 24
theorem init25_24 : initialOK (boxAt 25 24) (cachedGrid 25 24) base25_24 = true ∧
    basicTree 25 24 base25_24 = true := by
  have h : (initialOK (boxAt 25 24) (cachedGrid 25 24) base25_24 &&
      basicTree 25 24 base25_24) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_24 : Prepared 25 24 := Or.inr ⟨base25_24,init25_24⟩
def base25_25 : Nat := baseWord 25 25
theorem init25_25 : initialOK (boxAt 25 25) (cachedGrid 25 25) base25_25 = true ∧
    basicTree 25 25 base25_25 = true := by
  have h : (initialOK (boxAt 25 25) (cachedGrid 25 25) base25_25 &&
      basicTree 25 25 base25_25) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_25 : Prepared 25 25 := Or.inr ⟨base25_25,init25_25⟩
def base25_26 : Nat := baseWord 25 26
theorem init25_26 : initialOK (boxAt 25 26) (cachedGrid 25 26) base25_26 = true ∧
    basicTree 25 26 base25_26 = true := by
  have h : (initialOK (boxAt 25 26) (cachedGrid 25 26) base25_26 &&
      basicTree 25 26 base25_26) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_26 : Prepared 25 26 := Or.inr ⟨base25_26,init25_26⟩
def base25_27 : Nat := baseWord 25 27
theorem init25_27 : initialOK (boxAt 25 27) (cachedGrid 25 27) base25_27 = true ∧
    basicTree 25 27 base25_27 = true := by
  have h : (initialOK (boxAt 25 27) (cachedGrid 25 27) base25_27 &&
      basicTree 25 27 base25_27) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_27 : Prepared 25 27 := Or.inr ⟨base25_27,init25_27⟩
def base25_28 : Nat := baseWord 25 28
theorem init25_28 : initialOK (boxAt 25 28) (cachedGrid 25 28) base25_28 = true ∧
    basicTree 25 28 base25_28 = true := by
  have h : (initialOK (boxAt 25 28) (cachedGrid 25 28) base25_28 &&
      basicTree 25 28 base25_28) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_28 : Prepared 25 28 := Or.inr ⟨base25_28,init25_28⟩
def base25_29 : Nat := baseWord 25 29
theorem init25_29 : initialOK (boxAt 25 29) (cachedGrid 25 29) base25_29 = true ∧
    basicTree 25 29 base25_29 = true := by
  have h : (initialOK (boxAt 25 29) (cachedGrid 25 29) base25_29 &&
      basicTree 25 29 base25_29) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_29 : Prepared 25 29 := Or.inr ⟨base25_29,init25_29⟩
def base25_30 : Nat := baseWord 25 30
theorem init25_30 : initialOK (boxAt 25 30) (cachedGrid 25 30) base25_30 = true ∧
    basicTree 25 30 base25_30 = true := by
  have h : (initialOK (boxAt 25 30) (cachedGrid 25 30) base25_30 &&
      basicTree 25 30 base25_30) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_30 : Prepared 25 30 := Or.inr ⟨base25_30,init25_30⟩
def base25_31 : Nat := baseWord 25 31
theorem init25_31 : initialOK (boxAt 25 31) (cachedGrid 25 31) base25_31 = true ∧
    basicTree 25 31 base25_31 = true := by
  have h : (initialOK (boxAt 25 31) (cachedGrid 25 31) base25_31 &&
      basicTree 25 31 base25_31) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_31 : Prepared 25 31 := Or.inr ⟨base25_31,init25_31⟩

end Stage8Universal.D512
