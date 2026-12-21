import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base77_16 : Nat := baseWord 77 16
theorem init77_16 : initialOK (boxAt 77 16) (cachedGrid 77 16) base77_16 = true ∧
    basicTree 77 16 base77_16 = true := by
  have h : (initialOK (boxAt 77 16) (cachedGrid 77 16) base77_16 &&
      basicTree 77 16 base77_16) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_16 : Prepared 77 16 := Or.inr ⟨base77_16,init77_16⟩
def base77_17 : Nat := baseWord 77 17
theorem init77_17 : initialOK (boxAt 77 17) (cachedGrid 77 17) base77_17 = true ∧
    basicTree 77 17 base77_17 = true := by
  have h : (initialOK (boxAt 77 17) (cachedGrid 77 17) base77_17 &&
      basicTree 77 17 base77_17) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_17 : Prepared 77 17 := Or.inr ⟨base77_17,init77_17⟩
def base77_18 : Nat := baseWord 77 18
theorem init77_18 : initialOK (boxAt 77 18) (cachedGrid 77 18) base77_18 = true ∧
    basicTree 77 18 base77_18 = true := by
  have h : (initialOK (boxAt 77 18) (cachedGrid 77 18) base77_18 &&
      basicTree 77 18 base77_18) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_18 : Prepared 77 18 := Or.inr ⟨base77_18,init77_18⟩
def base77_19 : Nat := baseWord 77 19
theorem init77_19 : initialOK (boxAt 77 19) (cachedGrid 77 19) base77_19 = true ∧
    basicTree 77 19 base77_19 = true := by
  have h : (initialOK (boxAt 77 19) (cachedGrid 77 19) base77_19 &&
      basicTree 77 19 base77_19) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_19 : Prepared 77 19 := Or.inr ⟨base77_19,init77_19⟩
def base77_20 : Nat := baseWord 77 20
theorem init77_20 : initialOK (boxAt 77 20) (cachedGrid 77 20) base77_20 = true ∧
    basicTree 77 20 base77_20 = true := by
  have h : (initialOK (boxAt 77 20) (cachedGrid 77 20) base77_20 &&
      basicTree 77 20 base77_20) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_20 : Prepared 77 20 := Or.inr ⟨base77_20,init77_20⟩
def base77_21 : Nat := baseWord 77 21
theorem init77_21 : initialOK (boxAt 77 21) (cachedGrid 77 21) base77_21 = true ∧
    basicTree 77 21 base77_21 = true := by
  have h : (initialOK (boxAt 77 21) (cachedGrid 77 21) base77_21 &&
      basicTree 77 21 base77_21) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_21 : Prepared 77 21 := Or.inr ⟨base77_21,init77_21⟩
def base77_22 : Nat := baseWord 77 22
theorem init77_22 : initialOK (boxAt 77 22) (cachedGrid 77 22) base77_22 = true ∧
    basicTree 77 22 base77_22 = true := by
  have h : (initialOK (boxAt 77 22) (cachedGrid 77 22) base77_22 &&
      basicTree 77 22 base77_22) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_22 : Prepared 77 22 := Or.inr ⟨base77_22,init77_22⟩
def base77_23 : Nat := baseWord 77 23
theorem init77_23 : initialOK (boxAt 77 23) (cachedGrid 77 23) base77_23 = true ∧
    basicTree 77 23 base77_23 = true := by
  have h : (initialOK (boxAt 77 23) (cachedGrid 77 23) base77_23 &&
      basicTree 77 23 base77_23) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_23 : Prepared 77 23 := Or.inr ⟨base77_23,init77_23⟩
def base77_24 : Nat := baseWord 77 24
theorem init77_24 : initialOK (boxAt 77 24) (cachedGrid 77 24) base77_24 = true ∧
    basicTree 77 24 base77_24 = true := by
  have h : (initialOK (boxAt 77 24) (cachedGrid 77 24) base77_24 &&
      basicTree 77 24 base77_24) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_24 : Prepared 77 24 := Or.inr ⟨base77_24,init77_24⟩
def base77_25 : Nat := baseWord 77 25
theorem init77_25 : initialOK (boxAt 77 25) (cachedGrid 77 25) base77_25 = true ∧
    basicTree 77 25 base77_25 = true := by
  have h : (initialOK (boxAt 77 25) (cachedGrid 77 25) base77_25 &&
      basicTree 77 25 base77_25) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_25 : Prepared 77 25 := Or.inr ⟨base77_25,init77_25⟩
def base77_26 : Nat := baseWord 77 26
theorem init77_26 : initialOK (boxAt 77 26) (cachedGrid 77 26) base77_26 = true ∧
    basicTree 77 26 base77_26 = true := by
  have h : (initialOK (boxAt 77 26) (cachedGrid 77 26) base77_26 &&
      basicTree 77 26 base77_26) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_26 : Prepared 77 26 := Or.inr ⟨base77_26,init77_26⟩
def base77_27 : Nat := baseWord 77 27
theorem init77_27 : initialOK (boxAt 77 27) (cachedGrid 77 27) base77_27 = true ∧
    basicTree 77 27 base77_27 = true := by
  have h : (initialOK (boxAt 77 27) (cachedGrid 77 27) base77_27 &&
      basicTree 77 27 base77_27) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_27 : Prepared 77 27 := Or.inr ⟨base77_27,init77_27⟩
def base77_28 : Nat := baseWord 77 28
theorem init77_28 : initialOK (boxAt 77 28) (cachedGrid 77 28) base77_28 = true ∧
    basicTree 77 28 base77_28 = true := by
  have h : (initialOK (boxAt 77 28) (cachedGrid 77 28) base77_28 &&
      basicTree 77 28 base77_28) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_28 : Prepared 77 28 := Or.inr ⟨base77_28,init77_28⟩
theorem prep77_29 : Prepared 77 29 := Or.inl (by decide +kernel)
theorem prep77_30 : Prepared 77 30 := Or.inl (by decide +kernel)
theorem prep77_31 : Prepared 77 31 := Or.inl (by decide +kernel)

end Stage8Universal.D512
