import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base64_16 : Nat := baseWord 64 16
theorem init64_16 : initialOK (boxAt 64 16) (cachedGrid 64 16) base64_16 = true ∧
    basicTree 64 16 base64_16 = true := by
  have h : (initialOK (boxAt 64 16) (cachedGrid 64 16) base64_16 &&
      basicTree 64 16 base64_16) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 16 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_16 : Prepared 64 16 := Or.inr ⟨base64_16,init64_16⟩
def base64_17 : Nat := baseWord 64 17
theorem init64_17 : initialOK (boxAt 64 17) (cachedGrid 64 17) base64_17 = true ∧
    basicTree 64 17 base64_17 = true := by
  have h : (initialOK (boxAt 64 17) (cachedGrid 64 17) base64_17 &&
      basicTree 64 17 base64_17) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 17 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_17 : Prepared 64 17 := Or.inr ⟨base64_17,init64_17⟩
def base64_18 : Nat := baseWord 64 18
theorem init64_18 : initialOK (boxAt 64 18) (cachedGrid 64 18) base64_18 = true ∧
    basicTree 64 18 base64_18 = true := by
  have h : (initialOK (boxAt 64 18) (cachedGrid 64 18) base64_18 &&
      basicTree 64 18 base64_18) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 18 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_18 : Prepared 64 18 := Or.inr ⟨base64_18,init64_18⟩
def base64_19 : Nat := baseWord 64 19
theorem init64_19 : initialOK (boxAt 64 19) (cachedGrid 64 19) base64_19 = true ∧
    basicTree 64 19 base64_19 = true := by
  have h : (initialOK (boxAt 64 19) (cachedGrid 64 19) base64_19 &&
      basicTree 64 19 base64_19) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 19 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_19 : Prepared 64 19 := Or.inr ⟨base64_19,init64_19⟩
def base64_20 : Nat := baseWord 64 20
theorem init64_20 : initialOK (boxAt 64 20) (cachedGrid 64 20) base64_20 = true ∧
    basicTree 64 20 base64_20 = true := by
  have h : (initialOK (boxAt 64 20) (cachedGrid 64 20) base64_20 &&
      basicTree 64 20 base64_20) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 20 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_20 : Prepared 64 20 := Or.inr ⟨base64_20,init64_20⟩
def base64_21 : Nat := baseWord 64 21
theorem init64_21 : initialOK (boxAt 64 21) (cachedGrid 64 21) base64_21 = true ∧
    basicTree 64 21 base64_21 = true := by
  have h : (initialOK (boxAt 64 21) (cachedGrid 64 21) base64_21 &&
      basicTree 64 21 base64_21) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 21 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_21 : Prepared 64 21 := Or.inr ⟨base64_21,init64_21⟩
def base64_22 : Nat := baseWord 64 22
theorem init64_22 : initialOK (boxAt 64 22) (cachedGrid 64 22) base64_22 = true ∧
    basicTree 64 22 base64_22 = true := by
  have h : (initialOK (boxAt 64 22) (cachedGrid 64 22) base64_22 &&
      basicTree 64 22 base64_22) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 22 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_22 : Prepared 64 22 := Or.inr ⟨base64_22,init64_22⟩
def base64_23 : Nat := baseWord 64 23
theorem init64_23 : initialOK (boxAt 64 23) (cachedGrid 64 23) base64_23 = true ∧
    basicTree 64 23 base64_23 = true := by
  have h : (initialOK (boxAt 64 23) (cachedGrid 64 23) base64_23 &&
      basicTree 64 23 base64_23) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 23 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_23 : Prepared 64 23 := Or.inr ⟨base64_23,init64_23⟩
def base64_24 : Nat := baseWord 64 24
theorem init64_24 : initialOK (boxAt 64 24) (cachedGrid 64 24) base64_24 = true ∧
    basicTree 64 24 base64_24 = true := by
  have h : (initialOK (boxAt 64 24) (cachedGrid 64 24) base64_24 &&
      basicTree 64 24 base64_24) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 24 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_24 : Prepared 64 24 := Or.inr ⟨base64_24,init64_24⟩
def base64_25 : Nat := baseWord 64 25
theorem init64_25 : initialOK (boxAt 64 25) (cachedGrid 64 25) base64_25 = true ∧
    basicTree 64 25 base64_25 = true := by
  have h : (initialOK (boxAt 64 25) (cachedGrid 64 25) base64_25 &&
      basicTree 64 25 base64_25) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 25 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_25 : Prepared 64 25 := Or.inr ⟨base64_25,init64_25⟩
def base64_26 : Nat := baseWord 64 26
theorem init64_26 : initialOK (boxAt 64 26) (cachedGrid 64 26) base64_26 = true ∧
    basicTree 64 26 base64_26 = true := by
  have h : (initialOK (boxAt 64 26) (cachedGrid 64 26) base64_26 &&
      basicTree 64 26 base64_26) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 26 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_26 : Prepared 64 26 := Or.inr ⟨base64_26,init64_26⟩
def base64_27 : Nat := baseWord 64 27
theorem init64_27 : initialOK (boxAt 64 27) (cachedGrid 64 27) base64_27 = true ∧
    basicTree 64 27 base64_27 = true := by
  have h : (initialOK (boxAt 64 27) (cachedGrid 64 27) base64_27 &&
      basicTree 64 27 base64_27) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 27 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_27 : Prepared 64 27 := Or.inr ⟨base64_27,init64_27⟩
def base64_28 : Nat := baseWord 64 28
theorem init64_28 : initialOK (boxAt 64 28) (cachedGrid 64 28) base64_28 = true ∧
    basicTree 64 28 base64_28 = true := by
  have h : (initialOK (boxAt 64 28) (cachedGrid 64 28) base64_28 &&
      basicTree 64 28 base64_28) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 28 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_28 : Prepared 64 28 := Or.inr ⟨base64_28,init64_28⟩
def base64_29 : Nat := baseWord 64 29
theorem init64_29 : initialOK (boxAt 64 29) (cachedGrid 64 29) base64_29 = true ∧
    basicTree 64 29 base64_29 = true := by
  have h : (initialOK (boxAt 64 29) (cachedGrid 64 29) base64_29 &&
      basicTree 64 29 base64_29) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 29 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_29 : Prepared 64 29 := Or.inr ⟨base64_29,init64_29⟩
def base64_30 : Nat := baseWord 64 30
theorem init64_30 : initialOK (boxAt 64 30) (cachedGrid 64 30) base64_30 = true ∧
    basicTree 64 30 base64_30 = true := by
  have h : (initialOK (boxAt 64 30) (cachedGrid 64 30) base64_30 &&
      basicTree 64 30 base64_30) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 30 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_30 : Prepared 64 30 := Or.inr ⟨base64_30,init64_30⟩
def base64_31 : Nat := baseWord 64 31
theorem init64_31 : initialOK (boxAt 64 31) (cachedGrid 64 31) base64_31 = true ∧
    basicTree 64 31 base64_31 = true := by
  have h : (initialOK (boxAt 64 31) (cachedGrid 64 31) base64_31 &&
      basicTree 64 31 base64_31) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 31 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_31 : Prepared 64 31 := Or.inr ⟨base64_31,init64_31⟩

end Stage8Universal.D512
