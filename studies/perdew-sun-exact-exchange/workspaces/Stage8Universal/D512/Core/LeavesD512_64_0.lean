import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base64_0 : Nat := baseWord 64 0
theorem init64_0 : initialOK (boxAt 64 0) (cachedGrid 64 0) base64_0 = true ∧
    basicTree 64 0 base64_0 = true := by
  have h : (initialOK (boxAt 64 0) (cachedGrid 64 0) base64_0 &&
      basicTree 64 0 base64_0) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_0 : Prepared 64 0 := Or.inr ⟨base64_0,init64_0⟩
def base64_1 : Nat := baseWord 64 1
theorem init64_1 : initialOK (boxAt 64 1) (cachedGrid 64 1) base64_1 = true ∧
    basicTree 64 1 base64_1 = true := by
  have h : (initialOK (boxAt 64 1) (cachedGrid 64 1) base64_1 &&
      basicTree 64 1 base64_1) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_1 : Prepared 64 1 := Or.inr ⟨base64_1,init64_1⟩
def base64_2 : Nat := baseWord 64 2
theorem init64_2 : initialOK (boxAt 64 2) (cachedGrid 64 2) base64_2 = true ∧
    basicTree 64 2 base64_2 = true := by
  have h : (initialOK (boxAt 64 2) (cachedGrid 64 2) base64_2 &&
      basicTree 64 2 base64_2) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_2 : Prepared 64 2 := Or.inr ⟨base64_2,init64_2⟩
def base64_3 : Nat := baseWord 64 3
theorem init64_3 : initialOK (boxAt 64 3) (cachedGrid 64 3) base64_3 = true ∧
    basicTree 64 3 base64_3 = true := by
  have h : (initialOK (boxAt 64 3) (cachedGrid 64 3) base64_3 &&
      basicTree 64 3 base64_3) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_3 : Prepared 64 3 := Or.inr ⟨base64_3,init64_3⟩
def base64_4 : Nat := baseWord 64 4
theorem init64_4 : initialOK (boxAt 64 4) (cachedGrid 64 4) base64_4 = true ∧
    basicTree 64 4 base64_4 = true := by
  have h : (initialOK (boxAt 64 4) (cachedGrid 64 4) base64_4 &&
      basicTree 64 4 base64_4) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_4 : Prepared 64 4 := Or.inr ⟨base64_4,init64_4⟩
def base64_5 : Nat := baseWord 64 5
theorem init64_5 : initialOK (boxAt 64 5) (cachedGrid 64 5) base64_5 = true ∧
    basicTree 64 5 base64_5 = true := by
  have h : (initialOK (boxAt 64 5) (cachedGrid 64 5) base64_5 &&
      basicTree 64 5 base64_5) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_5 : Prepared 64 5 := Or.inr ⟨base64_5,init64_5⟩
def base64_6 : Nat := baseWord 64 6
theorem init64_6 : initialOK (boxAt 64 6) (cachedGrid 64 6) base64_6 = true ∧
    basicTree 64 6 base64_6 = true := by
  have h : (initialOK (boxAt 64 6) (cachedGrid 64 6) base64_6 &&
      basicTree 64 6 base64_6) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_6 : Prepared 64 6 := Or.inr ⟨base64_6,init64_6⟩
def base64_7 : Nat := baseWord 64 7
theorem init64_7 : initialOK (boxAt 64 7) (cachedGrid 64 7) base64_7 = true ∧
    basicTree 64 7 base64_7 = true := by
  have h : (initialOK (boxAt 64 7) (cachedGrid 64 7) base64_7 &&
      basicTree 64 7 base64_7) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_7 : Prepared 64 7 := Or.inr ⟨base64_7,init64_7⟩
def base64_8 : Nat := baseWord 64 8
theorem init64_8 : initialOK (boxAt 64 8) (cachedGrid 64 8) base64_8 = true ∧
    basicTree 64 8 base64_8 = true := by
  have h : (initialOK (boxAt 64 8) (cachedGrid 64 8) base64_8 &&
      basicTree 64 8 base64_8) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_8 : Prepared 64 8 := Or.inr ⟨base64_8,init64_8⟩
def base64_9 : Nat := baseWord 64 9
theorem init64_9 : initialOK (boxAt 64 9) (cachedGrid 64 9) base64_9 = true ∧
    basicTree 64 9 base64_9 = true := by
  have h : (initialOK (boxAt 64 9) (cachedGrid 64 9) base64_9 &&
      basicTree 64 9 base64_9) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_9 : Prepared 64 9 := Or.inr ⟨base64_9,init64_9⟩
def base64_10 : Nat := baseWord 64 10
theorem init64_10 : initialOK (boxAt 64 10) (cachedGrid 64 10) base64_10 = true ∧
    basicTree 64 10 base64_10 = true := by
  have h : (initialOK (boxAt 64 10) (cachedGrid 64 10) base64_10 &&
      basicTree 64 10 base64_10) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_10 : Prepared 64 10 := Or.inr ⟨base64_10,init64_10⟩
def base64_11 : Nat := baseWord 64 11
theorem init64_11 : initialOK (boxAt 64 11) (cachedGrid 64 11) base64_11 = true ∧
    basicTree 64 11 base64_11 = true := by
  have h : (initialOK (boxAt 64 11) (cachedGrid 64 11) base64_11 &&
      basicTree 64 11 base64_11) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_11 : Prepared 64 11 := Or.inr ⟨base64_11,init64_11⟩
def base64_12 : Nat := baseWord 64 12
theorem init64_12 : initialOK (boxAt 64 12) (cachedGrid 64 12) base64_12 = true ∧
    basicTree 64 12 base64_12 = true := by
  have h : (initialOK (boxAt 64 12) (cachedGrid 64 12) base64_12 &&
      basicTree 64 12 base64_12) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_12 : Prepared 64 12 := Or.inr ⟨base64_12,init64_12⟩
def base64_13 : Nat := baseWord 64 13
theorem init64_13 : initialOK (boxAt 64 13) (cachedGrid 64 13) base64_13 = true ∧
    basicTree 64 13 base64_13 = true := by
  have h : (initialOK (boxAt 64 13) (cachedGrid 64 13) base64_13 &&
      basicTree 64 13 base64_13) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_13 : Prepared 64 13 := Or.inr ⟨base64_13,init64_13⟩
def base64_14 : Nat := baseWord 64 14
theorem init64_14 : initialOK (boxAt 64 14) (cachedGrid 64 14) base64_14 = true ∧
    basicTree 64 14 base64_14 = true := by
  have h : (initialOK (boxAt 64 14) (cachedGrid 64 14) base64_14 &&
      basicTree 64 14 base64_14) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_14 : Prepared 64 14 := Or.inr ⟨base64_14,init64_14⟩
def base64_15 : Nat := baseWord 64 15
theorem init64_15 : initialOK (boxAt 64 15) (cachedGrid 64 15) base64_15 = true ∧
    basicTree 64 15 base64_15 = true := by
  have h : (initialOK (boxAt 64 15) (cachedGrid 64 15) base64_15 &&
      basicTree 64 15 base64_15) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_15 : Prepared 64 15 := Or.inr ⟨base64_15,init64_15⟩

end Stage8Universal.D512
