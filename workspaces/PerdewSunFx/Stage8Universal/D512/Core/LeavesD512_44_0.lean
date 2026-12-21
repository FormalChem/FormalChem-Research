import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_0 : Nat := baseWord 44 0
theorem init44_0 : initialOK (boxAt 44 0) (cachedGrid 44 0) base44_0 = true ∧
    basicTree 44 0 base44_0 = true := by
  have h : (initialOK (boxAt 44 0) (cachedGrid 44 0) base44_0 &&
      basicTree 44 0 base44_0) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_0 : Prepared 44 0 := Or.inr ⟨base44_0,init44_0⟩
def base44_1 : Nat := baseWord 44 1
theorem init44_1 : initialOK (boxAt 44 1) (cachedGrid 44 1) base44_1 = true ∧
    basicTree 44 1 base44_1 = true := by
  have h : (initialOK (boxAt 44 1) (cachedGrid 44 1) base44_1 &&
      basicTree 44 1 base44_1) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_1 : Prepared 44 1 := Or.inr ⟨base44_1,init44_1⟩
def base44_2 : Nat := baseWord 44 2
theorem init44_2 : initialOK (boxAt 44 2) (cachedGrid 44 2) base44_2 = true ∧
    basicTree 44 2 base44_2 = true := by
  have h : (initialOK (boxAt 44 2) (cachedGrid 44 2) base44_2 &&
      basicTree 44 2 base44_2) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_2 : Prepared 44 2 := Or.inr ⟨base44_2,init44_2⟩
def base44_3 : Nat := baseWord 44 3
theorem init44_3 : initialOK (boxAt 44 3) (cachedGrid 44 3) base44_3 = true ∧
    basicTree 44 3 base44_3 = true := by
  have h : (initialOK (boxAt 44 3) (cachedGrid 44 3) base44_3 &&
      basicTree 44 3 base44_3) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_3 : Prepared 44 3 := Or.inr ⟨base44_3,init44_3⟩
def base44_4 : Nat := baseWord 44 4
theorem init44_4 : initialOK (boxAt 44 4) (cachedGrid 44 4) base44_4 = true ∧
    basicTree 44 4 base44_4 = true := by
  have h : (initialOK (boxAt 44 4) (cachedGrid 44 4) base44_4 &&
      basicTree 44 4 base44_4) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_4 : Prepared 44 4 := Or.inr ⟨base44_4,init44_4⟩
def base44_5 : Nat := baseWord 44 5
theorem init44_5 : initialOK (boxAt 44 5) (cachedGrid 44 5) base44_5 = true ∧
    basicTree 44 5 base44_5 = true := by
  have h : (initialOK (boxAt 44 5) (cachedGrid 44 5) base44_5 &&
      basicTree 44 5 base44_5) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_5 : Prepared 44 5 := Or.inr ⟨base44_5,init44_5⟩
def base44_6 : Nat := baseWord 44 6
theorem init44_6 : initialOK (boxAt 44 6) (cachedGrid 44 6) base44_6 = true ∧
    basicTree 44 6 base44_6 = true := by
  have h : (initialOK (boxAt 44 6) (cachedGrid 44 6) base44_6 &&
      basicTree 44 6 base44_6) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_6 : Prepared 44 6 := Or.inr ⟨base44_6,init44_6⟩
def base44_7 : Nat := baseWord 44 7
theorem init44_7 : initialOK (boxAt 44 7) (cachedGrid 44 7) base44_7 = true ∧
    basicTree 44 7 base44_7 = true := by
  have h : (initialOK (boxAt 44 7) (cachedGrid 44 7) base44_7 &&
      basicTree 44 7 base44_7) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_7 : Prepared 44 7 := Or.inr ⟨base44_7,init44_7⟩
def base44_8 : Nat := baseWord 44 8
theorem init44_8 : initialOK (boxAt 44 8) (cachedGrid 44 8) base44_8 = true ∧
    basicTree 44 8 base44_8 = true := by
  have h : (initialOK (boxAt 44 8) (cachedGrid 44 8) base44_8 &&
      basicTree 44 8 base44_8) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_8 : Prepared 44 8 := Or.inr ⟨base44_8,init44_8⟩
def base44_9 : Nat := baseWord 44 9
theorem init44_9 : initialOK (boxAt 44 9) (cachedGrid 44 9) base44_9 = true ∧
    basicTree 44 9 base44_9 = true := by
  have h : (initialOK (boxAt 44 9) (cachedGrid 44 9) base44_9 &&
      basicTree 44 9 base44_9) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_9 : Prepared 44 9 := Or.inr ⟨base44_9,init44_9⟩
def base44_10 : Nat := baseWord 44 10
theorem init44_10 : initialOK (boxAt 44 10) (cachedGrid 44 10) base44_10 = true ∧
    basicTree 44 10 base44_10 = true := by
  have h : (initialOK (boxAt 44 10) (cachedGrid 44 10) base44_10 &&
      basicTree 44 10 base44_10) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_10 : Prepared 44 10 := Or.inr ⟨base44_10,init44_10⟩
def base44_11 : Nat := baseWord 44 11
theorem init44_11 : initialOK (boxAt 44 11) (cachedGrid 44 11) base44_11 = true ∧
    basicTree 44 11 base44_11 = true := by
  have h : (initialOK (boxAt 44 11) (cachedGrid 44 11) base44_11 &&
      basicTree 44 11 base44_11) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_11 : Prepared 44 11 := Or.inr ⟨base44_11,init44_11⟩
def base44_12 : Nat := baseWord 44 12
theorem init44_12 : initialOK (boxAt 44 12) (cachedGrid 44 12) base44_12 = true ∧
    basicTree 44 12 base44_12 = true := by
  have h : (initialOK (boxAt 44 12) (cachedGrid 44 12) base44_12 &&
      basicTree 44 12 base44_12) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_12 : Prepared 44 12 := Or.inr ⟨base44_12,init44_12⟩
def base44_13 : Nat := baseWord 44 13
theorem init44_13 : initialOK (boxAt 44 13) (cachedGrid 44 13) base44_13 = true ∧
    basicTree 44 13 base44_13 = true := by
  have h : (initialOK (boxAt 44 13) (cachedGrid 44 13) base44_13 &&
      basicTree 44 13 base44_13) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_13 : Prepared 44 13 := Or.inr ⟨base44_13,init44_13⟩
def base44_14 : Nat := baseWord 44 14
theorem init44_14 : initialOK (boxAt 44 14) (cachedGrid 44 14) base44_14 = true ∧
    basicTree 44 14 base44_14 = true := by
  have h : (initialOK (boxAt 44 14) (cachedGrid 44 14) base44_14 &&
      basicTree 44 14 base44_14) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_14 : Prepared 44 14 := Or.inr ⟨base44_14,init44_14⟩
def base44_15 : Nat := baseWord 44 15
theorem init44_15 : initialOK (boxAt 44 15) (cachedGrid 44 15) base44_15 = true ∧
    basicTree 44 15 base44_15 = true := by
  have h : (initialOK (boxAt 44 15) (cachedGrid 44 15) base44_15 &&
      basicTree 44 15 base44_15) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_15 : Prepared 44 15 := Or.inr ⟨base44_15,init44_15⟩

end Stage8Universal.D512
