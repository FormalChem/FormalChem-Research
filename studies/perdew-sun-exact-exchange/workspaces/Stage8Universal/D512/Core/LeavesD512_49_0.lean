import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_0 : Nat := baseWord 49 0
theorem init49_0 : initialOK (boxAt 49 0) (cachedGrid 49 0) base49_0 = true ∧
    basicTree 49 0 base49_0 = true := by
  have h : (initialOK (boxAt 49 0) (cachedGrid 49 0) base49_0 &&
      basicTree 49 0 base49_0) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_0 : Prepared 49 0 := Or.inr ⟨base49_0,init49_0⟩
def base49_1 : Nat := baseWord 49 1
theorem init49_1 : initialOK (boxAt 49 1) (cachedGrid 49 1) base49_1 = true ∧
    basicTree 49 1 base49_1 = true := by
  have h : (initialOK (boxAt 49 1) (cachedGrid 49 1) base49_1 &&
      basicTree 49 1 base49_1) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_1 : Prepared 49 1 := Or.inr ⟨base49_1,init49_1⟩
def base49_2 : Nat := baseWord 49 2
theorem init49_2 : initialOK (boxAt 49 2) (cachedGrid 49 2) base49_2 = true ∧
    basicTree 49 2 base49_2 = true := by
  have h : (initialOK (boxAt 49 2) (cachedGrid 49 2) base49_2 &&
      basicTree 49 2 base49_2) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_2 : Prepared 49 2 := Or.inr ⟨base49_2,init49_2⟩
def base49_3 : Nat := baseWord 49 3
theorem init49_3 : initialOK (boxAt 49 3) (cachedGrid 49 3) base49_3 = true ∧
    basicTree 49 3 base49_3 = true := by
  have h : (initialOK (boxAt 49 3) (cachedGrid 49 3) base49_3 &&
      basicTree 49 3 base49_3) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_3 : Prepared 49 3 := Or.inr ⟨base49_3,init49_3⟩
def base49_4 : Nat := baseWord 49 4
theorem init49_4 : initialOK (boxAt 49 4) (cachedGrid 49 4) base49_4 = true ∧
    basicTree 49 4 base49_4 = true := by
  have h : (initialOK (boxAt 49 4) (cachedGrid 49 4) base49_4 &&
      basicTree 49 4 base49_4) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_4 : Prepared 49 4 := Or.inr ⟨base49_4,init49_4⟩
def base49_5 : Nat := baseWord 49 5
theorem init49_5 : initialOK (boxAt 49 5) (cachedGrid 49 5) base49_5 = true ∧
    basicTree 49 5 base49_5 = true := by
  have h : (initialOK (boxAt 49 5) (cachedGrid 49 5) base49_5 &&
      basicTree 49 5 base49_5) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_5 : Prepared 49 5 := Or.inr ⟨base49_5,init49_5⟩
def base49_6 : Nat := baseWord 49 6
theorem init49_6 : initialOK (boxAt 49 6) (cachedGrid 49 6) base49_6 = true ∧
    basicTree 49 6 base49_6 = true := by
  have h : (initialOK (boxAt 49 6) (cachedGrid 49 6) base49_6 &&
      basicTree 49 6 base49_6) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_6 : Prepared 49 6 := Or.inr ⟨base49_6,init49_6⟩
def base49_7 : Nat := baseWord 49 7
theorem init49_7 : initialOK (boxAt 49 7) (cachedGrid 49 7) base49_7 = true ∧
    basicTree 49 7 base49_7 = true := by
  have h : (initialOK (boxAt 49 7) (cachedGrid 49 7) base49_7 &&
      basicTree 49 7 base49_7) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_7 : Prepared 49 7 := Or.inr ⟨base49_7,init49_7⟩
def base49_8 : Nat := baseWord 49 8
theorem init49_8 : initialOK (boxAt 49 8) (cachedGrid 49 8) base49_8 = true ∧
    basicTree 49 8 base49_8 = true := by
  have h : (initialOK (boxAt 49 8) (cachedGrid 49 8) base49_8 &&
      basicTree 49 8 base49_8) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_8 : Prepared 49 8 := Or.inr ⟨base49_8,init49_8⟩
def base49_9 : Nat := baseWord 49 9
theorem init49_9 : initialOK (boxAt 49 9) (cachedGrid 49 9) base49_9 = true ∧
    basicTree 49 9 base49_9 = true := by
  have h : (initialOK (boxAt 49 9) (cachedGrid 49 9) base49_9 &&
      basicTree 49 9 base49_9) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_9 : Prepared 49 9 := Or.inr ⟨base49_9,init49_9⟩
def base49_10 : Nat := baseWord 49 10
theorem init49_10 : initialOK (boxAt 49 10) (cachedGrid 49 10) base49_10 = true ∧
    basicTree 49 10 base49_10 = true := by
  have h : (initialOK (boxAt 49 10) (cachedGrid 49 10) base49_10 &&
      basicTree 49 10 base49_10) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_10 : Prepared 49 10 := Or.inr ⟨base49_10,init49_10⟩
def base49_11 : Nat := baseWord 49 11
theorem init49_11 : initialOK (boxAt 49 11) (cachedGrid 49 11) base49_11 = true ∧
    basicTree 49 11 base49_11 = true := by
  have h : (initialOK (boxAt 49 11) (cachedGrid 49 11) base49_11 &&
      basicTree 49 11 base49_11) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_11 : Prepared 49 11 := Or.inr ⟨base49_11,init49_11⟩
def base49_12 : Nat := baseWord 49 12
theorem init49_12 : initialOK (boxAt 49 12) (cachedGrid 49 12) base49_12 = true ∧
    basicTree 49 12 base49_12 = true := by
  have h : (initialOK (boxAt 49 12) (cachedGrid 49 12) base49_12 &&
      basicTree 49 12 base49_12) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_12 : Prepared 49 12 := Or.inr ⟨base49_12,init49_12⟩
def base49_13 : Nat := baseWord 49 13
theorem init49_13 : initialOK (boxAt 49 13) (cachedGrid 49 13) base49_13 = true ∧
    basicTree 49 13 base49_13 = true := by
  have h : (initialOK (boxAt 49 13) (cachedGrid 49 13) base49_13 &&
      basicTree 49 13 base49_13) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_13 : Prepared 49 13 := Or.inr ⟨base49_13,init49_13⟩
def base49_14 : Nat := baseWord 49 14
theorem init49_14 : initialOK (boxAt 49 14) (cachedGrid 49 14) base49_14 = true ∧
    basicTree 49 14 base49_14 = true := by
  have h : (initialOK (boxAt 49 14) (cachedGrid 49 14) base49_14 &&
      basicTree 49 14 base49_14) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_14 : Prepared 49 14 := Or.inr ⟨base49_14,init49_14⟩
def base49_15 : Nat := baseWord 49 15
theorem init49_15 : initialOK (boxAt 49 15) (cachedGrid 49 15) base49_15 = true ∧
    basicTree 49 15 base49_15 = true := by
  have h : (initialOK (boxAt 49 15) (cachedGrid 49 15) base49_15 &&
      basicTree 49 15 base49_15) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_15 : Prepared 49 15 := Or.inr ⟨base49_15,init49_15⟩

end Stage8Universal.D512
