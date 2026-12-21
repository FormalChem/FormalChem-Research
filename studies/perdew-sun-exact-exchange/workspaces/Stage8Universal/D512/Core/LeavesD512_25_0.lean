import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_0 : Nat := baseWord 25 0
theorem init25_0 : initialOK (boxAt 25 0) (cachedGrid 25 0) base25_0 = true ∧
    basicTree 25 0 base25_0 = true := by
  have h : (initialOK (boxAt 25 0) (cachedGrid 25 0) base25_0 &&
      basicTree 25 0 base25_0) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_0 : Prepared 25 0 := Or.inr ⟨base25_0,init25_0⟩
def base25_1 : Nat := baseWord 25 1
theorem init25_1 : initialOK (boxAt 25 1) (cachedGrid 25 1) base25_1 = true ∧
    basicTree 25 1 base25_1 = true := by
  have h : (initialOK (boxAt 25 1) (cachedGrid 25 1) base25_1 &&
      basicTree 25 1 base25_1) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_1 : Prepared 25 1 := Or.inr ⟨base25_1,init25_1⟩
def base25_2 : Nat := baseWord 25 2
theorem init25_2 : initialOK (boxAt 25 2) (cachedGrid 25 2) base25_2 = true ∧
    basicTree 25 2 base25_2 = true := by
  have h : (initialOK (boxAt 25 2) (cachedGrid 25 2) base25_2 &&
      basicTree 25 2 base25_2) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_2 : Prepared 25 2 := Or.inr ⟨base25_2,init25_2⟩
def base25_3 : Nat := baseWord 25 3
theorem init25_3 : initialOK (boxAt 25 3) (cachedGrid 25 3) base25_3 = true ∧
    basicTree 25 3 base25_3 = true := by
  have h : (initialOK (boxAt 25 3) (cachedGrid 25 3) base25_3 &&
      basicTree 25 3 base25_3) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_3 : Prepared 25 3 := Or.inr ⟨base25_3,init25_3⟩
def base25_4 : Nat := baseWord 25 4
theorem init25_4 : initialOK (boxAt 25 4) (cachedGrid 25 4) base25_4 = true ∧
    basicTree 25 4 base25_4 = true := by
  have h : (initialOK (boxAt 25 4) (cachedGrid 25 4) base25_4 &&
      basicTree 25 4 base25_4) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_4 : Prepared 25 4 := Or.inr ⟨base25_4,init25_4⟩
def base25_5 : Nat := baseWord 25 5
theorem init25_5 : initialOK (boxAt 25 5) (cachedGrid 25 5) base25_5 = true ∧
    basicTree 25 5 base25_5 = true := by
  have h : (initialOK (boxAt 25 5) (cachedGrid 25 5) base25_5 &&
      basicTree 25 5 base25_5) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_5 : Prepared 25 5 := Or.inr ⟨base25_5,init25_5⟩
def base25_6 : Nat := baseWord 25 6
theorem init25_6 : initialOK (boxAt 25 6) (cachedGrid 25 6) base25_6 = true ∧
    basicTree 25 6 base25_6 = true := by
  have h : (initialOK (boxAt 25 6) (cachedGrid 25 6) base25_6 &&
      basicTree 25 6 base25_6) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_6 : Prepared 25 6 := Or.inr ⟨base25_6,init25_6⟩
def base25_7 : Nat := baseWord 25 7
theorem init25_7 : initialOK (boxAt 25 7) (cachedGrid 25 7) base25_7 = true ∧
    basicTree 25 7 base25_7 = true := by
  have h : (initialOK (boxAt 25 7) (cachedGrid 25 7) base25_7 &&
      basicTree 25 7 base25_7) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_7 : Prepared 25 7 := Or.inr ⟨base25_7,init25_7⟩
def base25_8 : Nat := baseWord 25 8
theorem init25_8 : initialOK (boxAt 25 8) (cachedGrid 25 8) base25_8 = true ∧
    basicTree 25 8 base25_8 = true := by
  have h : (initialOK (boxAt 25 8) (cachedGrid 25 8) base25_8 &&
      basicTree 25 8 base25_8) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_8 : Prepared 25 8 := Or.inr ⟨base25_8,init25_8⟩
def base25_9 : Nat := baseWord 25 9
theorem init25_9 : initialOK (boxAt 25 9) (cachedGrid 25 9) base25_9 = true ∧
    basicTree 25 9 base25_9 = true := by
  have h : (initialOK (boxAt 25 9) (cachedGrid 25 9) base25_9 &&
      basicTree 25 9 base25_9) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_9 : Prepared 25 9 := Or.inr ⟨base25_9,init25_9⟩
def base25_10 : Nat := baseWord 25 10
theorem init25_10 : initialOK (boxAt 25 10) (cachedGrid 25 10) base25_10 = true ∧
    basicTree 25 10 base25_10 = true := by
  have h : (initialOK (boxAt 25 10) (cachedGrid 25 10) base25_10 &&
      basicTree 25 10 base25_10) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_10 : Prepared 25 10 := Or.inr ⟨base25_10,init25_10⟩
def base25_11 : Nat := baseWord 25 11
theorem init25_11 : initialOK (boxAt 25 11) (cachedGrid 25 11) base25_11 = true ∧
    basicTree 25 11 base25_11 = true := by
  have h : (initialOK (boxAt 25 11) (cachedGrid 25 11) base25_11 &&
      basicTree 25 11 base25_11) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_11 : Prepared 25 11 := Or.inr ⟨base25_11,init25_11⟩
def base25_12 : Nat := baseWord 25 12
theorem init25_12 : initialOK (boxAt 25 12) (cachedGrid 25 12) base25_12 = true ∧
    basicTree 25 12 base25_12 = true := by
  have h : (initialOK (boxAt 25 12) (cachedGrid 25 12) base25_12 &&
      basicTree 25 12 base25_12) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_12 : Prepared 25 12 := Or.inr ⟨base25_12,init25_12⟩
def base25_13 : Nat := baseWord 25 13
theorem init25_13 : initialOK (boxAt 25 13) (cachedGrid 25 13) base25_13 = true ∧
    basicTree 25 13 base25_13 = true := by
  have h : (initialOK (boxAt 25 13) (cachedGrid 25 13) base25_13 &&
      basicTree 25 13 base25_13) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_13 : Prepared 25 13 := Or.inr ⟨base25_13,init25_13⟩
def base25_14 : Nat := baseWord 25 14
theorem init25_14 : initialOK (boxAt 25 14) (cachedGrid 25 14) base25_14 = true ∧
    basicTree 25 14 base25_14 = true := by
  have h : (initialOK (boxAt 25 14) (cachedGrid 25 14) base25_14 &&
      basicTree 25 14 base25_14) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_14 : Prepared 25 14 := Or.inr ⟨base25_14,init25_14⟩
def base25_15 : Nat := baseWord 25 15
theorem init25_15 : initialOK (boxAt 25 15) (cachedGrid 25 15) base25_15 = true ∧
    basicTree 25 15 base25_15 = true := by
  have h : (initialOK (boxAt 25 15) (cachedGrid 25 15) base25_15 &&
      basicTree 25 15 base25_15) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_15 : Prepared 25 15 := Or.inr ⟨base25_15,init25_15⟩

end Stage8Universal.D512
