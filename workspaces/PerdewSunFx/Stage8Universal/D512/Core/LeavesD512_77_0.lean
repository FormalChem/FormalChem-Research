import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base77_0 : Nat := baseWord 77 0
theorem init77_0 : initialOK (boxAt 77 0) (cachedGrid 77 0) base77_0 = true ∧
    basicTree 77 0 base77_0 = true := by
  have h : (initialOK (boxAt 77 0) (cachedGrid 77 0) base77_0 &&
      basicTree 77 0 base77_0) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 0 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_0 : Prepared 77 0 := Or.inr ⟨base77_0,init77_0⟩
def base77_1 : Nat := baseWord 77 1
theorem init77_1 : initialOK (boxAt 77 1) (cachedGrid 77 1) base77_1 = true ∧
    basicTree 77 1 base77_1 = true := by
  have h : (initialOK (boxAt 77 1) (cachedGrid 77 1) base77_1 &&
      basicTree 77 1 base77_1) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 1 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_1 : Prepared 77 1 := Or.inr ⟨base77_1,init77_1⟩
def base77_2 : Nat := baseWord 77 2
theorem init77_2 : initialOK (boxAt 77 2) (cachedGrid 77 2) base77_2 = true ∧
    basicTree 77 2 base77_2 = true := by
  have h : (initialOK (boxAt 77 2) (cachedGrid 77 2) base77_2 &&
      basicTree 77 2 base77_2) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 2 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_2 : Prepared 77 2 := Or.inr ⟨base77_2,init77_2⟩
def base77_3 : Nat := baseWord 77 3
theorem init77_3 : initialOK (boxAt 77 3) (cachedGrid 77 3) base77_3 = true ∧
    basicTree 77 3 base77_3 = true := by
  have h : (initialOK (boxAt 77 3) (cachedGrid 77 3) base77_3 &&
      basicTree 77 3 base77_3) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 3 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_3 : Prepared 77 3 := Or.inr ⟨base77_3,init77_3⟩
def base77_4 : Nat := baseWord 77 4
theorem init77_4 : initialOK (boxAt 77 4) (cachedGrid 77 4) base77_4 = true ∧
    basicTree 77 4 base77_4 = true := by
  have h : (initialOK (boxAt 77 4) (cachedGrid 77 4) base77_4 &&
      basicTree 77 4 base77_4) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 4 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_4 : Prepared 77 4 := Or.inr ⟨base77_4,init77_4⟩
def base77_5 : Nat := baseWord 77 5
theorem init77_5 : initialOK (boxAt 77 5) (cachedGrid 77 5) base77_5 = true ∧
    basicTree 77 5 base77_5 = true := by
  have h : (initialOK (boxAt 77 5) (cachedGrid 77 5) base77_5 &&
      basicTree 77 5 base77_5) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 5 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_5 : Prepared 77 5 := Or.inr ⟨base77_5,init77_5⟩
def base77_6 : Nat := baseWord 77 6
theorem init77_6 : initialOK (boxAt 77 6) (cachedGrid 77 6) base77_6 = true ∧
    basicTree 77 6 base77_6 = true := by
  have h : (initialOK (boxAt 77 6) (cachedGrid 77 6) base77_6 &&
      basicTree 77 6 base77_6) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 6 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_6 : Prepared 77 6 := Or.inr ⟨base77_6,init77_6⟩
def base77_7 : Nat := baseWord 77 7
theorem init77_7 : initialOK (boxAt 77 7) (cachedGrid 77 7) base77_7 = true ∧
    basicTree 77 7 base77_7 = true := by
  have h : (initialOK (boxAt 77 7) (cachedGrid 77 7) base77_7 &&
      basicTree 77 7 base77_7) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 7 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_7 : Prepared 77 7 := Or.inr ⟨base77_7,init77_7⟩
def base77_8 : Nat := baseWord 77 8
theorem init77_8 : initialOK (boxAt 77 8) (cachedGrid 77 8) base77_8 = true ∧
    basicTree 77 8 base77_8 = true := by
  have h : (initialOK (boxAt 77 8) (cachedGrid 77 8) base77_8 &&
      basicTree 77 8 base77_8) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 8 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_8 : Prepared 77 8 := Or.inr ⟨base77_8,init77_8⟩
def base77_9 : Nat := baseWord 77 9
theorem init77_9 : initialOK (boxAt 77 9) (cachedGrid 77 9) base77_9 = true ∧
    basicTree 77 9 base77_9 = true := by
  have h : (initialOK (boxAt 77 9) (cachedGrid 77 9) base77_9 &&
      basicTree 77 9 base77_9) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 9 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_9 : Prepared 77 9 := Or.inr ⟨base77_9,init77_9⟩
def base77_10 : Nat := baseWord 77 10
theorem init77_10 : initialOK (boxAt 77 10) (cachedGrid 77 10) base77_10 = true ∧
    basicTree 77 10 base77_10 = true := by
  have h : (initialOK (boxAt 77 10) (cachedGrid 77 10) base77_10 &&
      basicTree 77 10 base77_10) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 10 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_10 : Prepared 77 10 := Or.inr ⟨base77_10,init77_10⟩
def base77_11 : Nat := baseWord 77 11
theorem init77_11 : initialOK (boxAt 77 11) (cachedGrid 77 11) base77_11 = true ∧
    basicTree 77 11 base77_11 = true := by
  have h : (initialOK (boxAt 77 11) (cachedGrid 77 11) base77_11 &&
      basicTree 77 11 base77_11) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 11 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_11 : Prepared 77 11 := Or.inr ⟨base77_11,init77_11⟩
def base77_12 : Nat := baseWord 77 12
theorem init77_12 : initialOK (boxAt 77 12) (cachedGrid 77 12) base77_12 = true ∧
    basicTree 77 12 base77_12 = true := by
  have h : (initialOK (boxAt 77 12) (cachedGrid 77 12) base77_12 &&
      basicTree 77 12 base77_12) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 12 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_12 : Prepared 77 12 := Or.inr ⟨base77_12,init77_12⟩
def base77_13 : Nat := baseWord 77 13
theorem init77_13 : initialOK (boxAt 77 13) (cachedGrid 77 13) base77_13 = true ∧
    basicTree 77 13 base77_13 = true := by
  have h : (initialOK (boxAt 77 13) (cachedGrid 77 13) base77_13 &&
      basicTree 77 13 base77_13) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 13 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_13 : Prepared 77 13 := Or.inr ⟨base77_13,init77_13⟩
def base77_14 : Nat := baseWord 77 14
theorem init77_14 : initialOK (boxAt 77 14) (cachedGrid 77 14) base77_14 = true ∧
    basicTree 77 14 base77_14 = true := by
  have h : (initialOK (boxAt 77 14) (cachedGrid 77 14) base77_14 &&
      basicTree 77 14 base77_14) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 14 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_14 : Prepared 77 14 := Or.inr ⟨base77_14,init77_14⟩
def base77_15 : Nat := baseWord 77 15
theorem init77_15 : initialOK (boxAt 77 15) (cachedGrid 77 15) base77_15 = true ∧
    basicTree 77 15 base77_15 = true := by
  have h : (initialOK (boxAt 77 15) (cachedGrid 77 15) base77_15 &&
      basicTree 77 15 base77_15) = true := by
    rw [basicTree, treeAt_row 77 (by decide) 15 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep77_15 : Prepared 77 15 := Or.inr ⟨base77_15,init77_15⟩

end Stage8Universal.D512
