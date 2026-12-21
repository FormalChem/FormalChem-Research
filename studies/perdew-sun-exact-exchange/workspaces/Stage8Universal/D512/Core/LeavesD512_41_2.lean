import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_32 : Nat := baseWord 41 32
theorem init41_32 : initialOK (boxAt 41 32) (cachedGrid 41 32) base41_32 = true ∧
    basicTree 41 32 base41_32 = true := by
  have h : (initialOK (boxAt 41 32) (cachedGrid 41 32) base41_32 &&
      basicTree 41 32 base41_32) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_32 : Prepared 41 32 := Or.inr ⟨base41_32,init41_32⟩
def base41_33 : Nat := baseWord 41 33
theorem init41_33 : initialOK (boxAt 41 33) (cachedGrid 41 33) base41_33 = true ∧
    basicTree 41 33 base41_33 = true := by
  have h : (initialOK (boxAt 41 33) (cachedGrid 41 33) base41_33 &&
      basicTree 41 33 base41_33) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_33 : Prepared 41 33 := Or.inr ⟨base41_33,init41_33⟩
def base41_34 : Nat := baseWord 41 34
theorem init41_34 : initialOK (boxAt 41 34) (cachedGrid 41 34) base41_34 = true ∧
    basicTree 41 34 base41_34 = true := by
  have h : (initialOK (boxAt 41 34) (cachedGrid 41 34) base41_34 &&
      basicTree 41 34 base41_34) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_34 : Prepared 41 34 := Or.inr ⟨base41_34,init41_34⟩
def base41_35 : Nat := baseWord 41 35
theorem init41_35 : initialOK (boxAt 41 35) (cachedGrid 41 35) base41_35 = true ∧
    basicTree 41 35 base41_35 = true := by
  have h : (initialOK (boxAt 41 35) (cachedGrid 41 35) base41_35 &&
      basicTree 41 35 base41_35) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_35 : Prepared 41 35 := Or.inr ⟨base41_35,init41_35⟩
def base41_36 : Nat := baseWord 41 36
theorem init41_36 : initialOK (boxAt 41 36) (cachedGrid 41 36) base41_36 = true ∧
    basicTree 41 36 base41_36 = true := by
  have h : (initialOK (boxAt 41 36) (cachedGrid 41 36) base41_36 &&
      basicTree 41 36 base41_36) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_36 : Prepared 41 36 := Or.inr ⟨base41_36,init41_36⟩
def base41_37 : Nat := baseWord 41 37
theorem init41_37 : initialOK (boxAt 41 37) (cachedGrid 41 37) base41_37 = true ∧
    basicTree 41 37 base41_37 = true := by
  have h : (initialOK (boxAt 41 37) (cachedGrid 41 37) base41_37 &&
      basicTree 41 37 base41_37) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_37 : Prepared 41 37 := Or.inr ⟨base41_37,init41_37⟩
def base41_38 : Nat := baseWord 41 38
theorem init41_38 : initialOK (boxAt 41 38) (cachedGrid 41 38) base41_38 = true ∧
    basicTree 41 38 base41_38 = true := by
  have h : (initialOK (boxAt 41 38) (cachedGrid 41 38) base41_38 &&
      basicTree 41 38 base41_38) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_38 : Prepared 41 38 := Or.inr ⟨base41_38,init41_38⟩
def base41_39 : Nat := baseWord 41 39
theorem init41_39 : initialOK (boxAt 41 39) (cachedGrid 41 39) base41_39 = true ∧
    basicTree 41 39 base41_39 = true := by
  have h : (initialOK (boxAt 41 39) (cachedGrid 41 39) base41_39 &&
      basicTree 41 39 base41_39) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_39 : Prepared 41 39 := Or.inr ⟨base41_39,init41_39⟩
def base41_40 : Nat := baseWord 41 40
theorem init41_40 : initialOK (boxAt 41 40) (cachedGrid 41 40) base41_40 = true ∧
    basicTree 41 40 base41_40 = true := by
  have h : (initialOK (boxAt 41 40) (cachedGrid 41 40) base41_40 &&
      basicTree 41 40 base41_40) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_40 : Prepared 41 40 := Or.inr ⟨base41_40,init41_40⟩
def base41_41 : Nat := baseWord 41 41
theorem init41_41 : initialOK (boxAt 41 41) (cachedGrid 41 41) base41_41 = true ∧
    basicTree 41 41 base41_41 = true := by
  have h : (initialOK (boxAt 41 41) (cachedGrid 41 41) base41_41 &&
      basicTree 41 41 base41_41) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_41 : Prepared 41 41 := Or.inr ⟨base41_41,init41_41⟩
def base41_42 : Nat := baseWord 41 42
theorem init41_42 : initialOK (boxAt 41 42) (cachedGrid 41 42) base41_42 = true ∧
    basicTree 41 42 base41_42 = true := by
  have h : (initialOK (boxAt 41 42) (cachedGrid 41 42) base41_42 &&
      basicTree 41 42 base41_42) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_42 : Prepared 41 42 := Or.inr ⟨base41_42,init41_42⟩
def base41_43 : Nat := baseWord 41 43
theorem init41_43 : initialOK (boxAt 41 43) (cachedGrid 41 43) base41_43 = true ∧
    basicTree 41 43 base41_43 = true := by
  have h : (initialOK (boxAt 41 43) (cachedGrid 41 43) base41_43 &&
      basicTree 41 43 base41_43) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_43 : Prepared 41 43 := Or.inr ⟨base41_43,init41_43⟩
def base41_44 : Nat := baseWord 41 44
theorem init41_44 : initialOK (boxAt 41 44) (cachedGrid 41 44) base41_44 = true ∧
    basicTree 41 44 base41_44 = true := by
  have h : (initialOK (boxAt 41 44) (cachedGrid 41 44) base41_44 &&
      basicTree 41 44 base41_44) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_44 : Prepared 41 44 := Or.inr ⟨base41_44,init41_44⟩
def base41_45 : Nat := baseWord 41 45
theorem init41_45 : initialOK (boxAt 41 45) (cachedGrid 41 45) base41_45 = true ∧
    basicTree 41 45 base41_45 = true := by
  have h : (initialOK (boxAt 41 45) (cachedGrid 41 45) base41_45 &&
      basicTree 41 45 base41_45) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_45 : Prepared 41 45 := Or.inr ⟨base41_45,init41_45⟩
def base41_46 : Nat := baseWord 41 46
theorem init41_46 : initialOK (boxAt 41 46) (cachedGrid 41 46) base41_46 = true ∧
    basicTree 41 46 base41_46 = true := by
  have h : (initialOK (boxAt 41 46) (cachedGrid 41 46) base41_46 &&
      basicTree 41 46 base41_46) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_46 : Prepared 41 46 := Or.inr ⟨base41_46,init41_46⟩
def base41_47 : Nat := baseWord 41 47
theorem init41_47 : initialOK (boxAt 41 47) (cachedGrid 41 47) base41_47 = true ∧
    basicTree 41 47 base41_47 = true := by
  have h : (initialOK (boxAt 41 47) (cachedGrid 41 47) base41_47 &&
      basicTree 41 47 base41_47) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_47 : Prepared 41 47 := Or.inr ⟨base41_47,init41_47⟩

end Stage8Universal.D512
