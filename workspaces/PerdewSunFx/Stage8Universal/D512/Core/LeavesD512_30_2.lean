import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_32 : Nat := baseWord 30 32
theorem init30_32 : initialOK (boxAt 30 32) (cachedGrid 30 32) base30_32 = true ∧
    basicTree 30 32 base30_32 = true := by
  have h : (initialOK (boxAt 30 32) (cachedGrid 30 32) base30_32 &&
      basicTree 30 32 base30_32) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_32 : Prepared 30 32 := Or.inr ⟨base30_32,init30_32⟩
def base30_33 : Nat := baseWord 30 33
theorem init30_33 : initialOK (boxAt 30 33) (cachedGrid 30 33) base30_33 = true ∧
    basicTree 30 33 base30_33 = true := by
  have h : (initialOK (boxAt 30 33) (cachedGrid 30 33) base30_33 &&
      basicTree 30 33 base30_33) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_33 : Prepared 30 33 := Or.inr ⟨base30_33,init30_33⟩
def base30_34 : Nat := baseWord 30 34
theorem init30_34 : initialOK (boxAt 30 34) (cachedGrid 30 34) base30_34 = true ∧
    basicTree 30 34 base30_34 = true := by
  have h : (initialOK (boxAt 30 34) (cachedGrid 30 34) base30_34 &&
      basicTree 30 34 base30_34) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_34 : Prepared 30 34 := Or.inr ⟨base30_34,init30_34⟩
def base30_35 : Nat := baseWord 30 35
theorem init30_35 : initialOK (boxAt 30 35) (cachedGrid 30 35) base30_35 = true ∧
    basicTree 30 35 base30_35 = true := by
  have h : (initialOK (boxAt 30 35) (cachedGrid 30 35) base30_35 &&
      basicTree 30 35 base30_35) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_35 : Prepared 30 35 := Or.inr ⟨base30_35,init30_35⟩
def base30_36 : Nat := baseWord 30 36
theorem init30_36 : initialOK (boxAt 30 36) (cachedGrid 30 36) base30_36 = true ∧
    basicTree 30 36 base30_36 = true := by
  have h : (initialOK (boxAt 30 36) (cachedGrid 30 36) base30_36 &&
      basicTree 30 36 base30_36) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_36 : Prepared 30 36 := Or.inr ⟨base30_36,init30_36⟩
def base30_37 : Nat := baseWord 30 37
theorem init30_37 : initialOK (boxAt 30 37) (cachedGrid 30 37) base30_37 = true ∧
    basicTree 30 37 base30_37 = true := by
  have h : (initialOK (boxAt 30 37) (cachedGrid 30 37) base30_37 &&
      basicTree 30 37 base30_37) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_37 : Prepared 30 37 := Or.inr ⟨base30_37,init30_37⟩
def base30_38 : Nat := baseWord 30 38
theorem init30_38 : initialOK (boxAt 30 38) (cachedGrid 30 38) base30_38 = true ∧
    basicTree 30 38 base30_38 = true := by
  have h : (initialOK (boxAt 30 38) (cachedGrid 30 38) base30_38 &&
      basicTree 30 38 base30_38) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_38 : Prepared 30 38 := Or.inr ⟨base30_38,init30_38⟩
def base30_39 : Nat := baseWord 30 39
theorem init30_39 : initialOK (boxAt 30 39) (cachedGrid 30 39) base30_39 = true ∧
    basicTree 30 39 base30_39 = true := by
  have h : (initialOK (boxAt 30 39) (cachedGrid 30 39) base30_39 &&
      basicTree 30 39 base30_39) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_39 : Prepared 30 39 := Or.inr ⟨base30_39,init30_39⟩
def base30_40 : Nat := baseWord 30 40
theorem init30_40 : initialOK (boxAt 30 40) (cachedGrid 30 40) base30_40 = true ∧
    basicTree 30 40 base30_40 = true := by
  have h : (initialOK (boxAt 30 40) (cachedGrid 30 40) base30_40 &&
      basicTree 30 40 base30_40) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_40 : Prepared 30 40 := Or.inr ⟨base30_40,init30_40⟩
def base30_41 : Nat := baseWord 30 41
theorem init30_41 : initialOK (boxAt 30 41) (cachedGrid 30 41) base30_41 = true ∧
    basicTree 30 41 base30_41 = true := by
  have h : (initialOK (boxAt 30 41) (cachedGrid 30 41) base30_41 &&
      basicTree 30 41 base30_41) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_41 : Prepared 30 41 := Or.inr ⟨base30_41,init30_41⟩
def base30_42 : Nat := baseWord 30 42
theorem init30_42 : initialOK (boxAt 30 42) (cachedGrid 30 42) base30_42 = true ∧
    basicTree 30 42 base30_42 = true := by
  have h : (initialOK (boxAt 30 42) (cachedGrid 30 42) base30_42 &&
      basicTree 30 42 base30_42) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_42 : Prepared 30 42 := Or.inr ⟨base30_42,init30_42⟩
def base30_43 : Nat := baseWord 30 43
theorem init30_43 : initialOK (boxAt 30 43) (cachedGrid 30 43) base30_43 = true ∧
    basicTree 30 43 base30_43 = true := by
  have h : (initialOK (boxAt 30 43) (cachedGrid 30 43) base30_43 &&
      basicTree 30 43 base30_43) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_43 : Prepared 30 43 := Or.inr ⟨base30_43,init30_43⟩
def base30_44 : Nat := baseWord 30 44
theorem init30_44 : initialOK (boxAt 30 44) (cachedGrid 30 44) base30_44 = true ∧
    basicTree 30 44 base30_44 = true := by
  have h : (initialOK (boxAt 30 44) (cachedGrid 30 44) base30_44 &&
      basicTree 30 44 base30_44) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_44 : Prepared 30 44 := Or.inr ⟨base30_44,init30_44⟩
def base30_45 : Nat := baseWord 30 45
theorem init30_45 : initialOK (boxAt 30 45) (cachedGrid 30 45) base30_45 = true ∧
    basicTree 30 45 base30_45 = true := by
  have h : (initialOK (boxAt 30 45) (cachedGrid 30 45) base30_45 &&
      basicTree 30 45 base30_45) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_45 : Prepared 30 45 := Or.inr ⟨base30_45,init30_45⟩
def base30_46 : Nat := baseWord 30 46
theorem init30_46 : initialOK (boxAt 30 46) (cachedGrid 30 46) base30_46 = true ∧
    basicTree 30 46 base30_46 = true := by
  have h : (initialOK (boxAt 30 46) (cachedGrid 30 46) base30_46 &&
      basicTree 30 46 base30_46) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_46 : Prepared 30 46 := Or.inr ⟨base30_46,init30_46⟩
def base30_47 : Nat := baseWord 30 47
theorem init30_47 : initialOK (boxAt 30 47) (cachedGrid 30 47) base30_47 = true ∧
    basicTree 30 47 base30_47 = true := by
  have h : (initialOK (boxAt 30 47) (cachedGrid 30 47) base30_47 &&
      basicTree 30 47 base30_47) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_47 : Prepared 30 47 := Or.inr ⟨base30_47,init30_47⟩

end Stage8Universal.D512
