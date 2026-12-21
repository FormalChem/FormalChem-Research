import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_32 : Nat := baseWord 24 32
theorem init24_32 : initialOK (boxAt 24 32) (cachedGrid 24 32) base24_32 = true ∧
    basicTree 24 32 base24_32 = true := by
  have h : (initialOK (boxAt 24 32) (cachedGrid 24 32) base24_32 &&
      basicTree 24 32 base24_32) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_32 : Prepared 24 32 := Or.inr ⟨base24_32,init24_32⟩
def base24_33 : Nat := baseWord 24 33
theorem init24_33 : initialOK (boxAt 24 33) (cachedGrid 24 33) base24_33 = true ∧
    basicTree 24 33 base24_33 = true := by
  have h : (initialOK (boxAt 24 33) (cachedGrid 24 33) base24_33 &&
      basicTree 24 33 base24_33) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_33 : Prepared 24 33 := Or.inr ⟨base24_33,init24_33⟩
def base24_34 : Nat := baseWord 24 34
theorem init24_34 : initialOK (boxAt 24 34) (cachedGrid 24 34) base24_34 = true ∧
    basicTree 24 34 base24_34 = true := by
  have h : (initialOK (boxAt 24 34) (cachedGrid 24 34) base24_34 &&
      basicTree 24 34 base24_34) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_34 : Prepared 24 34 := Or.inr ⟨base24_34,init24_34⟩
def base24_35 : Nat := baseWord 24 35
theorem init24_35 : initialOK (boxAt 24 35) (cachedGrid 24 35) base24_35 = true ∧
    basicTree 24 35 base24_35 = true := by
  have h : (initialOK (boxAt 24 35) (cachedGrid 24 35) base24_35 &&
      basicTree 24 35 base24_35) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_35 : Prepared 24 35 := Or.inr ⟨base24_35,init24_35⟩
def base24_36 : Nat := baseWord 24 36
theorem init24_36 : initialOK (boxAt 24 36) (cachedGrid 24 36) base24_36 = true ∧
    basicTree 24 36 base24_36 = true := by
  have h : (initialOK (boxAt 24 36) (cachedGrid 24 36) base24_36 &&
      basicTree 24 36 base24_36) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_36 : Prepared 24 36 := Or.inr ⟨base24_36,init24_36⟩
def base24_37 : Nat := baseWord 24 37
theorem init24_37 : initialOK (boxAt 24 37) (cachedGrid 24 37) base24_37 = true ∧
    basicTree 24 37 base24_37 = true := by
  have h : (initialOK (boxAt 24 37) (cachedGrid 24 37) base24_37 &&
      basicTree 24 37 base24_37) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_37 : Prepared 24 37 := Or.inr ⟨base24_37,init24_37⟩
def base24_38 : Nat := baseWord 24 38
theorem init24_38 : initialOK (boxAt 24 38) (cachedGrid 24 38) base24_38 = true ∧
    basicTree 24 38 base24_38 = true := by
  have h : (initialOK (boxAt 24 38) (cachedGrid 24 38) base24_38 &&
      basicTree 24 38 base24_38) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_38 : Prepared 24 38 := Or.inr ⟨base24_38,init24_38⟩
def base24_39 : Nat := baseWord 24 39
theorem init24_39 : initialOK (boxAt 24 39) (cachedGrid 24 39) base24_39 = true ∧
    basicTree 24 39 base24_39 = true := by
  have h : (initialOK (boxAt 24 39) (cachedGrid 24 39) base24_39 &&
      basicTree 24 39 base24_39) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_39 : Prepared 24 39 := Or.inr ⟨base24_39,init24_39⟩
def base24_40 : Nat := baseWord 24 40
theorem init24_40 : initialOK (boxAt 24 40) (cachedGrid 24 40) base24_40 = true ∧
    basicTree 24 40 base24_40 = true := by
  have h : (initialOK (boxAt 24 40) (cachedGrid 24 40) base24_40 &&
      basicTree 24 40 base24_40) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_40 : Prepared 24 40 := Or.inr ⟨base24_40,init24_40⟩
def base24_41 : Nat := baseWord 24 41
theorem init24_41 : initialOK (boxAt 24 41) (cachedGrid 24 41) base24_41 = true ∧
    basicTree 24 41 base24_41 = true := by
  have h : (initialOK (boxAt 24 41) (cachedGrid 24 41) base24_41 &&
      basicTree 24 41 base24_41) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_41 : Prepared 24 41 := Or.inr ⟨base24_41,init24_41⟩
def base24_42 : Nat := baseWord 24 42
theorem init24_42 : initialOK (boxAt 24 42) (cachedGrid 24 42) base24_42 = true ∧
    basicTree 24 42 base24_42 = true := by
  have h : (initialOK (boxAt 24 42) (cachedGrid 24 42) base24_42 &&
      basicTree 24 42 base24_42) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_42 : Prepared 24 42 := Or.inr ⟨base24_42,init24_42⟩
def base24_43 : Nat := baseWord 24 43
theorem init24_43 : initialOK (boxAt 24 43) (cachedGrid 24 43) base24_43 = true ∧
    basicTree 24 43 base24_43 = true := by
  have h : (initialOK (boxAt 24 43) (cachedGrid 24 43) base24_43 &&
      basicTree 24 43 base24_43) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_43 : Prepared 24 43 := Or.inr ⟨base24_43,init24_43⟩
def base24_44 : Nat := baseWord 24 44
theorem init24_44 : initialOK (boxAt 24 44) (cachedGrid 24 44) base24_44 = true ∧
    basicTree 24 44 base24_44 = true := by
  have h : (initialOK (boxAt 24 44) (cachedGrid 24 44) base24_44 &&
      basicTree 24 44 base24_44) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_44 : Prepared 24 44 := Or.inr ⟨base24_44,init24_44⟩
def base24_45 : Nat := baseWord 24 45
theorem init24_45 : initialOK (boxAt 24 45) (cachedGrid 24 45) base24_45 = true ∧
    basicTree 24 45 base24_45 = true := by
  have h : (initialOK (boxAt 24 45) (cachedGrid 24 45) base24_45 &&
      basicTree 24 45 base24_45) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_45 : Prepared 24 45 := Or.inr ⟨base24_45,init24_45⟩
def base24_46 : Nat := baseWord 24 46
theorem init24_46 : initialOK (boxAt 24 46) (cachedGrid 24 46) base24_46 = true ∧
    basicTree 24 46 base24_46 = true := by
  have h : (initialOK (boxAt 24 46) (cachedGrid 24 46) base24_46 &&
      basicTree 24 46 base24_46) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_46 : Prepared 24 46 := Or.inr ⟨base24_46,init24_46⟩
def base24_47 : Nat := baseWord 24 47
theorem init24_47 : initialOK (boxAt 24 47) (cachedGrid 24 47) base24_47 = true ∧
    basicTree 24 47 base24_47 = true := by
  have h : (initialOK (boxAt 24 47) (cachedGrid 24 47) base24_47 &&
      basicTree 24 47 base24_47) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_47 : Prepared 24 47 := Or.inr ⟨base24_47,init24_47⟩

end Stage8Universal.D512
