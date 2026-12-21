import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_32 : Nat := baseWord 10 32
theorem init10_32 : initialOK (boxAt 10 32) (cachedGrid 10 32) base10_32 = true ∧
    basicTree 10 32 base10_32 = true := by
  have h : (initialOK (boxAt 10 32) (cachedGrid 10 32) base10_32 &&
      basicTree 10 32 base10_32) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_32 : Prepared 10 32 := Or.inr ⟨base10_32,init10_32⟩
def base10_33 : Nat := baseWord 10 33
theorem init10_33 : initialOK (boxAt 10 33) (cachedGrid 10 33) base10_33 = true ∧
    basicTree 10 33 base10_33 = true := by
  have h : (initialOK (boxAt 10 33) (cachedGrid 10 33) base10_33 &&
      basicTree 10 33 base10_33) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_33 : Prepared 10 33 := Or.inr ⟨base10_33,init10_33⟩
def base10_34 : Nat := baseWord 10 34
theorem init10_34 : initialOK (boxAt 10 34) (cachedGrid 10 34) base10_34 = true ∧
    basicTree 10 34 base10_34 = true := by
  have h : (initialOK (boxAt 10 34) (cachedGrid 10 34) base10_34 &&
      basicTree 10 34 base10_34) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_34 : Prepared 10 34 := Or.inr ⟨base10_34,init10_34⟩
def base10_35 : Nat := baseWord 10 35
theorem init10_35 : initialOK (boxAt 10 35) (cachedGrid 10 35) base10_35 = true ∧
    basicTree 10 35 base10_35 = true := by
  have h : (initialOK (boxAt 10 35) (cachedGrid 10 35) base10_35 &&
      basicTree 10 35 base10_35) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_35 : Prepared 10 35 := Or.inr ⟨base10_35,init10_35⟩
def base10_36 : Nat := baseWord 10 36
theorem init10_36 : initialOK (boxAt 10 36) (cachedGrid 10 36) base10_36 = true ∧
    basicTree 10 36 base10_36 = true := by
  have h : (initialOK (boxAt 10 36) (cachedGrid 10 36) base10_36 &&
      basicTree 10 36 base10_36) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_36 : Prepared 10 36 := Or.inr ⟨base10_36,init10_36⟩
def base10_37 : Nat := baseWord 10 37
theorem init10_37 : initialOK (boxAt 10 37) (cachedGrid 10 37) base10_37 = true ∧
    basicTree 10 37 base10_37 = true := by
  have h : (initialOK (boxAt 10 37) (cachedGrid 10 37) base10_37 &&
      basicTree 10 37 base10_37) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_37 : Prepared 10 37 := Or.inr ⟨base10_37,init10_37⟩
def base10_38 : Nat := baseWord 10 38
theorem init10_38 : initialOK (boxAt 10 38) (cachedGrid 10 38) base10_38 = true ∧
    basicTree 10 38 base10_38 = true := by
  have h : (initialOK (boxAt 10 38) (cachedGrid 10 38) base10_38 &&
      basicTree 10 38 base10_38) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_38 : Prepared 10 38 := Or.inr ⟨base10_38,init10_38⟩
def base10_39 : Nat := baseWord 10 39
theorem init10_39 : initialOK (boxAt 10 39) (cachedGrid 10 39) base10_39 = true ∧
    basicTree 10 39 base10_39 = true := by
  have h : (initialOK (boxAt 10 39) (cachedGrid 10 39) base10_39 &&
      basicTree 10 39 base10_39) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_39 : Prepared 10 39 := Or.inr ⟨base10_39,init10_39⟩
def base10_40 : Nat := baseWord 10 40
theorem init10_40 : initialOK (boxAt 10 40) (cachedGrid 10 40) base10_40 = true ∧
    basicTree 10 40 base10_40 = true := by
  have h : (initialOK (boxAt 10 40) (cachedGrid 10 40) base10_40 &&
      basicTree 10 40 base10_40) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_40 : Prepared 10 40 := Or.inr ⟨base10_40,init10_40⟩
def base10_41 : Nat := baseWord 10 41
theorem init10_41 : initialOK (boxAt 10 41) (cachedGrid 10 41) base10_41 = true ∧
    basicTree 10 41 base10_41 = true := by
  have h : (initialOK (boxAt 10 41) (cachedGrid 10 41) base10_41 &&
      basicTree 10 41 base10_41) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_41 : Prepared 10 41 := Or.inr ⟨base10_41,init10_41⟩
def base10_42 : Nat := baseWord 10 42
theorem init10_42 : initialOK (boxAt 10 42) (cachedGrid 10 42) base10_42 = true ∧
    basicTree 10 42 base10_42 = true := by
  have h : (initialOK (boxAt 10 42) (cachedGrid 10 42) base10_42 &&
      basicTree 10 42 base10_42) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_42 : Prepared 10 42 := Or.inr ⟨base10_42,init10_42⟩
def base10_43 : Nat := baseWord 10 43
theorem init10_43 : initialOK (boxAt 10 43) (cachedGrid 10 43) base10_43 = true ∧
    basicTree 10 43 base10_43 = true := by
  have h : (initialOK (boxAt 10 43) (cachedGrid 10 43) base10_43 &&
      basicTree 10 43 base10_43) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_43 : Prepared 10 43 := Or.inr ⟨base10_43,init10_43⟩
def base10_44 : Nat := baseWord 10 44
theorem init10_44 : initialOK (boxAt 10 44) (cachedGrid 10 44) base10_44 = true ∧
    basicTree 10 44 base10_44 = true := by
  have h : (initialOK (boxAt 10 44) (cachedGrid 10 44) base10_44 &&
      basicTree 10 44 base10_44) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_44 : Prepared 10 44 := Or.inr ⟨base10_44,init10_44⟩
def base10_45 : Nat := baseWord 10 45
theorem init10_45 : initialOK (boxAt 10 45) (cachedGrid 10 45) base10_45 = true ∧
    basicTree 10 45 base10_45 = true := by
  have h : (initialOK (boxAt 10 45) (cachedGrid 10 45) base10_45 &&
      basicTree 10 45 base10_45) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_45 : Prepared 10 45 := Or.inr ⟨base10_45,init10_45⟩
def base10_46 : Nat := baseWord 10 46
theorem init10_46 : initialOK (boxAt 10 46) (cachedGrid 10 46) base10_46 = true ∧
    basicTree 10 46 base10_46 = true := by
  have h : (initialOK (boxAt 10 46) (cachedGrid 10 46) base10_46 &&
      basicTree 10 46 base10_46) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_46 : Prepared 10 46 := Or.inr ⟨base10_46,init10_46⟩
def base10_47 : Nat := baseWord 10 47
theorem init10_47 : initialOK (boxAt 10 47) (cachedGrid 10 47) base10_47 = true ∧
    basicTree 10 47 base10_47 = true := by
  have h : (initialOK (boxAt 10 47) (cachedGrid 10 47) base10_47 &&
      basicTree 10 47 base10_47) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_47 : Prepared 10 47 := Or.inr ⟨base10_47,init10_47⟩

end Stage8Universal.D512
