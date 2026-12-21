import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base68_32 : Nat := baseWord 68 32
theorem init68_32 : initialOK (boxAt 68 32) (cachedGrid 68 32) base68_32 = true ∧
    basicTree 68 32 base68_32 = true := by
  have h : (initialOK (boxAt 68 32) (cachedGrid 68 32) base68_32 &&
      basicTree 68 32 base68_32) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_32 : Prepared 68 32 := Or.inr ⟨base68_32,init68_32⟩
def base68_33 : Nat := baseWord 68 33
theorem init68_33 : initialOK (boxAt 68 33) (cachedGrid 68 33) base68_33 = true ∧
    basicTree 68 33 base68_33 = true := by
  have h : (initialOK (boxAt 68 33) (cachedGrid 68 33) base68_33 &&
      basicTree 68 33 base68_33) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_33 : Prepared 68 33 := Or.inr ⟨base68_33,init68_33⟩
def base68_34 : Nat := baseWord 68 34
theorem init68_34 : initialOK (boxAt 68 34) (cachedGrid 68 34) base68_34 = true ∧
    basicTree 68 34 base68_34 = true := by
  have h : (initialOK (boxAt 68 34) (cachedGrid 68 34) base68_34 &&
      basicTree 68 34 base68_34) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_34 : Prepared 68 34 := Or.inr ⟨base68_34,init68_34⟩
def base68_35 : Nat := baseWord 68 35
theorem init68_35 : initialOK (boxAt 68 35) (cachedGrid 68 35) base68_35 = true ∧
    basicTree 68 35 base68_35 = true := by
  have h : (initialOK (boxAt 68 35) (cachedGrid 68 35) base68_35 &&
      basicTree 68 35 base68_35) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_35 : Prepared 68 35 := Or.inr ⟨base68_35,init68_35⟩
def base68_36 : Nat := baseWord 68 36
theorem init68_36 : initialOK (boxAt 68 36) (cachedGrid 68 36) base68_36 = true ∧
    basicTree 68 36 base68_36 = true := by
  have h : (initialOK (boxAt 68 36) (cachedGrid 68 36) base68_36 &&
      basicTree 68 36 base68_36) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_36 : Prepared 68 36 := Or.inr ⟨base68_36,init68_36⟩
def base68_37 : Nat := baseWord 68 37
theorem init68_37 : initialOK (boxAt 68 37) (cachedGrid 68 37) base68_37 = true ∧
    basicTree 68 37 base68_37 = true := by
  have h : (initialOK (boxAt 68 37) (cachedGrid 68 37) base68_37 &&
      basicTree 68 37 base68_37) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_37 : Prepared 68 37 := Or.inr ⟨base68_37,init68_37⟩
def base68_38 : Nat := baseWord 68 38
theorem init68_38 : initialOK (boxAt 68 38) (cachedGrid 68 38) base68_38 = true ∧
    basicTree 68 38 base68_38 = true := by
  have h : (initialOK (boxAt 68 38) (cachedGrid 68 38) base68_38 &&
      basicTree 68 38 base68_38) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_38 : Prepared 68 38 := Or.inr ⟨base68_38,init68_38⟩
def base68_39 : Nat := baseWord 68 39
theorem init68_39 : initialOK (boxAt 68 39) (cachedGrid 68 39) base68_39 = true ∧
    basicTree 68 39 base68_39 = true := by
  have h : (initialOK (boxAt 68 39) (cachedGrid 68 39) base68_39 &&
      basicTree 68 39 base68_39) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_39 : Prepared 68 39 := Or.inr ⟨base68_39,init68_39⟩
def base68_40 : Nat := baseWord 68 40
theorem init68_40 : initialOK (boxAt 68 40) (cachedGrid 68 40) base68_40 = true ∧
    basicTree 68 40 base68_40 = true := by
  have h : (initialOK (boxAt 68 40) (cachedGrid 68 40) base68_40 &&
      basicTree 68 40 base68_40) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_40 : Prepared 68 40 := Or.inr ⟨base68_40,init68_40⟩
def base68_41 : Nat := baseWord 68 41
theorem init68_41 : initialOK (boxAt 68 41) (cachedGrid 68 41) base68_41 = true ∧
    basicTree 68 41 base68_41 = true := by
  have h : (initialOK (boxAt 68 41) (cachedGrid 68 41) base68_41 &&
      basicTree 68 41 base68_41) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_41 : Prepared 68 41 := Or.inr ⟨base68_41,init68_41⟩
def base68_42 : Nat := baseWord 68 42
theorem init68_42 : initialOK (boxAt 68 42) (cachedGrid 68 42) base68_42 = true ∧
    basicTree 68 42 base68_42 = true := by
  have h : (initialOK (boxAt 68 42) (cachedGrid 68 42) base68_42 &&
      basicTree 68 42 base68_42) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_42 : Prepared 68 42 := Or.inr ⟨base68_42,init68_42⟩
def base68_43 : Nat := baseWord 68 43
theorem init68_43 : initialOK (boxAt 68 43) (cachedGrid 68 43) base68_43 = true ∧
    basicTree 68 43 base68_43 = true := by
  have h : (initialOK (boxAt 68 43) (cachedGrid 68 43) base68_43 &&
      basicTree 68 43 base68_43) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_43 : Prepared 68 43 := Or.inr ⟨base68_43,init68_43⟩
def base68_44 : Nat := baseWord 68 44
theorem init68_44 : initialOK (boxAt 68 44) (cachedGrid 68 44) base68_44 = true ∧
    basicTree 68 44 base68_44 = true := by
  have h : (initialOK (boxAt 68 44) (cachedGrid 68 44) base68_44 &&
      basicTree 68 44 base68_44) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_44 : Prepared 68 44 := Or.inr ⟨base68_44,init68_44⟩
def base68_45 : Nat := baseWord 68 45
theorem init68_45 : initialOK (boxAt 68 45) (cachedGrid 68 45) base68_45 = true ∧
    basicTree 68 45 base68_45 = true := by
  have h : (initialOK (boxAt 68 45) (cachedGrid 68 45) base68_45 &&
      basicTree 68 45 base68_45) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_45 : Prepared 68 45 := Or.inr ⟨base68_45,init68_45⟩
def base68_46 : Nat := baseWord 68 46
theorem init68_46 : initialOK (boxAt 68 46) (cachedGrid 68 46) base68_46 = true ∧
    basicTree 68 46 base68_46 = true := by
  have h : (initialOK (boxAt 68 46) (cachedGrid 68 46) base68_46 &&
      basicTree 68 46 base68_46) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_46 : Prepared 68 46 := Or.inr ⟨base68_46,init68_46⟩
def base68_47 : Nat := baseWord 68 47
theorem init68_47 : initialOK (boxAt 68 47) (cachedGrid 68 47) base68_47 = true ∧
    basicTree 68 47 base68_47 = true := by
  have h : (initialOK (boxAt 68 47) (cachedGrid 68 47) base68_47 &&
      basicTree 68 47 base68_47) = true := by
    rw [basicTree, treeAt_row 68 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep68_47 : Prepared 68 47 := Or.inr ⟨base68_47,init68_47⟩

end Stage8Universal.D512
