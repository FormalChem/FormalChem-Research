import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base8_32 : Nat := baseWord 8 32
theorem init8_32 : initialOK (boxAt 8 32) (cachedGrid 8 32) base8_32 = true ∧
    basicTree 8 32 base8_32 = true := by
  have h : (initialOK (boxAt 8 32) (cachedGrid 8 32) base8_32 &&
      basicTree 8 32 base8_32) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_32 : Prepared 8 32 := Or.inr ⟨base8_32,init8_32⟩
def base8_33 : Nat := baseWord 8 33
theorem init8_33 : initialOK (boxAt 8 33) (cachedGrid 8 33) base8_33 = true ∧
    basicTree 8 33 base8_33 = true := by
  have h : (initialOK (boxAt 8 33) (cachedGrid 8 33) base8_33 &&
      basicTree 8 33 base8_33) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_33 : Prepared 8 33 := Or.inr ⟨base8_33,init8_33⟩
def base8_34 : Nat := baseWord 8 34
theorem init8_34 : initialOK (boxAt 8 34) (cachedGrid 8 34) base8_34 = true ∧
    basicTree 8 34 base8_34 = true := by
  have h : (initialOK (boxAt 8 34) (cachedGrid 8 34) base8_34 &&
      basicTree 8 34 base8_34) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_34 : Prepared 8 34 := Or.inr ⟨base8_34,init8_34⟩
def base8_35 : Nat := baseWord 8 35
theorem init8_35 : initialOK (boxAt 8 35) (cachedGrid 8 35) base8_35 = true ∧
    basicTree 8 35 base8_35 = true := by
  have h : (initialOK (boxAt 8 35) (cachedGrid 8 35) base8_35 &&
      basicTree 8 35 base8_35) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_35 : Prepared 8 35 := Or.inr ⟨base8_35,init8_35⟩
def base8_36 : Nat := baseWord 8 36
theorem init8_36 : initialOK (boxAt 8 36) (cachedGrid 8 36) base8_36 = true ∧
    basicTree 8 36 base8_36 = true := by
  have h : (initialOK (boxAt 8 36) (cachedGrid 8 36) base8_36 &&
      basicTree 8 36 base8_36) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_36 : Prepared 8 36 := Or.inr ⟨base8_36,init8_36⟩
def base8_37 : Nat := baseWord 8 37
theorem init8_37 : initialOK (boxAt 8 37) (cachedGrid 8 37) base8_37 = true ∧
    basicTree 8 37 base8_37 = true := by
  have h : (initialOK (boxAt 8 37) (cachedGrid 8 37) base8_37 &&
      basicTree 8 37 base8_37) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_37 : Prepared 8 37 := Or.inr ⟨base8_37,init8_37⟩
def base8_38 : Nat := baseWord 8 38
theorem init8_38 : initialOK (boxAt 8 38) (cachedGrid 8 38) base8_38 = true ∧
    basicTree 8 38 base8_38 = true := by
  have h : (initialOK (boxAt 8 38) (cachedGrid 8 38) base8_38 &&
      basicTree 8 38 base8_38) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_38 : Prepared 8 38 := Or.inr ⟨base8_38,init8_38⟩
def base8_39 : Nat := baseWord 8 39
theorem init8_39 : initialOK (boxAt 8 39) (cachedGrid 8 39) base8_39 = true ∧
    basicTree 8 39 base8_39 = true := by
  have h : (initialOK (boxAt 8 39) (cachedGrid 8 39) base8_39 &&
      basicTree 8 39 base8_39) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_39 : Prepared 8 39 := Or.inr ⟨base8_39,init8_39⟩
def base8_40 : Nat := baseWord 8 40
theorem init8_40 : initialOK (boxAt 8 40) (cachedGrid 8 40) base8_40 = true ∧
    basicTree 8 40 base8_40 = true := by
  have h : (initialOK (boxAt 8 40) (cachedGrid 8 40) base8_40 &&
      basicTree 8 40 base8_40) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_40 : Prepared 8 40 := Or.inr ⟨base8_40,init8_40⟩
def base8_41 : Nat := baseWord 8 41
theorem init8_41 : initialOK (boxAt 8 41) (cachedGrid 8 41) base8_41 = true ∧
    basicTree 8 41 base8_41 = true := by
  have h : (initialOK (boxAt 8 41) (cachedGrid 8 41) base8_41 &&
      basicTree 8 41 base8_41) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_41 : Prepared 8 41 := Or.inr ⟨base8_41,init8_41⟩
def base8_42 : Nat := baseWord 8 42
theorem init8_42 : initialOK (boxAt 8 42) (cachedGrid 8 42) base8_42 = true ∧
    basicTree 8 42 base8_42 = true := by
  have h : (initialOK (boxAt 8 42) (cachedGrid 8 42) base8_42 &&
      basicTree 8 42 base8_42) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_42 : Prepared 8 42 := Or.inr ⟨base8_42,init8_42⟩
def base8_43 : Nat := baseWord 8 43
theorem init8_43 : initialOK (boxAt 8 43) (cachedGrid 8 43) base8_43 = true ∧
    basicTree 8 43 base8_43 = true := by
  have h : (initialOK (boxAt 8 43) (cachedGrid 8 43) base8_43 &&
      basicTree 8 43 base8_43) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_43 : Prepared 8 43 := Or.inr ⟨base8_43,init8_43⟩
def base8_44 : Nat := baseWord 8 44
theorem init8_44 : initialOK (boxAt 8 44) (cachedGrid 8 44) base8_44 = true ∧
    basicTree 8 44 base8_44 = true := by
  have h : (initialOK (boxAt 8 44) (cachedGrid 8 44) base8_44 &&
      basicTree 8 44 base8_44) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_44 : Prepared 8 44 := Or.inr ⟨base8_44,init8_44⟩
def base8_45 : Nat := baseWord 8 45
theorem init8_45 : initialOK (boxAt 8 45) (cachedGrid 8 45) base8_45 = true ∧
    basicTree 8 45 base8_45 = true := by
  have h : (initialOK (boxAt 8 45) (cachedGrid 8 45) base8_45 &&
      basicTree 8 45 base8_45) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_45 : Prepared 8 45 := Or.inr ⟨base8_45,init8_45⟩
def base8_46 : Nat := baseWord 8 46
theorem init8_46 : initialOK (boxAt 8 46) (cachedGrid 8 46) base8_46 = true ∧
    basicTree 8 46 base8_46 = true := by
  have h : (initialOK (boxAt 8 46) (cachedGrid 8 46) base8_46 &&
      basicTree 8 46 base8_46) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_46 : Prepared 8 46 := Or.inr ⟨base8_46,init8_46⟩
def base8_47 : Nat := baseWord 8 47
theorem init8_47 : initialOK (boxAt 8 47) (cachedGrid 8 47) base8_47 = true ∧
    basicTree 8 47 base8_47 = true := by
  have h : (initialOK (boxAt 8 47) (cachedGrid 8 47) base8_47 &&
      basicTree 8 47 base8_47) = true := by
    rw [basicTree, treeAt_row 8 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep8_47 : Prepared 8 47 := Or.inr ⟨base8_47,init8_47⟩

end Stage8Universal.D512
