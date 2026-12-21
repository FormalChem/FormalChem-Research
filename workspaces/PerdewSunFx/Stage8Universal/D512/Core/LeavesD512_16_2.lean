import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_32 : Nat := baseWord 16 32
theorem init16_32 : initialOK (boxAt 16 32) (cachedGrid 16 32) base16_32 = true ∧
    basicTree 16 32 base16_32 = true := by
  have h : (initialOK (boxAt 16 32) (cachedGrid 16 32) base16_32 &&
      basicTree 16 32 base16_32) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_32 : Prepared 16 32 := Or.inr ⟨base16_32,init16_32⟩
def base16_33 : Nat := baseWord 16 33
theorem init16_33 : initialOK (boxAt 16 33) (cachedGrid 16 33) base16_33 = true ∧
    basicTree 16 33 base16_33 = true := by
  have h : (initialOK (boxAt 16 33) (cachedGrid 16 33) base16_33 &&
      basicTree 16 33 base16_33) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_33 : Prepared 16 33 := Or.inr ⟨base16_33,init16_33⟩
def base16_34 : Nat := baseWord 16 34
theorem init16_34 : initialOK (boxAt 16 34) (cachedGrid 16 34) base16_34 = true ∧
    basicTree 16 34 base16_34 = true := by
  have h : (initialOK (boxAt 16 34) (cachedGrid 16 34) base16_34 &&
      basicTree 16 34 base16_34) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_34 : Prepared 16 34 := Or.inr ⟨base16_34,init16_34⟩
def base16_35 : Nat := baseWord 16 35
theorem init16_35 : initialOK (boxAt 16 35) (cachedGrid 16 35) base16_35 = true ∧
    basicTree 16 35 base16_35 = true := by
  have h : (initialOK (boxAt 16 35) (cachedGrid 16 35) base16_35 &&
      basicTree 16 35 base16_35) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_35 : Prepared 16 35 := Or.inr ⟨base16_35,init16_35⟩
def base16_36 : Nat := baseWord 16 36
theorem init16_36 : initialOK (boxAt 16 36) (cachedGrid 16 36) base16_36 = true ∧
    basicTree 16 36 base16_36 = true := by
  have h : (initialOK (boxAt 16 36) (cachedGrid 16 36) base16_36 &&
      basicTree 16 36 base16_36) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_36 : Prepared 16 36 := Or.inr ⟨base16_36,init16_36⟩
def base16_37 : Nat := baseWord 16 37
theorem init16_37 : initialOK (boxAt 16 37) (cachedGrid 16 37) base16_37 = true ∧
    basicTree 16 37 base16_37 = true := by
  have h : (initialOK (boxAt 16 37) (cachedGrid 16 37) base16_37 &&
      basicTree 16 37 base16_37) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_37 : Prepared 16 37 := Or.inr ⟨base16_37,init16_37⟩
def base16_38 : Nat := baseWord 16 38
theorem init16_38 : initialOK (boxAt 16 38) (cachedGrid 16 38) base16_38 = true ∧
    basicTree 16 38 base16_38 = true := by
  have h : (initialOK (boxAt 16 38) (cachedGrid 16 38) base16_38 &&
      basicTree 16 38 base16_38) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_38 : Prepared 16 38 := Or.inr ⟨base16_38,init16_38⟩
def base16_39 : Nat := baseWord 16 39
theorem init16_39 : initialOK (boxAt 16 39) (cachedGrid 16 39) base16_39 = true ∧
    basicTree 16 39 base16_39 = true := by
  have h : (initialOK (boxAt 16 39) (cachedGrid 16 39) base16_39 &&
      basicTree 16 39 base16_39) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_39 : Prepared 16 39 := Or.inr ⟨base16_39,init16_39⟩
def base16_40 : Nat := baseWord 16 40
theorem init16_40 : initialOK (boxAt 16 40) (cachedGrid 16 40) base16_40 = true ∧
    basicTree 16 40 base16_40 = true := by
  have h : (initialOK (boxAt 16 40) (cachedGrid 16 40) base16_40 &&
      basicTree 16 40 base16_40) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_40 : Prepared 16 40 := Or.inr ⟨base16_40,init16_40⟩
def base16_41 : Nat := baseWord 16 41
theorem init16_41 : initialOK (boxAt 16 41) (cachedGrid 16 41) base16_41 = true ∧
    basicTree 16 41 base16_41 = true := by
  have h : (initialOK (boxAt 16 41) (cachedGrid 16 41) base16_41 &&
      basicTree 16 41 base16_41) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_41 : Prepared 16 41 := Or.inr ⟨base16_41,init16_41⟩
def base16_42 : Nat := baseWord 16 42
theorem init16_42 : initialOK (boxAt 16 42) (cachedGrid 16 42) base16_42 = true ∧
    basicTree 16 42 base16_42 = true := by
  have h : (initialOK (boxAt 16 42) (cachedGrid 16 42) base16_42 &&
      basicTree 16 42 base16_42) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_42 : Prepared 16 42 := Or.inr ⟨base16_42,init16_42⟩
def base16_43 : Nat := baseWord 16 43
theorem init16_43 : initialOK (boxAt 16 43) (cachedGrid 16 43) base16_43 = true ∧
    basicTree 16 43 base16_43 = true := by
  have h : (initialOK (boxAt 16 43) (cachedGrid 16 43) base16_43 &&
      basicTree 16 43 base16_43) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_43 : Prepared 16 43 := Or.inr ⟨base16_43,init16_43⟩
def base16_44 : Nat := baseWord 16 44
theorem init16_44 : initialOK (boxAt 16 44) (cachedGrid 16 44) base16_44 = true ∧
    basicTree 16 44 base16_44 = true := by
  have h : (initialOK (boxAt 16 44) (cachedGrid 16 44) base16_44 &&
      basicTree 16 44 base16_44) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_44 : Prepared 16 44 := Or.inr ⟨base16_44,init16_44⟩
def base16_45 : Nat := baseWord 16 45
theorem init16_45 : initialOK (boxAt 16 45) (cachedGrid 16 45) base16_45 = true ∧
    basicTree 16 45 base16_45 = true := by
  have h : (initialOK (boxAt 16 45) (cachedGrid 16 45) base16_45 &&
      basicTree 16 45 base16_45) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_45 : Prepared 16 45 := Or.inr ⟨base16_45,init16_45⟩
def base16_46 : Nat := baseWord 16 46
theorem init16_46 : initialOK (boxAt 16 46) (cachedGrid 16 46) base16_46 = true ∧
    basicTree 16 46 base16_46 = true := by
  have h : (initialOK (boxAt 16 46) (cachedGrid 16 46) base16_46 &&
      basicTree 16 46 base16_46) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_46 : Prepared 16 46 := Or.inr ⟨base16_46,init16_46⟩
def base16_47 : Nat := baseWord 16 47
theorem init16_47 : initialOK (boxAt 16 47) (cachedGrid 16 47) base16_47 = true ∧
    basicTree 16 47 base16_47 = true := by
  have h : (initialOK (boxAt 16 47) (cachedGrid 16 47) base16_47 &&
      basicTree 16 47 base16_47) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_47 : Prepared 16 47 := Or.inr ⟨base16_47,init16_47⟩

end Stage8Universal.D512
