import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base62_32 : Nat := baseWord 62 32
theorem init62_32 : initialOK (boxAt 62 32) (cachedGrid 62 32) base62_32 = true ∧
    basicTree 62 32 base62_32 = true := by
  have h : (initialOK (boxAt 62 32) (cachedGrid 62 32) base62_32 &&
      basicTree 62 32 base62_32) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_32 : Prepared 62 32 := Or.inr ⟨base62_32,init62_32⟩
def base62_33 : Nat := baseWord 62 33
theorem init62_33 : initialOK (boxAt 62 33) (cachedGrid 62 33) base62_33 = true ∧
    basicTree 62 33 base62_33 = true := by
  have h : (initialOK (boxAt 62 33) (cachedGrid 62 33) base62_33 &&
      basicTree 62 33 base62_33) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_33 : Prepared 62 33 := Or.inr ⟨base62_33,init62_33⟩
def base62_34 : Nat := baseWord 62 34
theorem init62_34 : initialOK (boxAt 62 34) (cachedGrid 62 34) base62_34 = true ∧
    basicTree 62 34 base62_34 = true := by
  have h : (initialOK (boxAt 62 34) (cachedGrid 62 34) base62_34 &&
      basicTree 62 34 base62_34) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_34 : Prepared 62 34 := Or.inr ⟨base62_34,init62_34⟩
def base62_35 : Nat := baseWord 62 35
theorem init62_35 : initialOK (boxAt 62 35) (cachedGrid 62 35) base62_35 = true ∧
    basicTree 62 35 base62_35 = true := by
  have h : (initialOK (boxAt 62 35) (cachedGrid 62 35) base62_35 &&
      basicTree 62 35 base62_35) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_35 : Prepared 62 35 := Or.inr ⟨base62_35,init62_35⟩
def base62_36 : Nat := baseWord 62 36
theorem init62_36 : initialOK (boxAt 62 36) (cachedGrid 62 36) base62_36 = true ∧
    basicTree 62 36 base62_36 = true := by
  have h : (initialOK (boxAt 62 36) (cachedGrid 62 36) base62_36 &&
      basicTree 62 36 base62_36) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_36 : Prepared 62 36 := Or.inr ⟨base62_36,init62_36⟩
def base62_37 : Nat := baseWord 62 37
theorem init62_37 : initialOK (boxAt 62 37) (cachedGrid 62 37) base62_37 = true ∧
    basicTree 62 37 base62_37 = true := by
  have h : (initialOK (boxAt 62 37) (cachedGrid 62 37) base62_37 &&
      basicTree 62 37 base62_37) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_37 : Prepared 62 37 := Or.inr ⟨base62_37,init62_37⟩
def base62_38 : Nat := baseWord 62 38
theorem init62_38 : initialOK (boxAt 62 38) (cachedGrid 62 38) base62_38 = true ∧
    basicTree 62 38 base62_38 = true := by
  have h : (initialOK (boxAt 62 38) (cachedGrid 62 38) base62_38 &&
      basicTree 62 38 base62_38) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_38 : Prepared 62 38 := Or.inr ⟨base62_38,init62_38⟩
def base62_39 : Nat := baseWord 62 39
theorem init62_39 : initialOK (boxAt 62 39) (cachedGrid 62 39) base62_39 = true ∧
    basicTree 62 39 base62_39 = true := by
  have h : (initialOK (boxAt 62 39) (cachedGrid 62 39) base62_39 &&
      basicTree 62 39 base62_39) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_39 : Prepared 62 39 := Or.inr ⟨base62_39,init62_39⟩
def base62_40 : Nat := baseWord 62 40
theorem init62_40 : initialOK (boxAt 62 40) (cachedGrid 62 40) base62_40 = true ∧
    basicTree 62 40 base62_40 = true := by
  have h : (initialOK (boxAt 62 40) (cachedGrid 62 40) base62_40 &&
      basicTree 62 40 base62_40) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_40 : Prepared 62 40 := Or.inr ⟨base62_40,init62_40⟩
def base62_41 : Nat := baseWord 62 41
theorem init62_41 : initialOK (boxAt 62 41) (cachedGrid 62 41) base62_41 = true ∧
    basicTree 62 41 base62_41 = true := by
  have h : (initialOK (boxAt 62 41) (cachedGrid 62 41) base62_41 &&
      basicTree 62 41 base62_41) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_41 : Prepared 62 41 := Or.inr ⟨base62_41,init62_41⟩
def base62_42 : Nat := baseWord 62 42
theorem init62_42 : initialOK (boxAt 62 42) (cachedGrid 62 42) base62_42 = true ∧
    basicTree 62 42 base62_42 = true := by
  have h : (initialOK (boxAt 62 42) (cachedGrid 62 42) base62_42 &&
      basicTree 62 42 base62_42) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_42 : Prepared 62 42 := Or.inr ⟨base62_42,init62_42⟩
def base62_43 : Nat := baseWord 62 43
theorem init62_43 : initialOK (boxAt 62 43) (cachedGrid 62 43) base62_43 = true ∧
    basicTree 62 43 base62_43 = true := by
  have h : (initialOK (boxAt 62 43) (cachedGrid 62 43) base62_43 &&
      basicTree 62 43 base62_43) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_43 : Prepared 62 43 := Or.inr ⟨base62_43,init62_43⟩
def base62_44 : Nat := baseWord 62 44
theorem init62_44 : initialOK (boxAt 62 44) (cachedGrid 62 44) base62_44 = true ∧
    basicTree 62 44 base62_44 = true := by
  have h : (initialOK (boxAt 62 44) (cachedGrid 62 44) base62_44 &&
      basicTree 62 44 base62_44) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_44 : Prepared 62 44 := Or.inr ⟨base62_44,init62_44⟩
def base62_45 : Nat := baseWord 62 45
theorem init62_45 : initialOK (boxAt 62 45) (cachedGrid 62 45) base62_45 = true ∧
    basicTree 62 45 base62_45 = true := by
  have h : (initialOK (boxAt 62 45) (cachedGrid 62 45) base62_45 &&
      basicTree 62 45 base62_45) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_45 : Prepared 62 45 := Or.inr ⟨base62_45,init62_45⟩
def base62_46 : Nat := baseWord 62 46
theorem init62_46 : initialOK (boxAt 62 46) (cachedGrid 62 46) base62_46 = true ∧
    basicTree 62 46 base62_46 = true := by
  have h : (initialOK (boxAt 62 46) (cachedGrid 62 46) base62_46 &&
      basicTree 62 46 base62_46) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_46 : Prepared 62 46 := Or.inr ⟨base62_46,init62_46⟩
def base62_47 : Nat := baseWord 62 47
theorem init62_47 : initialOK (boxAt 62 47) (cachedGrid 62 47) base62_47 = true ∧
    basicTree 62 47 base62_47 = true := by
  have h : (initialOK (boxAt 62 47) (cachedGrid 62 47) base62_47 &&
      basicTree 62 47 base62_47) = true := by
    rw [basicTree, treeAt_row 62 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep62_47 : Prepared 62 47 := Or.inr ⟨base62_47,init62_47⟩

end Stage8Universal.D512
