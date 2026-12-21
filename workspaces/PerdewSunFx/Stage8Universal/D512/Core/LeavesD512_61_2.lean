import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base61_32 : Nat := baseWord 61 32
theorem init61_32 : initialOK (boxAt 61 32) (cachedGrid 61 32) base61_32 = true ∧
    basicTree 61 32 base61_32 = true := by
  have h : (initialOK (boxAt 61 32) (cachedGrid 61 32) base61_32 &&
      basicTree 61 32 base61_32) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_32 : Prepared 61 32 := Or.inr ⟨base61_32,init61_32⟩
def base61_33 : Nat := baseWord 61 33
theorem init61_33 : initialOK (boxAt 61 33) (cachedGrid 61 33) base61_33 = true ∧
    basicTree 61 33 base61_33 = true := by
  have h : (initialOK (boxAt 61 33) (cachedGrid 61 33) base61_33 &&
      basicTree 61 33 base61_33) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_33 : Prepared 61 33 := Or.inr ⟨base61_33,init61_33⟩
def base61_34 : Nat := baseWord 61 34
theorem init61_34 : initialOK (boxAt 61 34) (cachedGrid 61 34) base61_34 = true ∧
    basicTree 61 34 base61_34 = true := by
  have h : (initialOK (boxAt 61 34) (cachedGrid 61 34) base61_34 &&
      basicTree 61 34 base61_34) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_34 : Prepared 61 34 := Or.inr ⟨base61_34,init61_34⟩
def base61_35 : Nat := baseWord 61 35
theorem init61_35 : initialOK (boxAt 61 35) (cachedGrid 61 35) base61_35 = true ∧
    basicTree 61 35 base61_35 = true := by
  have h : (initialOK (boxAt 61 35) (cachedGrid 61 35) base61_35 &&
      basicTree 61 35 base61_35) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_35 : Prepared 61 35 := Or.inr ⟨base61_35,init61_35⟩
def base61_36 : Nat := baseWord 61 36
theorem init61_36 : initialOK (boxAt 61 36) (cachedGrid 61 36) base61_36 = true ∧
    basicTree 61 36 base61_36 = true := by
  have h : (initialOK (boxAt 61 36) (cachedGrid 61 36) base61_36 &&
      basicTree 61 36 base61_36) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_36 : Prepared 61 36 := Or.inr ⟨base61_36,init61_36⟩
def base61_37 : Nat := baseWord 61 37
theorem init61_37 : initialOK (boxAt 61 37) (cachedGrid 61 37) base61_37 = true ∧
    basicTree 61 37 base61_37 = true := by
  have h : (initialOK (boxAt 61 37) (cachedGrid 61 37) base61_37 &&
      basicTree 61 37 base61_37) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_37 : Prepared 61 37 := Or.inr ⟨base61_37,init61_37⟩
def base61_38 : Nat := baseWord 61 38
theorem init61_38 : initialOK (boxAt 61 38) (cachedGrid 61 38) base61_38 = true ∧
    basicTree 61 38 base61_38 = true := by
  have h : (initialOK (boxAt 61 38) (cachedGrid 61 38) base61_38 &&
      basicTree 61 38 base61_38) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_38 : Prepared 61 38 := Or.inr ⟨base61_38,init61_38⟩
def base61_39 : Nat := baseWord 61 39
theorem init61_39 : initialOK (boxAt 61 39) (cachedGrid 61 39) base61_39 = true ∧
    basicTree 61 39 base61_39 = true := by
  have h : (initialOK (boxAt 61 39) (cachedGrid 61 39) base61_39 &&
      basicTree 61 39 base61_39) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_39 : Prepared 61 39 := Or.inr ⟨base61_39,init61_39⟩
def base61_40 : Nat := baseWord 61 40
theorem init61_40 : initialOK (boxAt 61 40) (cachedGrid 61 40) base61_40 = true ∧
    basicTree 61 40 base61_40 = true := by
  have h : (initialOK (boxAt 61 40) (cachedGrid 61 40) base61_40 &&
      basicTree 61 40 base61_40) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_40 : Prepared 61 40 := Or.inr ⟨base61_40,init61_40⟩
def base61_41 : Nat := baseWord 61 41
theorem init61_41 : initialOK (boxAt 61 41) (cachedGrid 61 41) base61_41 = true ∧
    basicTree 61 41 base61_41 = true := by
  have h : (initialOK (boxAt 61 41) (cachedGrid 61 41) base61_41 &&
      basicTree 61 41 base61_41) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_41 : Prepared 61 41 := Or.inr ⟨base61_41,init61_41⟩
def base61_42 : Nat := baseWord 61 42
theorem init61_42 : initialOK (boxAt 61 42) (cachedGrid 61 42) base61_42 = true ∧
    basicTree 61 42 base61_42 = true := by
  have h : (initialOK (boxAt 61 42) (cachedGrid 61 42) base61_42 &&
      basicTree 61 42 base61_42) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_42 : Prepared 61 42 := Or.inr ⟨base61_42,init61_42⟩
def base61_43 : Nat := baseWord 61 43
theorem init61_43 : initialOK (boxAt 61 43) (cachedGrid 61 43) base61_43 = true ∧
    basicTree 61 43 base61_43 = true := by
  have h : (initialOK (boxAt 61 43) (cachedGrid 61 43) base61_43 &&
      basicTree 61 43 base61_43) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_43 : Prepared 61 43 := Or.inr ⟨base61_43,init61_43⟩
def base61_44 : Nat := baseWord 61 44
theorem init61_44 : initialOK (boxAt 61 44) (cachedGrid 61 44) base61_44 = true ∧
    basicTree 61 44 base61_44 = true := by
  have h : (initialOK (boxAt 61 44) (cachedGrid 61 44) base61_44 &&
      basicTree 61 44 base61_44) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_44 : Prepared 61 44 := Or.inr ⟨base61_44,init61_44⟩
def base61_45 : Nat := baseWord 61 45
theorem init61_45 : initialOK (boxAt 61 45) (cachedGrid 61 45) base61_45 = true ∧
    basicTree 61 45 base61_45 = true := by
  have h : (initialOK (boxAt 61 45) (cachedGrid 61 45) base61_45 &&
      basicTree 61 45 base61_45) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_45 : Prepared 61 45 := Or.inr ⟨base61_45,init61_45⟩
def base61_46 : Nat := baseWord 61 46
theorem init61_46 : initialOK (boxAt 61 46) (cachedGrid 61 46) base61_46 = true ∧
    basicTree 61 46 base61_46 = true := by
  have h : (initialOK (boxAt 61 46) (cachedGrid 61 46) base61_46 &&
      basicTree 61 46 base61_46) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_46 : Prepared 61 46 := Or.inr ⟨base61_46,init61_46⟩
def base61_47 : Nat := baseWord 61 47
theorem init61_47 : initialOK (boxAt 61 47) (cachedGrid 61 47) base61_47 = true ∧
    basicTree 61 47 base61_47 = true := by
  have h : (initialOK (boxAt 61 47) (cachedGrid 61 47) base61_47 &&
      basicTree 61 47 base61_47) = true := by
    rw [basicTree, treeAt_row 61 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep61_47 : Prepared 61 47 := Or.inr ⟨base61_47,init61_47⟩

end Stage8Universal.D512
