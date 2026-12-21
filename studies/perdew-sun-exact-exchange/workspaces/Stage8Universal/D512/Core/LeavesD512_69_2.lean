import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base69_32 : Nat := baseWord 69 32
theorem init69_32 : initialOK (boxAt 69 32) (cachedGrid 69 32) base69_32 = true ∧
    basicTree 69 32 base69_32 = true := by
  have h : (initialOK (boxAt 69 32) (cachedGrid 69 32) base69_32 &&
      basicTree 69 32 base69_32) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_32 : Prepared 69 32 := Or.inr ⟨base69_32,init69_32⟩
def base69_33 : Nat := baseWord 69 33
theorem init69_33 : initialOK (boxAt 69 33) (cachedGrid 69 33) base69_33 = true ∧
    basicTree 69 33 base69_33 = true := by
  have h : (initialOK (boxAt 69 33) (cachedGrid 69 33) base69_33 &&
      basicTree 69 33 base69_33) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_33 : Prepared 69 33 := Or.inr ⟨base69_33,init69_33⟩
def base69_34 : Nat := baseWord 69 34
theorem init69_34 : initialOK (boxAt 69 34) (cachedGrid 69 34) base69_34 = true ∧
    basicTree 69 34 base69_34 = true := by
  have h : (initialOK (boxAt 69 34) (cachedGrid 69 34) base69_34 &&
      basicTree 69 34 base69_34) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_34 : Prepared 69 34 := Or.inr ⟨base69_34,init69_34⟩
def base69_35 : Nat := baseWord 69 35
theorem init69_35 : initialOK (boxAt 69 35) (cachedGrid 69 35) base69_35 = true ∧
    basicTree 69 35 base69_35 = true := by
  have h : (initialOK (boxAt 69 35) (cachedGrid 69 35) base69_35 &&
      basicTree 69 35 base69_35) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_35 : Prepared 69 35 := Or.inr ⟨base69_35,init69_35⟩
def base69_36 : Nat := baseWord 69 36
theorem init69_36 : initialOK (boxAt 69 36) (cachedGrid 69 36) base69_36 = true ∧
    basicTree 69 36 base69_36 = true := by
  have h : (initialOK (boxAt 69 36) (cachedGrid 69 36) base69_36 &&
      basicTree 69 36 base69_36) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_36 : Prepared 69 36 := Or.inr ⟨base69_36,init69_36⟩
def base69_37 : Nat := baseWord 69 37
theorem init69_37 : initialOK (boxAt 69 37) (cachedGrid 69 37) base69_37 = true ∧
    basicTree 69 37 base69_37 = true := by
  have h : (initialOK (boxAt 69 37) (cachedGrid 69 37) base69_37 &&
      basicTree 69 37 base69_37) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_37 : Prepared 69 37 := Or.inr ⟨base69_37,init69_37⟩
def base69_38 : Nat := baseWord 69 38
theorem init69_38 : initialOK (boxAt 69 38) (cachedGrid 69 38) base69_38 = true ∧
    basicTree 69 38 base69_38 = true := by
  have h : (initialOK (boxAt 69 38) (cachedGrid 69 38) base69_38 &&
      basicTree 69 38 base69_38) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_38 : Prepared 69 38 := Or.inr ⟨base69_38,init69_38⟩
def base69_39 : Nat := baseWord 69 39
theorem init69_39 : initialOK (boxAt 69 39) (cachedGrid 69 39) base69_39 = true ∧
    basicTree 69 39 base69_39 = true := by
  have h : (initialOK (boxAt 69 39) (cachedGrid 69 39) base69_39 &&
      basicTree 69 39 base69_39) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_39 : Prepared 69 39 := Or.inr ⟨base69_39,init69_39⟩
def base69_40 : Nat := baseWord 69 40
theorem init69_40 : initialOK (boxAt 69 40) (cachedGrid 69 40) base69_40 = true ∧
    basicTree 69 40 base69_40 = true := by
  have h : (initialOK (boxAt 69 40) (cachedGrid 69 40) base69_40 &&
      basicTree 69 40 base69_40) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_40 : Prepared 69 40 := Or.inr ⟨base69_40,init69_40⟩
def base69_41 : Nat := baseWord 69 41
theorem init69_41 : initialOK (boxAt 69 41) (cachedGrid 69 41) base69_41 = true ∧
    basicTree 69 41 base69_41 = true := by
  have h : (initialOK (boxAt 69 41) (cachedGrid 69 41) base69_41 &&
      basicTree 69 41 base69_41) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_41 : Prepared 69 41 := Or.inr ⟨base69_41,init69_41⟩
def base69_42 : Nat := baseWord 69 42
theorem init69_42 : initialOK (boxAt 69 42) (cachedGrid 69 42) base69_42 = true ∧
    basicTree 69 42 base69_42 = true := by
  have h : (initialOK (boxAt 69 42) (cachedGrid 69 42) base69_42 &&
      basicTree 69 42 base69_42) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_42 : Prepared 69 42 := Or.inr ⟨base69_42,init69_42⟩
def base69_43 : Nat := baseWord 69 43
theorem init69_43 : initialOK (boxAt 69 43) (cachedGrid 69 43) base69_43 = true ∧
    basicTree 69 43 base69_43 = true := by
  have h : (initialOK (boxAt 69 43) (cachedGrid 69 43) base69_43 &&
      basicTree 69 43 base69_43) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_43 : Prepared 69 43 := Or.inr ⟨base69_43,init69_43⟩
def base69_44 : Nat := baseWord 69 44
theorem init69_44 : initialOK (boxAt 69 44) (cachedGrid 69 44) base69_44 = true ∧
    basicTree 69 44 base69_44 = true := by
  have h : (initialOK (boxAt 69 44) (cachedGrid 69 44) base69_44 &&
      basicTree 69 44 base69_44) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_44 : Prepared 69 44 := Or.inr ⟨base69_44,init69_44⟩
def base69_45 : Nat := baseWord 69 45
theorem init69_45 : initialOK (boxAt 69 45) (cachedGrid 69 45) base69_45 = true ∧
    basicTree 69 45 base69_45 = true := by
  have h : (initialOK (boxAt 69 45) (cachedGrid 69 45) base69_45 &&
      basicTree 69 45 base69_45) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_45 : Prepared 69 45 := Or.inr ⟨base69_45,init69_45⟩
def base69_46 : Nat := baseWord 69 46
theorem init69_46 : initialOK (boxAt 69 46) (cachedGrid 69 46) base69_46 = true ∧
    basicTree 69 46 base69_46 = true := by
  have h : (initialOK (boxAt 69 46) (cachedGrid 69 46) base69_46 &&
      basicTree 69 46 base69_46) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_46 : Prepared 69 46 := Or.inr ⟨base69_46,init69_46⟩
def base69_47 : Nat := baseWord 69 47
theorem init69_47 : initialOK (boxAt 69 47) (cachedGrid 69 47) base69_47 = true ∧
    basicTree 69 47 base69_47 = true := by
  have h : (initialOK (boxAt 69 47) (cachedGrid 69 47) base69_47 &&
      basicTree 69 47 base69_47) = true := by
    rw [basicTree, treeAt_row 69 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep69_47 : Prepared 69 47 := Or.inr ⟨base69_47,init69_47⟩

end Stage8Universal.D512
