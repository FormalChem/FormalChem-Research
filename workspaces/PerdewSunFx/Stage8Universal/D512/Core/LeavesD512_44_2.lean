import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base44_32 : Nat := baseWord 44 32
theorem init44_32 : initialOK (boxAt 44 32) (cachedGrid 44 32) base44_32 = true ∧
    basicTree 44 32 base44_32 = true := by
  have h : (initialOK (boxAt 44 32) (cachedGrid 44 32) base44_32 &&
      basicTree 44 32 base44_32) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_32 : Prepared 44 32 := Or.inr ⟨base44_32,init44_32⟩
def base44_33 : Nat := baseWord 44 33
theorem init44_33 : initialOK (boxAt 44 33) (cachedGrid 44 33) base44_33 = true ∧
    basicTree 44 33 base44_33 = true := by
  have h : (initialOK (boxAt 44 33) (cachedGrid 44 33) base44_33 &&
      basicTree 44 33 base44_33) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_33 : Prepared 44 33 := Or.inr ⟨base44_33,init44_33⟩
def base44_34 : Nat := baseWord 44 34
theorem init44_34 : initialOK (boxAt 44 34) (cachedGrid 44 34) base44_34 = true ∧
    basicTree 44 34 base44_34 = true := by
  have h : (initialOK (boxAt 44 34) (cachedGrid 44 34) base44_34 &&
      basicTree 44 34 base44_34) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_34 : Prepared 44 34 := Or.inr ⟨base44_34,init44_34⟩
def base44_35 : Nat := baseWord 44 35
theorem init44_35 : initialOK (boxAt 44 35) (cachedGrid 44 35) base44_35 = true ∧
    basicTree 44 35 base44_35 = true := by
  have h : (initialOK (boxAt 44 35) (cachedGrid 44 35) base44_35 &&
      basicTree 44 35 base44_35) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_35 : Prepared 44 35 := Or.inr ⟨base44_35,init44_35⟩
def base44_36 : Nat := baseWord 44 36
theorem init44_36 : initialOK (boxAt 44 36) (cachedGrid 44 36) base44_36 = true ∧
    basicTree 44 36 base44_36 = true := by
  have h : (initialOK (boxAt 44 36) (cachedGrid 44 36) base44_36 &&
      basicTree 44 36 base44_36) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_36 : Prepared 44 36 := Or.inr ⟨base44_36,init44_36⟩
def base44_37 : Nat := baseWord 44 37
theorem init44_37 : initialOK (boxAt 44 37) (cachedGrid 44 37) base44_37 = true ∧
    basicTree 44 37 base44_37 = true := by
  have h : (initialOK (boxAt 44 37) (cachedGrid 44 37) base44_37 &&
      basicTree 44 37 base44_37) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_37 : Prepared 44 37 := Or.inr ⟨base44_37,init44_37⟩
def base44_38 : Nat := baseWord 44 38
theorem init44_38 : initialOK (boxAt 44 38) (cachedGrid 44 38) base44_38 = true ∧
    basicTree 44 38 base44_38 = true := by
  have h : (initialOK (boxAt 44 38) (cachedGrid 44 38) base44_38 &&
      basicTree 44 38 base44_38) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_38 : Prepared 44 38 := Or.inr ⟨base44_38,init44_38⟩
def base44_39 : Nat := baseWord 44 39
theorem init44_39 : initialOK (boxAt 44 39) (cachedGrid 44 39) base44_39 = true ∧
    basicTree 44 39 base44_39 = true := by
  have h : (initialOK (boxAt 44 39) (cachedGrid 44 39) base44_39 &&
      basicTree 44 39 base44_39) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_39 : Prepared 44 39 := Or.inr ⟨base44_39,init44_39⟩
def base44_40 : Nat := baseWord 44 40
theorem init44_40 : initialOK (boxAt 44 40) (cachedGrid 44 40) base44_40 = true ∧
    basicTree 44 40 base44_40 = true := by
  have h : (initialOK (boxAt 44 40) (cachedGrid 44 40) base44_40 &&
      basicTree 44 40 base44_40) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_40 : Prepared 44 40 := Or.inr ⟨base44_40,init44_40⟩
def base44_41 : Nat := baseWord 44 41
theorem init44_41 : initialOK (boxAt 44 41) (cachedGrid 44 41) base44_41 = true ∧
    basicTree 44 41 base44_41 = true := by
  have h : (initialOK (boxAt 44 41) (cachedGrid 44 41) base44_41 &&
      basicTree 44 41 base44_41) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_41 : Prepared 44 41 := Or.inr ⟨base44_41,init44_41⟩
def base44_42 : Nat := baseWord 44 42
theorem init44_42 : initialOK (boxAt 44 42) (cachedGrid 44 42) base44_42 = true ∧
    basicTree 44 42 base44_42 = true := by
  have h : (initialOK (boxAt 44 42) (cachedGrid 44 42) base44_42 &&
      basicTree 44 42 base44_42) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_42 : Prepared 44 42 := Or.inr ⟨base44_42,init44_42⟩
def base44_43 : Nat := baseWord 44 43
theorem init44_43 : initialOK (boxAt 44 43) (cachedGrid 44 43) base44_43 = true ∧
    basicTree 44 43 base44_43 = true := by
  have h : (initialOK (boxAt 44 43) (cachedGrid 44 43) base44_43 &&
      basicTree 44 43 base44_43) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_43 : Prepared 44 43 := Or.inr ⟨base44_43,init44_43⟩
def base44_44 : Nat := baseWord 44 44
theorem init44_44 : initialOK (boxAt 44 44) (cachedGrid 44 44) base44_44 = true ∧
    basicTree 44 44 base44_44 = true := by
  have h : (initialOK (boxAt 44 44) (cachedGrid 44 44) base44_44 &&
      basicTree 44 44 base44_44) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_44 : Prepared 44 44 := Or.inr ⟨base44_44,init44_44⟩
def base44_45 : Nat := baseWord 44 45
theorem init44_45 : initialOK (boxAt 44 45) (cachedGrid 44 45) base44_45 = true ∧
    basicTree 44 45 base44_45 = true := by
  have h : (initialOK (boxAt 44 45) (cachedGrid 44 45) base44_45 &&
      basicTree 44 45 base44_45) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_45 : Prepared 44 45 := Or.inr ⟨base44_45,init44_45⟩
def base44_46 : Nat := baseWord 44 46
theorem init44_46 : initialOK (boxAt 44 46) (cachedGrid 44 46) base44_46 = true ∧
    basicTree 44 46 base44_46 = true := by
  have h : (initialOK (boxAt 44 46) (cachedGrid 44 46) base44_46 &&
      basicTree 44 46 base44_46) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_46 : Prepared 44 46 := Or.inr ⟨base44_46,init44_46⟩
def base44_47 : Nat := baseWord 44 47
theorem init44_47 : initialOK (boxAt 44 47) (cachedGrid 44 47) base44_47 = true ∧
    basicTree 44 47 base44_47 = true := by
  have h : (initialOK (boxAt 44 47) (cachedGrid 44 47) base44_47 &&
      basicTree 44 47 base44_47) = true := by
    rw [basicTree, treeAt_row 44 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep44_47 : Prepared 44 47 := Or.inr ⟨base44_47,init44_47⟩

end Stage8Universal.D512
