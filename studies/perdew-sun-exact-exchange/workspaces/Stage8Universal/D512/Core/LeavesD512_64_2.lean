import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base64_32 : Nat := baseWord 64 32
theorem init64_32 : initialOK (boxAt 64 32) (cachedGrid 64 32) base64_32 = true ∧
    basicTree 64 32 base64_32 = true := by
  have h : (initialOK (boxAt 64 32) (cachedGrid 64 32) base64_32 &&
      basicTree 64 32 base64_32) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 32 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_32 : Prepared 64 32 := Or.inr ⟨base64_32,init64_32⟩
def base64_33 : Nat := baseWord 64 33
theorem init64_33 : initialOK (boxAt 64 33) (cachedGrid 64 33) base64_33 = true ∧
    basicTree 64 33 base64_33 = true := by
  have h : (initialOK (boxAt 64 33) (cachedGrid 64 33) base64_33 &&
      basicTree 64 33 base64_33) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 33 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_33 : Prepared 64 33 := Or.inr ⟨base64_33,init64_33⟩
def base64_34 : Nat := baseWord 64 34
theorem init64_34 : initialOK (boxAt 64 34) (cachedGrid 64 34) base64_34 = true ∧
    basicTree 64 34 base64_34 = true := by
  have h : (initialOK (boxAt 64 34) (cachedGrid 64 34) base64_34 &&
      basicTree 64 34 base64_34) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 34 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_34 : Prepared 64 34 := Or.inr ⟨base64_34,init64_34⟩
def base64_35 : Nat := baseWord 64 35
theorem init64_35 : initialOK (boxAt 64 35) (cachedGrid 64 35) base64_35 = true ∧
    basicTree 64 35 base64_35 = true := by
  have h : (initialOK (boxAt 64 35) (cachedGrid 64 35) base64_35 &&
      basicTree 64 35 base64_35) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 35 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_35 : Prepared 64 35 := Or.inr ⟨base64_35,init64_35⟩
def base64_36 : Nat := baseWord 64 36
theorem init64_36 : initialOK (boxAt 64 36) (cachedGrid 64 36) base64_36 = true ∧
    basicTree 64 36 base64_36 = true := by
  have h : (initialOK (boxAt 64 36) (cachedGrid 64 36) base64_36 &&
      basicTree 64 36 base64_36) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 36 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_36 : Prepared 64 36 := Or.inr ⟨base64_36,init64_36⟩
def base64_37 : Nat := baseWord 64 37
theorem init64_37 : initialOK (boxAt 64 37) (cachedGrid 64 37) base64_37 = true ∧
    basicTree 64 37 base64_37 = true := by
  have h : (initialOK (boxAt 64 37) (cachedGrid 64 37) base64_37 &&
      basicTree 64 37 base64_37) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 37 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_37 : Prepared 64 37 := Or.inr ⟨base64_37,init64_37⟩
def base64_38 : Nat := baseWord 64 38
theorem init64_38 : initialOK (boxAt 64 38) (cachedGrid 64 38) base64_38 = true ∧
    basicTree 64 38 base64_38 = true := by
  have h : (initialOK (boxAt 64 38) (cachedGrid 64 38) base64_38 &&
      basicTree 64 38 base64_38) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 38 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_38 : Prepared 64 38 := Or.inr ⟨base64_38,init64_38⟩
def base64_39 : Nat := baseWord 64 39
theorem init64_39 : initialOK (boxAt 64 39) (cachedGrid 64 39) base64_39 = true ∧
    basicTree 64 39 base64_39 = true := by
  have h : (initialOK (boxAt 64 39) (cachedGrid 64 39) base64_39 &&
      basicTree 64 39 base64_39) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 39 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_39 : Prepared 64 39 := Or.inr ⟨base64_39,init64_39⟩
def base64_40 : Nat := baseWord 64 40
theorem init64_40 : initialOK (boxAt 64 40) (cachedGrid 64 40) base64_40 = true ∧
    basicTree 64 40 base64_40 = true := by
  have h : (initialOK (boxAt 64 40) (cachedGrid 64 40) base64_40 &&
      basicTree 64 40 base64_40) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 40 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_40 : Prepared 64 40 := Or.inr ⟨base64_40,init64_40⟩
def base64_41 : Nat := baseWord 64 41
theorem init64_41 : initialOK (boxAt 64 41) (cachedGrid 64 41) base64_41 = true ∧
    basicTree 64 41 base64_41 = true := by
  have h : (initialOK (boxAt 64 41) (cachedGrid 64 41) base64_41 &&
      basicTree 64 41 base64_41) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 41 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_41 : Prepared 64 41 := Or.inr ⟨base64_41,init64_41⟩
def base64_42 : Nat := baseWord 64 42
theorem init64_42 : initialOK (boxAt 64 42) (cachedGrid 64 42) base64_42 = true ∧
    basicTree 64 42 base64_42 = true := by
  have h : (initialOK (boxAt 64 42) (cachedGrid 64 42) base64_42 &&
      basicTree 64 42 base64_42) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 42 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_42 : Prepared 64 42 := Or.inr ⟨base64_42,init64_42⟩
def base64_43 : Nat := baseWord 64 43
theorem init64_43 : initialOK (boxAt 64 43) (cachedGrid 64 43) base64_43 = true ∧
    basicTree 64 43 base64_43 = true := by
  have h : (initialOK (boxAt 64 43) (cachedGrid 64 43) base64_43 &&
      basicTree 64 43 base64_43) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 43 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_43 : Prepared 64 43 := Or.inr ⟨base64_43,init64_43⟩
def base64_44 : Nat := baseWord 64 44
theorem init64_44 : initialOK (boxAt 64 44) (cachedGrid 64 44) base64_44 = true ∧
    basicTree 64 44 base64_44 = true := by
  have h : (initialOK (boxAt 64 44) (cachedGrid 64 44) base64_44 &&
      basicTree 64 44 base64_44) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 44 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_44 : Prepared 64 44 := Or.inr ⟨base64_44,init64_44⟩
def base64_45 : Nat := baseWord 64 45
theorem init64_45 : initialOK (boxAt 64 45) (cachedGrid 64 45) base64_45 = true ∧
    basicTree 64 45 base64_45 = true := by
  have h : (initialOK (boxAt 64 45) (cachedGrid 64 45) base64_45 &&
      basicTree 64 45 base64_45) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 45 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_45 : Prepared 64 45 := Or.inr ⟨base64_45,init64_45⟩
def base64_46 : Nat := baseWord 64 46
theorem init64_46 : initialOK (boxAt 64 46) (cachedGrid 64 46) base64_46 = true ∧
    basicTree 64 46 base64_46 = true := by
  have h : (initialOK (boxAt 64 46) (cachedGrid 64 46) base64_46 &&
      basicTree 64 46 base64_46) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 46 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_46 : Prepared 64 46 := Or.inr ⟨base64_46,init64_46⟩
def base64_47 : Nat := baseWord 64 47
theorem init64_47 : initialOK (boxAt 64 47) (cachedGrid 64 47) base64_47 = true ∧
    basicTree 64 47 base64_47 = true := by
  have h : (initialOK (boxAt 64 47) (cachedGrid 64 47) base64_47 &&
      basicTree 64 47 base64_47) = true := by
    rw [basicTree, treeAt_row 64 (by decide) 47 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep64_47 : Prepared 64 47 := Or.inr ⟨base64_47,init64_47⟩

end Stage8Universal.D512
