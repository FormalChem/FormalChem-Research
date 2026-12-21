import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base35_192 : Nat := baseWord 35 192
theorem init35_192 : initialOK (boxAt 35 192) (cachedGrid 35 192) base35_192 = true ∧
    basicTree 35 192 base35_192 = true := by
  have h : (initialOK (boxAt 35 192) (cachedGrid 35 192) base35_192 &&
      basicTree 35 192 base35_192) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_192 : Prepared 35 192 := Or.inr ⟨base35_192,init35_192⟩
def base35_193 : Nat := baseWord 35 193
theorem init35_193 : initialOK (boxAt 35 193) (cachedGrid 35 193) base35_193 = true ∧
    basicTree 35 193 base35_193 = true := by
  have h : (initialOK (boxAt 35 193) (cachedGrid 35 193) base35_193 &&
      basicTree 35 193 base35_193) = true := by
    rw [basicTree, treeAt_row 35 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep35_193 : Prepared 35 193 := Or.inr ⟨base35_193,init35_193⟩

end Stage8Universal.D512
