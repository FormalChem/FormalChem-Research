import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base14_192 : Nat := baseWord 14 192
theorem init14_192 : initialOK (boxAt 14 192) (cachedGrid 14 192) base14_192 = true ∧
    basicTree 14 192 base14_192 = true := by
  have h : (initialOK (boxAt 14 192) (cachedGrid 14 192) base14_192 &&
      basicTree 14 192 base14_192) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_192 : Prepared 14 192 := Or.inr ⟨base14_192,init14_192⟩
def base14_193 : Nat := baseWord 14 193
theorem init14_193 : initialOK (boxAt 14 193) (cachedGrid 14 193) base14_193 = true ∧
    basicTree 14 193 base14_193 = true := by
  have h : (initialOK (boxAt 14 193) (cachedGrid 14 193) base14_193 &&
      basicTree 14 193 base14_193) = true := by
    rw [basicTree, treeAt_row 14 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep14_193 : Prepared 14 193 := Or.inr ⟨base14_193,init14_193⟩

end Stage8Universal.D512
