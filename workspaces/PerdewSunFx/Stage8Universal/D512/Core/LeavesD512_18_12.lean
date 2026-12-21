import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base18_192 : Nat := baseWord 18 192
theorem init18_192 : initialOK (boxAt 18 192) (cachedGrid 18 192) base18_192 = true ∧
    basicTree 18 192 base18_192 = true := by
  have h : (initialOK (boxAt 18 192) (cachedGrid 18 192) base18_192 &&
      basicTree 18 192 base18_192) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_192 : Prepared 18 192 := Or.inr ⟨base18_192,init18_192⟩
def base18_193 : Nat := baseWord 18 193
theorem init18_193 : initialOK (boxAt 18 193) (cachedGrid 18 193) base18_193 = true ∧
    basicTree 18 193 base18_193 = true := by
  have h : (initialOK (boxAt 18 193) (cachedGrid 18 193) base18_193 &&
      basicTree 18 193 base18_193) = true := by
    rw [basicTree, treeAt_row 18 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep18_193 : Prepared 18 193 := Or.inr ⟨base18_193,init18_193⟩

end Stage8Universal.D512
