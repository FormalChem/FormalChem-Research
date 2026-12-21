import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base37_192 : Nat := baseWord 37 192
theorem init37_192 : initialOK (boxAt 37 192) (cachedGrid 37 192) base37_192 = true ∧
    basicTree 37 192 base37_192 = true := by
  have h : (initialOK (boxAt 37 192) (cachedGrid 37 192) base37_192 &&
      basicTree 37 192 base37_192) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_192 : Prepared 37 192 := Or.inr ⟨base37_192,init37_192⟩
def base37_193 : Nat := baseWord 37 193
theorem init37_193 : initialOK (boxAt 37 193) (cachedGrid 37 193) base37_193 = true ∧
    basicTree 37 193 base37_193 = true := by
  have h : (initialOK (boxAt 37 193) (cachedGrid 37 193) base37_193 &&
      basicTree 37 193 base37_193) = true := by
    rw [basicTree, treeAt_row 37 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep37_193 : Prepared 37 193 := Or.inr ⟨base37_193,init37_193⟩

end Stage8Universal.D512
