import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base31_192 : Nat := baseWord 31 192
theorem init31_192 : initialOK (boxAt 31 192) (cachedGrid 31 192) base31_192 = true ∧
    basicTree 31 192 base31_192 = true := by
  have h : (initialOK (boxAt 31 192) (cachedGrid 31 192) base31_192 &&
      basicTree 31 192 base31_192) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_192 : Prepared 31 192 := Or.inr ⟨base31_192,init31_192⟩
def base31_193 : Nat := baseWord 31 193
theorem init31_193 : initialOK (boxAt 31 193) (cachedGrid 31 193) base31_193 = true ∧
    basicTree 31 193 base31_193 = true := by
  have h : (initialOK (boxAt 31 193) (cachedGrid 31 193) base31_193 &&
      basicTree 31 193 base31_193) = true := by
    rw [basicTree, treeAt_row 31 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep31_193 : Prepared 31 193 := Or.inr ⟨base31_193,init31_193⟩

end Stage8Universal.D512
