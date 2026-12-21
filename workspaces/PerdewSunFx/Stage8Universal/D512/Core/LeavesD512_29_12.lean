import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base29_192 : Nat := baseWord 29 192
theorem init29_192 : initialOK (boxAt 29 192) (cachedGrid 29 192) base29_192 = true ∧
    basicTree 29 192 base29_192 = true := by
  have h : (initialOK (boxAt 29 192) (cachedGrid 29 192) base29_192 &&
      basicTree 29 192 base29_192) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_192 : Prepared 29 192 := Or.inr ⟨base29_192,init29_192⟩
def base29_193 : Nat := baseWord 29 193
theorem init29_193 : initialOK (boxAt 29 193) (cachedGrid 29 193) base29_193 = true ∧
    basicTree 29 193 base29_193 = true := by
  have h : (initialOK (boxAt 29 193) (cachedGrid 29 193) base29_193 &&
      basicTree 29 193 base29_193) = true := by
    rw [basicTree, treeAt_row 29 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep29_193 : Prepared 29 193 := Or.inr ⟨base29_193,init29_193⟩

end Stage8Universal.D512
