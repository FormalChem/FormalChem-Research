import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base27_192 : Nat := baseWord 27 192
theorem init27_192 : initialOK (boxAt 27 192) (cachedGrid 27 192) base27_192 = true ∧
    basicTree 27 192 base27_192 = true := by
  have h : (initialOK (boxAt 27 192) (cachedGrid 27 192) base27_192 &&
      basicTree 27 192 base27_192) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_192 : Prepared 27 192 := Or.inr ⟨base27_192,init27_192⟩
def base27_193 : Nat := baseWord 27 193
theorem init27_193 : initialOK (boxAt 27 193) (cachedGrid 27 193) base27_193 = true ∧
    basicTree 27 193 base27_193 = true := by
  have h : (initialOK (boxAt 27 193) (cachedGrid 27 193) base27_193 &&
      basicTree 27 193 base27_193) = true := by
    rw [basicTree, treeAt_row 27 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep27_193 : Prepared 27 193 := Or.inr ⟨base27_193,init27_193⟩

end Stage8Universal.D512
