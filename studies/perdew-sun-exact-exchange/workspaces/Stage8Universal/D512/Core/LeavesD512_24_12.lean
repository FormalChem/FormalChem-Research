import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base24_192 : Nat := baseWord 24 192
theorem init24_192 : initialOK (boxAt 24 192) (cachedGrid 24 192) base24_192 = true ∧
    basicTree 24 192 base24_192 = true := by
  have h : (initialOK (boxAt 24 192) (cachedGrid 24 192) base24_192 &&
      basicTree 24 192 base24_192) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_192 : Prepared 24 192 := Or.inr ⟨base24_192,init24_192⟩
def base24_193 : Nat := baseWord 24 193
theorem init24_193 : initialOK (boxAt 24 193) (cachedGrid 24 193) base24_193 = true ∧
    basicTree 24 193 base24_193 = true := by
  have h : (initialOK (boxAt 24 193) (cachedGrid 24 193) base24_193 &&
      basicTree 24 193 base24_193) = true := by
    rw [basicTree, treeAt_row 24 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep24_193 : Prepared 24 193 := Or.inr ⟨base24_193,init24_193⟩

end Stage8Universal.D512
