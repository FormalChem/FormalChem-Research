import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base39_192 : Nat := baseWord 39 192
theorem init39_192 : initialOK (boxAt 39 192) (cachedGrid 39 192) base39_192 = true ∧
    basicTree 39 192 base39_192 = true := by
  have h : (initialOK (boxAt 39 192) (cachedGrid 39 192) base39_192 &&
      basicTree 39 192 base39_192) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_192 : Prepared 39 192 := Or.inr ⟨base39_192,init39_192⟩
def base39_193 : Nat := baseWord 39 193
theorem init39_193 : initialOK (boxAt 39 193) (cachedGrid 39 193) base39_193 = true ∧
    basicTree 39 193 base39_193 = true := by
  have h : (initialOK (boxAt 39 193) (cachedGrid 39 193) base39_193 &&
      basicTree 39 193 base39_193) = true := by
    rw [basicTree, treeAt_row 39 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep39_193 : Prepared 39 193 := Or.inr ⟨base39_193,init39_193⟩

end Stage8Universal.D512
