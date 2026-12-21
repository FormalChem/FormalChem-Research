import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base16_192 : Nat := baseWord 16 192
theorem init16_192 : initialOK (boxAt 16 192) (cachedGrid 16 192) base16_192 = true ∧
    basicTree 16 192 base16_192 = true := by
  have h : (initialOK (boxAt 16 192) (cachedGrid 16 192) base16_192 &&
      basicTree 16 192 base16_192) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_192 : Prepared 16 192 := Or.inr ⟨base16_192,init16_192⟩
def base16_193 : Nat := baseWord 16 193
theorem init16_193 : initialOK (boxAt 16 193) (cachedGrid 16 193) base16_193 = true ∧
    basicTree 16 193 base16_193 = true := by
  have h : (initialOK (boxAt 16 193) (cachedGrid 16 193) base16_193 &&
      basicTree 16 193 base16_193) = true := by
    rw [basicTree, treeAt_row 16 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep16_193 : Prepared 16 193 := Or.inr ⟨base16_193,init16_193⟩

end Stage8Universal.D512
