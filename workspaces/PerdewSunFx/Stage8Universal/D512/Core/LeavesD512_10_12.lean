import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base10_192 : Nat := baseWord 10 192
theorem init10_192 : initialOK (boxAt 10 192) (cachedGrid 10 192) base10_192 = true ∧
    basicTree 10 192 base10_192 = true := by
  have h : (initialOK (boxAt 10 192) (cachedGrid 10 192) base10_192 &&
      basicTree 10 192 base10_192) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_192 : Prepared 10 192 := Or.inr ⟨base10_192,init10_192⟩
def base10_193 : Nat := baseWord 10 193
theorem init10_193 : initialOK (boxAt 10 193) (cachedGrid 10 193) base10_193 = true ∧
    basicTree 10 193 base10_193 = true := by
  have h : (initialOK (boxAt 10 193) (cachedGrid 10 193) base10_193 &&
      basicTree 10 193 base10_193) = true := by
    rw [basicTree, treeAt_row 10 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep10_193 : Prepared 10 193 := Or.inr ⟨base10_193,init10_193⟩

end Stage8Universal.D512
