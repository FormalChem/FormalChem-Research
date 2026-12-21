import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base11_192 : Nat := baseWord 11 192
theorem init11_192 : initialOK (boxAt 11 192) (cachedGrid 11 192) base11_192 = true ∧
    basicTree 11 192 base11_192 = true := by
  have h : (initialOK (boxAt 11 192) (cachedGrid 11 192) base11_192 &&
      basicTree 11 192 base11_192) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_192 : Prepared 11 192 := Or.inr ⟨base11_192,init11_192⟩
def base11_193 : Nat := baseWord 11 193
theorem init11_193 : initialOK (boxAt 11 193) (cachedGrid 11 193) base11_193 = true ∧
    basicTree 11 193 base11_193 = true := by
  have h : (initialOK (boxAt 11 193) (cachedGrid 11 193) base11_193 &&
      basicTree 11 193 base11_193) = true := by
    rw [basicTree, treeAt_row 11 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep11_193 : Prepared 11 193 := Or.inr ⟨base11_193,init11_193⟩

end Stage8Universal.D512
