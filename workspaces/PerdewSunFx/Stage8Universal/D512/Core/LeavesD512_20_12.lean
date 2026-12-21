import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base20_192 : Nat := baseWord 20 192
theorem init20_192 : initialOK (boxAt 20 192) (cachedGrid 20 192) base20_192 = true ∧
    basicTree 20 192 base20_192 = true := by
  have h : (initialOK (boxAt 20 192) (cachedGrid 20 192) base20_192 &&
      basicTree 20 192 base20_192) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_192 : Prepared 20 192 := Or.inr ⟨base20_192,init20_192⟩
def base20_193 : Nat := baseWord 20 193
theorem init20_193 : initialOK (boxAt 20 193) (cachedGrid 20 193) base20_193 = true ∧
    basicTree 20 193 base20_193 = true := by
  have h : (initialOK (boxAt 20 193) (cachedGrid 20 193) base20_193 &&
      basicTree 20 193 base20_193) = true := by
    rw [basicTree, treeAt_row 20 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep20_193 : Prepared 20 193 := Or.inr ⟨base20_193,init20_193⟩

end Stage8Universal.D512
