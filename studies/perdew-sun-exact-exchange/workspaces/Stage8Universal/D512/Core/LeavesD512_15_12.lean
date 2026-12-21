import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base15_192 : Nat := baseWord 15 192
theorem init15_192 : initialOK (boxAt 15 192) (cachedGrid 15 192) base15_192 = true ∧
    basicTree 15 192 base15_192 = true := by
  have h : (initialOK (boxAt 15 192) (cachedGrid 15 192) base15_192 &&
      basicTree 15 192 base15_192) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_192 : Prepared 15 192 := Or.inr ⟨base15_192,init15_192⟩
def base15_193 : Nat := baseWord 15 193
theorem init15_193 : initialOK (boxAt 15 193) (cachedGrid 15 193) base15_193 = true ∧
    basicTree 15 193 base15_193 = true := by
  have h : (initialOK (boxAt 15 193) (cachedGrid 15 193) base15_193 &&
      basicTree 15 193 base15_193) = true := by
    rw [basicTree, treeAt_row 15 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep15_193 : Prepared 15 193 := Or.inr ⟨base15_193,init15_193⟩

end Stage8Universal.D512
