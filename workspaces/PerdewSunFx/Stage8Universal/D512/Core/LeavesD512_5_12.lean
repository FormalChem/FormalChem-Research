import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base5_192 : Nat := baseWord 5 192
theorem init5_192 : initialOK (boxAt 5 192) (cachedGrid 5 192) base5_192 = true ∧
    basicTree 5 192 base5_192 = true := by
  have h : (initialOK (boxAt 5 192) (cachedGrid 5 192) base5_192 &&
      basicTree 5 192 base5_192) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_192 : Prepared 5 192 := Or.inr ⟨base5_192,init5_192⟩
def base5_193 : Nat := baseWord 5 193
theorem init5_193 : initialOK (boxAt 5 193) (cachedGrid 5 193) base5_193 = true ∧
    basicTree 5 193 base5_193 = true := by
  have h : (initialOK (boxAt 5 193) (cachedGrid 5 193) base5_193 &&
      basicTree 5 193 base5_193) = true := by
    rw [basicTree, treeAt_row 5 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep5_193 : Prepared 5 193 := Or.inr ⟨base5_193,init5_193⟩

end Stage8Universal.D512
