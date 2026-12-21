import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base17_192 : Nat := baseWord 17 192
theorem init17_192 : initialOK (boxAt 17 192) (cachedGrid 17 192) base17_192 = true ∧
    basicTree 17 192 base17_192 = true := by
  have h : (initialOK (boxAt 17 192) (cachedGrid 17 192) base17_192 &&
      basicTree 17 192 base17_192) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_192 : Prepared 17 192 := Or.inr ⟨base17_192,init17_192⟩
def base17_193 : Nat := baseWord 17 193
theorem init17_193 : initialOK (boxAt 17 193) (cachedGrid 17 193) base17_193 = true ∧
    basicTree 17 193 base17_193 = true := by
  have h : (initialOK (boxAt 17 193) (cachedGrid 17 193) base17_193 &&
      basicTree 17 193 base17_193) = true := by
    rw [basicTree, treeAt_row 17 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep17_193 : Prepared 17 193 := Or.inr ⟨base17_193,init17_193⟩

end Stage8Universal.D512
