import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base40_192 : Nat := baseWord 40 192
theorem init40_192 : initialOK (boxAt 40 192) (cachedGrid 40 192) base40_192 = true ∧
    basicTree 40 192 base40_192 = true := by
  have h : (initialOK (boxAt 40 192) (cachedGrid 40 192) base40_192 &&
      basicTree 40 192 base40_192) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_192 : Prepared 40 192 := Or.inr ⟨base40_192,init40_192⟩
def base40_193 : Nat := baseWord 40 193
theorem init40_193 : initialOK (boxAt 40 193) (cachedGrid 40 193) base40_193 = true ∧
    basicTree 40 193 base40_193 = true := by
  have h : (initialOK (boxAt 40 193) (cachedGrid 40 193) base40_193 &&
      basicTree 40 193 base40_193) = true := by
    rw [basicTree, treeAt_row 40 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep40_193 : Prepared 40 193 := Or.inr ⟨base40_193,init40_193⟩

end Stage8Universal.D512
