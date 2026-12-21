import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base23_192 : Nat := baseWord 23 192
theorem init23_192 : initialOK (boxAt 23 192) (cachedGrid 23 192) base23_192 = true ∧
    basicTree 23 192 base23_192 = true := by
  have h : (initialOK (boxAt 23 192) (cachedGrid 23 192) base23_192 &&
      basicTree 23 192 base23_192) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_192 : Prepared 23 192 := Or.inr ⟨base23_192,init23_192⟩
def base23_193 : Nat := baseWord 23 193
theorem init23_193 : initialOK (boxAt 23 193) (cachedGrid 23 193) base23_193 = true ∧
    basicTree 23 193 base23_193 = true := by
  have h : (initialOK (boxAt 23 193) (cachedGrid 23 193) base23_193 &&
      basicTree 23 193 base23_193) = true := by
    rw [basicTree, treeAt_row 23 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep23_193 : Prepared 23 193 := Or.inr ⟨base23_193,init23_193⟩

end Stage8Universal.D512
