import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base1_192 : Nat := baseWord 1 192
theorem init1_192 : initialOK (boxAt 1 192) (cachedGrid 1 192) base1_192 = true ∧
    basicTree 1 192 base1_192 = true := by
  have h : (initialOK (boxAt 1 192) (cachedGrid 1 192) base1_192 &&
      basicTree 1 192 base1_192) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_192 : Prepared 1 192 := Or.inr ⟨base1_192,init1_192⟩
def base1_193 : Nat := baseWord 1 193
theorem init1_193 : initialOK (boxAt 1 193) (cachedGrid 1 193) base1_193 = true ∧
    basicTree 1 193 base1_193 = true := by
  have h : (initialOK (boxAt 1 193) (cachedGrid 1 193) base1_193 &&
      basicTree 1 193 base1_193) = true := by
    rw [basicTree, treeAt_row 1 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep1_193 : Prepared 1 193 := Or.inr ⟨base1_193,init1_193⟩

end Stage8Universal.D512
