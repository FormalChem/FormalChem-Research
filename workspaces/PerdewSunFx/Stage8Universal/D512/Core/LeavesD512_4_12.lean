import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base4_192 : Nat := baseWord 4 192
theorem init4_192 : initialOK (boxAt 4 192) (cachedGrid 4 192) base4_192 = true ∧
    basicTree 4 192 base4_192 = true := by
  have h : (initialOK (boxAt 4 192) (cachedGrid 4 192) base4_192 &&
      basicTree 4 192 base4_192) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_192 : Prepared 4 192 := Or.inr ⟨base4_192,init4_192⟩
def base4_193 : Nat := baseWord 4 193
theorem init4_193 : initialOK (boxAt 4 193) (cachedGrid 4 193) base4_193 = true ∧
    basicTree 4 193 base4_193 = true := by
  have h : (initialOK (boxAt 4 193) (cachedGrid 4 193) base4_193 &&
      basicTree 4 193 base4_193) = true := by
    rw [basicTree, treeAt_row 4 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep4_193 : Prepared 4 193 := Or.inr ⟨base4_193,init4_193⟩

end Stage8Universal.D512
