import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base19_192 : Nat := baseWord 19 192
theorem init19_192 : initialOK (boxAt 19 192) (cachedGrid 19 192) base19_192 = true ∧
    basicTree 19 192 base19_192 = true := by
  have h : (initialOK (boxAt 19 192) (cachedGrid 19 192) base19_192 &&
      basicTree 19 192 base19_192) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_192 : Prepared 19 192 := Or.inr ⟨base19_192,init19_192⟩
def base19_193 : Nat := baseWord 19 193
theorem init19_193 : initialOK (boxAt 19 193) (cachedGrid 19 193) base19_193 = true ∧
    basicTree 19 193 base19_193 = true := by
  have h : (initialOK (boxAt 19 193) (cachedGrid 19 193) base19_193 &&
      basicTree 19 193 base19_193) = true := by
    rw [basicTree, treeAt_row 19 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep19_193 : Prepared 19 193 := Or.inr ⟨base19_193,init19_193⟩

end Stage8Universal.D512
