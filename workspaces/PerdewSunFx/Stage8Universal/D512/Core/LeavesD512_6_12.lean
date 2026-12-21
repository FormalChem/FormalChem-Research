import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base6_192 : Nat := baseWord 6 192
theorem init6_192 : initialOK (boxAt 6 192) (cachedGrid 6 192) base6_192 = true ∧
    basicTree 6 192 base6_192 = true := by
  have h : (initialOK (boxAt 6 192) (cachedGrid 6 192) base6_192 &&
      basicTree 6 192 base6_192) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_192 : Prepared 6 192 := Or.inr ⟨base6_192,init6_192⟩
def base6_193 : Nat := baseWord 6 193
theorem init6_193 : initialOK (boxAt 6 193) (cachedGrid 6 193) base6_193 = true ∧
    basicTree 6 193 base6_193 = true := by
  have h : (initialOK (boxAt 6 193) (cachedGrid 6 193) base6_193 &&
      basicTree 6 193 base6_193) = true := by
    rw [basicTree, treeAt_row 6 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep6_193 : Prepared 6 193 := Or.inr ⟨base6_193,init6_193⟩

end Stage8Universal.D512
