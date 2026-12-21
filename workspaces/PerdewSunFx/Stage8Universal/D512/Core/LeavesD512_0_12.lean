import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base0_192 : Nat := baseWord 0 192
theorem init0_192 : initialOK (boxAt 0 192) (cachedGrid 0 192) base0_192 = true ∧
    basicTree 0 192 base0_192 = true := by
  have h : (initialOK (boxAt 0 192) (cachedGrid 0 192) base0_192 &&
      basicTree 0 192 base0_192) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_192 : Prepared 0 192 := Or.inr ⟨base0_192,init0_192⟩
def base0_193 : Nat := baseWord 0 193
theorem init0_193 : initialOK (boxAt 0 193) (cachedGrid 0 193) base0_193 = true ∧
    basicTree 0 193 base0_193 = true := by
  have h : (initialOK (boxAt 0 193) (cachedGrid 0 193) base0_193 &&
      basicTree 0 193 base0_193) = true := by
    rw [basicTree, treeAt_row 0 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep0_193 : Prepared 0 193 := Or.inr ⟨base0_193,init0_193⟩

end Stage8Universal.D512
