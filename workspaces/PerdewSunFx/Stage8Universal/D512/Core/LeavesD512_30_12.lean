import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base30_192 : Nat := baseWord 30 192
theorem init30_192 : initialOK (boxAt 30 192) (cachedGrid 30 192) base30_192 = true ∧
    basicTree 30 192 base30_192 = true := by
  have h : (initialOK (boxAt 30 192) (cachedGrid 30 192) base30_192 &&
      basicTree 30 192 base30_192) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_192 : Prepared 30 192 := Or.inr ⟨base30_192,init30_192⟩
def base30_193 : Nat := baseWord 30 193
theorem init30_193 : initialOK (boxAt 30 193) (cachedGrid 30 193) base30_193 = true ∧
    basicTree 30 193 base30_193 = true := by
  have h : (initialOK (boxAt 30 193) (cachedGrid 30 193) base30_193 &&
      basicTree 30 193 base30_193) = true := by
    rw [basicTree, treeAt_row 30 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep30_193 : Prepared 30 193 := Or.inr ⟨base30_193,init30_193⟩

end Stage8Universal.D512
