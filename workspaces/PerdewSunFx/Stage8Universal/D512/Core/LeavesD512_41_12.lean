import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base41_192 : Nat := baseWord 41 192
theorem init41_192 : initialOK (boxAt 41 192) (cachedGrid 41 192) base41_192 = true ∧
    basicTree 41 192 base41_192 = true := by
  have h : (initialOK (boxAt 41 192) (cachedGrid 41 192) base41_192 &&
      basicTree 41 192 base41_192) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_192 : Prepared 41 192 := Or.inr ⟨base41_192,init41_192⟩
def base41_193 : Nat := baseWord 41 193
theorem init41_193 : initialOK (boxAt 41 193) (cachedGrid 41 193) base41_193 = true ∧
    basicTree 41 193 base41_193 = true := by
  have h : (initialOK (boxAt 41 193) (cachedGrid 41 193) base41_193 &&
      basicTree 41 193 base41_193) = true := by
    rw [basicTree, treeAt_row 41 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep41_193 : Prepared 41 193 := Or.inr ⟨base41_193,init41_193⟩

end Stage8Universal.D512
