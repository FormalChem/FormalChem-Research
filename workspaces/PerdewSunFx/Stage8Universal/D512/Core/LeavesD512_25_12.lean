import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base25_192 : Nat := baseWord 25 192
theorem init25_192 : initialOK (boxAt 25 192) (cachedGrid 25 192) base25_192 = true ∧
    basicTree 25 192 base25_192 = true := by
  have h : (initialOK (boxAt 25 192) (cachedGrid 25 192) base25_192 &&
      basicTree 25 192 base25_192) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_192 : Prepared 25 192 := Or.inr ⟨base25_192,init25_192⟩
def base25_193 : Nat := baseWord 25 193
theorem init25_193 : initialOK (boxAt 25 193) (cachedGrid 25 193) base25_193 = true ∧
    basicTree 25 193 base25_193 = true := by
  have h : (initialOK (boxAt 25 193) (cachedGrid 25 193) base25_193 &&
      basicTree 25 193 base25_193) = true := by
    rw [basicTree, treeAt_row 25 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep25_193 : Prepared 25 193 := Or.inr ⟨base25_193,init25_193⟩

end Stage8Universal.D512
