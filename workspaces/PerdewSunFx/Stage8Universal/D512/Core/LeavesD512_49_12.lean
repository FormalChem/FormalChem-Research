import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base49_192 : Nat := baseWord 49 192
theorem init49_192 : initialOK (boxAt 49 192) (cachedGrid 49 192) base49_192 = true ∧
    basicTree 49 192 base49_192 = true := by
  have h : (initialOK (boxAt 49 192) (cachedGrid 49 192) base49_192 &&
      basicTree 49 192 base49_192) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_192 : Prepared 49 192 := Or.inr ⟨base49_192,init49_192⟩
def base49_193 : Nat := baseWord 49 193
theorem init49_193 : initialOK (boxAt 49 193) (cachedGrid 49 193) base49_193 = true ∧
    basicTree 49 193 base49_193 = true := by
  have h : (initialOK (boxAt 49 193) (cachedGrid 49 193) base49_193 &&
      basicTree 49 193 base49_193) = true := by
    rw [basicTree, treeAt_row 49 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep49_193 : Prepared 49 193 := Or.inr ⟨base49_193,init49_193⟩

end Stage8Universal.D512
