import BoxNumericRows
import BoxTileEval
import BoxBlockData

namespace RefinedBMV.AllNCubic.Interior

def BoxSeedLayout.roundFits (c : BoxSeedLayout) (k : ℕ) : Prop :=
  ∀ l : Fin (c.qCap+1),
    c.sourceBase*((2^c.precision*c.betaCap^k*c.qCap^l.val:ℕ):ℤ) <
      ((1 <<< c.jetWidth:ℕ):ℤ)/2*(boxSeedDen c.betaCap c.qCap k l.val 0:ℤ)

instance (c : BoxSeedLayout) (k : ℕ) : Decidable (c.roundFits k) := by
  unfold BoxSeedLayout.roundFits; infer_instance

def boxRoundedNorm (w slots stride d l : ℕ) (word : ℤ) : ℤ :=
  let col := boxStageBlock w slots l stride d word
  ((List.range (d+1)).map fun j => |boxBlockDigit w j col|).sum

end RefinedBMV.AllNCubic.Interior
