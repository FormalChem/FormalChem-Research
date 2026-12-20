import BoxAxisCache
import BoxFastAxisData

namespace RefinedBMV.AllNCubic.Interior

def boxFastAxisWitness (a : BoxQLabel) (kb k d : ℕ) (b v m : ℤ) : Prop :=
  2*boxFullAxisWord a.thirds (-1) kb k a.degree a.step < b ∧
    boxFastPrefixWord a.thirds b kb k a.degree a.step d = v ∧
    v%(b+1) = m

instance (a : BoxQLabel) (kb k d : ℕ) (b v m : ℤ) :
    Decidable (boxFastAxisWitness a kb k d b v m) := by unfold boxFastAxisWitness; infer_instance

end RefinedBMV.AllNCubic.Interior
