import BoxRoundColumns
import BoxJetInputRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_horner_join (b : ℤ) (f : ℕ → ℤ) (start size : ℕ) (p z : ℤ)
    (hp : boxHorner b start f=p) (hz : boxHornerPiece b start size f=z) :
    boxHorner b (start+size) f=p+b^start*z := by
  rw [←hp,←hz]
  simp only [boxHornerPiece,box_horner_sum,sum_range_add,mul_sum,pow_add]
  congr 1
  apply sum_congr rfl;intro i _
  ring

end RefinedBMV.AllNCubic.Interior
