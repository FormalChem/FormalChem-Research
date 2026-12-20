import Stage7CClosure.PhaseMassTable
import Stage7CClosure.PhaseDecay
import Stage7CClosure.TailBounds

noncomputable section
namespace Stage7C.Phase.Mass
open PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem factor_up {ι : Type} (ix : ι → ℕ) (b : Block)
    (hp : 0 < (inverse b.freq).lo) :
    Up (s6ModeInflation (decode ix b).mode) (factor b.freq) := by
  let x := (b.freq:ℝ)/8 * (Real.pi/6)
  have hw := rat_has b.freq (by decide : 0 < 8)
  have hv := circle_has.down (by decide : 0 < 6)
  rw [Int.cast_natCast,Nat.cast_ofNat] at hw
  rw [Nat.cast_ofNat] at hv
  have h : Has (inverse b.freq) (Real.exp (-x)) := exp_has (hw.mul hv) (by unfold x; positivity)
  have hh := one_has.div h hp
  rw [Real.exp_neg,one_div,inv_inv] at hh
  change Up (Real.exp (|((b.freq:ℝ)/8)| * (Real.pi/6))) _
  rw [abs_of_nonneg (by positivity)]
  refine ⟨(Real.exp_pos _).le,(hh.toNat (Real.exp_pos _).le).2.trans_eq ?_⟩
  simp only [Phase.val,Phase.unit,Dyad.val,D,factor,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem gram_up {ι : Type} [Fintype ι] {bs : List Block} {n : ℕ} (ix : ι → ℕ)
    (hp : pos bs = true) (h : rootsOK n bs = true) (i j : Option ι)
    (hi : slot ix i < n) (hj : slot ix j < n) :
    Up (∑ b : Fin bs.length, cBlockEnvWeight (decode ix (block bs b.val)) i j)
      (gram bs (slot ix i) (slot ix j)) := by
  unfold gram
  apply Up.sum
  intro b
  let B := block bs b.val
  have hb := List.all_eq_true.mp h B (block_in bs b)
  apply (factor_up ix B (of_decide_eq_true (each_lt hp b.isLt))).mul
  change Up (∑ l : Fin B.rows.length,
    ‖(decode ix B).coeff l i‖ * ‖(decode ix B).coeff l j‖) _
  apply Up.sum
  intro l
  let r := row B l.val
  have hr := List.all_eq_true.mp hb r (row_in B l)
  have hh (u : Option ι) (hu : slot ix u < n) :
      Up ‖(decode ix B).coeff l u‖ (mag r (slot ix u)) := by
    have he : (decode ix B).coeff l u = r.coord (slot ix u) := by cases u <;> rfl
    rw [he]
    exact mag_up hr hu
  exact (hh i hi).mul (hh j hj)

def electric (i j : Option EI) := ∑ b, cBlockEnvWeight (certificate.E b) i j
def screenedWeight (i j : Option (Fin 14)) := ∑ b, cBlockEnvWeight (certificate.Y b) i j

theorem electric_up (i j : Option EI) :
    Up (electric i j) (gram blocksE (slot eIndex i) (slot eIndex j)) :=
  gram_up eIndex posE rootsE i j (e_slot i) (e_slot j)

theorem screened_up (i j : Option (Fin 14)) :
    Up (screenedWeight i j) (gy (slot Fin.val i) (slot Fin.val j)) :=
  (gram_up Fin.val posY rootsY i j (y_slot i) (y_slot j)).weaken
    (of_decide_eq_true (each_lt (each_lt screened (y_slot i)) (y_slot j)))

def single (i : Fin 8) :=
  ∑ k : Fin 7, electric (some (i,k)) none * s6PolyBound k.val

def pair (i j : Fin 8) := ∑ k : Fin 7, ∑ l : Fin 7,
  electric (some (i,k)) (some (j,l)) * s6PolyBound (k.val+l.val)

theorem single_up (i : Fin 8) : Up (single i) (ec i.val) := by
  apply Up.weaken _ (of_decide_eq_true (each_lt columns i.isLt))
  unfold single contact
  apply Up.sum
  intro k
  exact (electric_up (some (i,k)) none).mul (poly_up (by omega : k.val ≤ 12))

theorem pair_up (i j : Fin 8) : Up (pair i j) (ep i.val j.val) := by
  apply Up.weaken _ (of_decide_eq_true (each_lt (each_lt pairs i.isLt) j.isLt))
  unfold pair terms
  apply Up.sum
  intro k
  apply Up.sum
  intro l
  exact (electric_up (some (i,k)) (some (j,l))).mul (poly_up (by omega : k.val+l.val ≤ 12))

end Stage7C.Phase.Mass
