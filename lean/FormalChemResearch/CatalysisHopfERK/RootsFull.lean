module

public import FormalChemResearch.CatalysisHopfERK.LiftFull

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace FullWitness

def lo : Fin 5 → ℝ := ![20481651103/200000000000, 31/100, 399706612421/500000000000, 13/5, 409000548761/100000000000]
def hi : Fin 5 → ℝ := ![25602063879/250000000000, 8/25, 799413224843/1000000000000, 27/10, 4090005487611/1000000000000]

theorem isolated (i : Fin 5) : ∃ u ∈ Set.Ioo (lo i) (hi i), poly u = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  have hle : lo i ≤ hi i := by fin_cases i <;> norm_num [lo, hi]
  have hs : (poly (lo i) < 0 ∧ 0 < poly (hi i)) ∨ (poly (hi i) < 0 ∧ 0 < poly (lo i)) := by
    fin_cases i <;> norm_num [lo, hi, poly]
  rcases hs with h | h
  · exact intermediate_value_Ioo hle hc.continuousOn h
  · exact intermediate_value_Ioo' hle hc.continuousOn h

theorem physical {i : Fin 5} {u : ℝ} (h : u ∈ Set.Ioo (lo i) (hi i)) (hp : poly u = 0) :
    erkFullNet.IsPosEquilibrium rates (point u) ∧ totals (point u) = (107/25, 37/10, 1) ∧
      point u 1 / point u 2 = u := by
  obtain ⟨hl,hh⟩ := h
  have hu : 0 < u := lt_trans (by fin_cases i <;> norm_num [lo] : 0 < lo i) hl

  have ranges : u < 3 ∨ 4 < u := by
    fin_cases i <;> norm_num [lo, hi] at hl hh <;> first | left; linarith | right; linarith
  rcases ranges with h | h
  · have hp' : 10*u - 37 < 0 := by linarith
    have hq : 7160*u^2 - 24859*u - 5727 < 0 := by nlinarith
    have hr : 200*u^3 + 399*u^2 - 4042*u - 606 < 0 := by
      nlinarith [mul_lt_mul_of_pos_right h (pow_pos hu 2)]
    have he : 0 < enzyme u := div_pos_of_neg_of_neg hq hr
    exact ⟨⟨point_pos hu (div_pos_of_neg_of_neg hp' hq) he (div_pos_of_neg_of_neg hp' hr),
      balance hu hq.ne hr.ne⟩, conserved hu hq.ne hr.ne hp, recover he⟩
  · have hp' : 0 < 10*u - 37 := by linarith
    have hq : 0 < 7160*u^2 - 24859*u - 5727 := by nlinarith
    have hr : 0 < 200*u^3 + 399*u^2 - 4042*u - 606 := by
      nlinarith [mul_lt_mul_of_pos_right h (pow_pos hu 2)]
    have he : 0 < enzyme u := div_pos hq hr
    exact ⟨⟨point_pos hu (div_pos hp' hq) he (div_pos hp' hr), balance hu hq.ne' hr.ne'⟩,
      conserved hu hq.ne' hr.ne' hp, recover he⟩

theorem separated {i j : Fin 5} (h : i < j) : hi i < lo j := by
  fin_cases i <;> fin_cases j <;> norm_num [lo, hi] at *

end FullWitness

open FullWitness in
theorem erkFull_five_posEquilibria :
    ∃ (k : Rates (Fin 18)) (c : State) (x : Fin 5 → State),
      PosRates k ∧ IsPos c ∧ totals c = (107/25, 37/10, 1) ∧ Function.Injective x ∧
      ∀ i, erkFullNet.PosCompatClass c (x i) ∧ erkFullNet.IsPosEquilibrium k (x i) := by
  choose u hu hp using isolated
  have facts := fun i => physical (hu i) (hp i)
  have mono : StrictMono u := fun i j hij =>
    (hu i).2.trans ((separated hij).trans (hu j).1)
  refine ⟨rates, point (u 0), point ∘ u, rates_pos, (facts 0).1.1, (facts 0).2.1, ?_, ?_⟩
  · intro i j hij
    apply mono.injective
    rw [← (facts i).2.2, ← (facts j).2.2]
    change point (u i) = point (u j) at hij
    rw [hij]
  · intro i
    exact ⟨⟨(facts i).1.1, compatFull _ _ ((facts i).2.1.trans (facts 0).2.1.symm)⟩,
      (facts i).1⟩

end CatalysisHopfERK.ERK
