module

public import FormalChemResearch.CatalysisHopfERK.LiftKonZero

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace KonZeroWitness

def lo : Fin 3 → ℝ := ![694630377/25000000000, 1/5, 272017514341/500000000000]
def hi : Fin 3 → ℝ := ![27785215081/1000000000000, 21/100, 544035028683/1000000000000]

theorem isolated (i : Fin 3) : ∃ u ∈ Set.Ioo (lo i) (hi i), poly u = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  have hle : lo i ≤ hi i := by fin_cases i <;> norm_num [lo, hi]
  have hs : (poly (lo i) < 0 ∧ 0 < poly (hi i)) ∨ (poly (hi i) < 0 ∧ 0 < poly (lo i)) := by
    fin_cases i <;> norm_num [lo, hi, poly]
  rcases hs with h | h
  · exact intermediate_value_Ioo hle hc.continuousOn h
  · exact intermediate_value_Ioo' hle hc.continuousOn h

theorem physical {i : Fin 3} {u : ℝ} (h : u ∈ Set.Ioo (lo i) (hi i)) (hp : poly u = 0) :
    erkKonZeroNet.IsPosEquilibrium rates (point u) ∧ totals (point u) = (5, 7/5, 1) ∧
      point u 1 / point u 2 = u := by
  obtain ⟨hl,hh⟩ := h
  have hu : 0 < u := lt_trans (by fin_cases i <;> norm_num [lo] : 0 < lo i) hl

  have h1 : u < 1 := hh.trans (by fin_cases i <;> norm_num [hi])
  have ht : 0 < 7 - 5*u := by linarith
  have hq : 0 < 4*u + 73 := by positivity
  have hr : 0 < 2-u := by linarith
  have he : 0 < enzyme u := div_pos hq hr
  exact ⟨⟨point_pos hu (div_pos ht hq) he (div_pos ht hr), balance hu hr.ne'⟩,
    conserved hu hr.ne' hp, recover hu he⟩

theorem separated {i j : Fin 3} (h : i < j) : hi i < lo j := by
  fin_cases i <;> fin_cases j <;> norm_num [lo, hi] at *

end KonZeroWitness

open KonZeroWitness in
theorem erkKonZero_three_posEquilibria :
    ∃ (k : Rates (Fin 17)) (c : State) (x : Fin 3 → State),
      PosRates k ∧ IsPos c ∧ totals c = (5, 7/5, 1) ∧ Function.Injective x ∧
      ∀ i, erkKonZeroNet.PosCompatClass c (x i) ∧ erkKonZeroNet.IsPosEquilibrium k (x i) := by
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
    exact ⟨⟨(facts i).1.1, compatKonZero _ _ ((facts i).2.1.trans (facts 0).2.1.symm)⟩,
      (facts i).1⟩

end CatalysisHopfERK.ERK
