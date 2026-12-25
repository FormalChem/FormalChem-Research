module

public import FormalChemResearch.CatalysisHopfERK.VelocityKonZero
public import FormalChemResearch.CatalysisHopfERK.CompatKonZero

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace KonZeroWitness

def rates : Rates (Fin 17) := ![510, 1, 50, 1, 2, 11/10, 1, 10, 5, 100, 20, 1, 101/2, 100, 102, 1, 50]

theorem rates_pos : PosRates rates := by
  intro i
  fin_cases i <;> norm_num [rates]

def poly (u : ℝ) : ℝ :=
  464350 * u^5 - 702105 * u^4 - 1094184 * u^3 + 1060363 * u^2 - 188832 * u + 4452

def free (u : ℝ) : ℝ := (7 - 5 * u) / (4 * u + 73)
def enzyme (u : ℝ) : ℝ := (4 * u + 73) / (2 - u)
def bound (u : ℝ) : ℝ := (7 - 5 * u) / (2 - u)

/-- Solving the two enzyme totals first leaves a single substrate residual. -/
def point (u : ℝ) : State :=
  ![(3 * (u + 2)/(40 * u)) * free u,
    (4 * u/(5 * (37 * u + 53))) * enzyme u,
    (4/(5 * (37 * u + 53))) * enzyme u,
    ((5 * u + 2)/(37 * u + 53)) * bound u,
    (2 * (u + 2)/(37 * u + 53)) * bound u,
    (2 * (u + 2)/(5 * (37 * u + 53))) * bound u,
    (10 * (u + 2)/(37 * u + 53)) * bound u,
    (2 * u/(5 * (37 * u + 53))) * bound u,
    ((u + 2)/4) * free u,
    (1) * free u,
    (3 * (u + 2)/(5 * (37 * u + 53))) * bound u,
    (25 * (5 * u + 2)/2) * free u]

theorem point_pos {u : ℝ} (hu : 0 < u) (hf : 0 < free u) (he : 0 < enzyme u)
    (hb : 0 < bound u) : IsPos (point u) := by
  intro i
  fin_cases i <;> norm_num [point] <;> positivity

theorem recover {u : ℝ} (hu : 0 < u) (he : 0 < enzyme u) : point u 1 / point u 2 = u := by
  norm_num [point]
  field_simp

theorem balance {u : ℝ} (hu : 0 < u)
    (hr : (2 - u : ℝ) ≠ 0) :
    erkKonZeroNet.massActionVF rates (point u) = 0 := by
  rw [velocityKonZero]
  funext i
  fin_cases i <;> norm_num [rates, point, free, enzyme, bound] <;> field_simp <;> ring

theorem conserved {u : ℝ} (hu : 0 < u)
    (hr : (2 - u : ℝ) ≠ 0) (hp : poly u = 0) :
    totals (point u) = (5, 7/5, 1) := by
  have eq : (totals (point u)).1 - 5 = poly u / (40 * u * (2 - u) * (4 * u + 73) * (37 * u + 53)) := by
    norm_num [totals, point, free, enzyme, bound, poly]
    field_simp
    ring
  rw [hp, zero_div] at eq
  refine Prod.ext (sub_eq_zero.mp eq) (Prod.ext ?_ ?_) <;>
    norm_num [totals, point, free, enzyme, bound] <;> field_simp <;> ring

end KonZeroWitness

end CatalysisHopfERK.ERK
