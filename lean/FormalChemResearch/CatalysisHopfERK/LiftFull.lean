module

public import FormalChemResearch.CatalysisHopfERK.VelocityFull
public import FormalChemResearch.CatalysisHopfERK.CompatFull

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace FullWitness

def rates : Rates (Fin 18) := ![400, 1, 1, 1, 100, 200, 2, 1, 1, 1, 27/4, 18, 1, 46, 45, 201, 1, 200]

theorem rates_pos : PosRates rates := by
  intro i
  fin_cases i <;> norm_num [rates]

def poly (u : ℝ) : ℝ :=
  152000000 * u^7 - 1744768000 * u^6 + 7113505720 * u^5 - 12010303978 * u^4 + 7164741031 * u^3 - 753107032 * u^2 - 249929634 * u + 27040932

def Q (u : ℝ) := 7160 * u^2 - 24859 * u - 5727
def R (u : ℝ) := 200 * u^3 + 399 * u^2 - 4042 * u - 606

def free (u : ℝ) : ℝ := (10 * u - 37) / (Q u)
def enzyme (u : ℝ) : ℝ := (Q u) / (R u)
def bound (u : ℝ) : ℝ := (10 * u - 37) / (R u)

/-- Solving the two enzyme totals first leaves a single substrate residual. -/
def point (u : ℝ) : State :=
  ![((u + 402) * (20 * u + 3)/(400 * u)) * free u,
    (u/10) * enzyme u,
    (1/10) * enzyme u,
    ((u + 2) * (380 * u + 3)/20) * bound u,
    ((u + 2) * (20 * u + 3)/20) * bound u,
    ((20 * u + 3)/10) * bound u,
    ((u + 2) * (20 * u + 3)/20) * bound u,
    (2 * u * (u + 2)/5) * bound u,
    (20 * u + 3) * free u,
    (4 * (u + 2)) * free u,
    ((u + 402) * (20 * u + 3)/20) * bound u,
    ((u + 2) * (380 * u + 3)/2) * free u]

theorem point_pos {u : ℝ} (hu : 0 < u) (hf : 0 < free u) (he : 0 < enzyme u)
    (hb : 0 < bound u) : IsPos (point u) := by
  intro i
  fin_cases i <;> norm_num [point] <;> positivity

theorem recover {u : ℝ} (he : 0 < enzyme u) : point u 1 / point u 2 = u := by
  norm_num [point]
  field_simp

theorem balance {u : ℝ} (hu : 0 < u) (hq : (Q u : ℝ) ≠ 0)
    (hr : (R u : ℝ) ≠ 0) :
    erkFullNet.massActionVF rates (point u) = 0 := by
  rw [velocityFull]
  funext i
  fin_cases i <;> norm_num [rates, point, free, enzyme, bound] <;> field_simp [hq, hr] <;> unfold R <;> ring

theorem conserved {u : ℝ} (hu : 0 < u) (hq : (Q u : ℝ) ≠ 0)
    (hr : (R u : ℝ) ≠ 0) (hp : poly u = 0) :
    totals (point u) = (107/25, 37/10, 1) := by
  have eq : (totals (point u)).1 - 107/25 = poly u / (400 * u * (Q u) * (R u)) := by
    norm_num [totals, point, free, enzyme, bound, poly]
    field_simp [hq, hr]
    simp only [Q, R]
    ring
  rw [hp, zero_div] at eq
  refine Prod.ext (sub_eq_zero.mp eq) (Prod.ext ?_ ?_) <;>
    norm_num [totals, point, free, enzyme, bound] <;> field_simp [hq, hr] <;> simp only [Q, R] <;> ring

end FullWitness

end CatalysisHopfERK.ERK
