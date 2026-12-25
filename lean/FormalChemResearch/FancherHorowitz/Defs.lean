module

public import Chemlib.Foundations.MatrixTree
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import FormalChem.Composition.MarkovComposition.Processes
public import FormalChem.Foundations.BirkhoffVonNeumann
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz

open Finset Matrix Chemlib.Foundations.MatrixTree

variable {V E : Type} [Fintype E] (G : Graph V E)

def dropAcross (v : V → ℝ) (e : E) := v (G.tail e) - v (G.head e)

/-- Weak Kirchhoff law. Edge labels distinguish parallel channels. -/
def Circulation (q : E → ℝ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ ∀ v, q ⬝ᵥ dropAcross G v = 0

def Route (a b : V) (q : E → ℝ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ ∀ v, q ⬝ᵥ dropAcross G v = v a - v b

def Strong : Prop := ∀ a b, ∃ q, Route G a b q

def gap (v : V → ℝ) (d : E → ℝ) (g : V → ℝ) (e : E) :=
  dropAcross G v e * (g (G.tail e) + d e)

theorem route_comp {a b c : V} {p q : E → ℝ} (hp : Route G a b p)
    (hq : Route G b c q) : Route G a c (p + q) := by
  refine ⟨fun e => add_nonneg (hp.1 e) (hq.1 e), fun v => ?_⟩
  rw [add_dotProduct, hp.2, hq.2]
  ring

theorem edge_route [DecidableEq E] (e : E) :
    Route G (G.tail e) (G.head e) (Pi.single e 1) := by
  constructor
  · intro i
    simp [Pi.single_apply]
    split <;> norm_num
  · intro v
    simp [dropAcross]

theorem unit_flux_dissipation [Fintype V] [DecidableEq V] (v : V → ℝ) :
    v ⬝ᵥ (G.laplacian *ᵥ v) = dropAcross G v ⬝ᵥ dropAcross G v := by
  rw [laplacian_quadratic_form]
  simp only [dotProduct, dropAcross, sq]

end FormalChemResearch.FancherHorowitz
