module

public import FormalChemResearch.EnzymeCRNT.StabilityReduction

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Chemlib.Kinetics

-- These implications separate the spectral problem from the realization problem.
namespace StabilityClaim
variable (stable : StabilityClaim)
include stable

theorem eigenvalue {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    {s : ℂ} (he : Module.End.HasEigenvalue (complexify (G_red p)).mulVecLin s) :
    s.re < 0 := stable p hp hd s ((eigenvalue_iff _ _).mp he)

theorem cycle_hurwitz {f : State → Flux} {x : State} {p : Params}
    (h : HasResponse f x p) (hp : p.Positive) (hd : 0 < (jacobian f x).det) :
    Hurwitz (jacobian f x) := by
  rw [jacobian_eq h] at hd ⊢
  exact stable p hp hd

theorem mass_action_hurwitz {k : Flux} {x : State} (hk : PosRates k) (hx : IsPos x)
    (hd : 0 < (jacobian (massAction k) x).det) : Hurwitz (jacobian (massAction k) x) :=
  stable.cycle_hurwitz (mass_response k x) (partials_positive hk hx) hd

theorem monotone_cycle_hurwitz {f : State → Flux} {x : State}
    (hf : MonotoneRates f) (hx : IsPos x) (hd : 0 < (jacobian f x).det) :
    Hurwitz (jacobian f x) := by
  obtain ⟨p,hp,h⟩ := (hf x hx).2
  exact stable.cycle_hurwitz h hp hd

theorem realized_conjecture {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det) :
    ∃ f x, MonotoneRates f ∧ IsPos x ∧ ode f x = 0 ∧ HasResponse f x p ∧
      jacobian f x = G_red p ∧ Hurwitz (jacobian f x) := by
  obtain ⟨hf,hs,h⟩ := monotone_realization hp
  exact ⟨powerRates p,1,hf,fun _ => zero_lt_one,hs,h,jacobian_eq h,
    by rw [jacobian_eq h]; exact stable p hp hd⟩

end StabilityClaim
