module
public import FormalChem.Dynamics.HopfBifurcation.NormalForm

public import FormalChemResearch.CatalysisHopfERK.Rates

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open FormalChem.Dynamics.HopfBifurcation

/-- The quadratic graph solves the normal invariance equation through degree two.
Only a third-order normal residual is needed since the linear center projection
annihilates the normal direction. -/
structure CenterJet (F : V → V) (x : V) (P W : M3) (q : Quadratic)
    (f g : Quadratic) (u v : Cubic) (normal : ℝ) : Prop where
  inverse : W * P = 1
  normalized : P 0 0 = 2 ∧ P 0 1 = 0
  transverse : ∀ t : ℝ, ∃ R : ℝ → V, Continuous R ∧ ∀ r : ℝ,
    W *ᵥ F (x + P *ᵥ ![0,0,t*r]) = ![0,0,normal*t*r] + r^2 • R r
  jet : ∀ a b : ℝ, ∃ R : ℝ → V, Continuous R ∧ ∀ r : ℝ,
    W *ᵥ F (x + P *ᵥ ![a*r,b*r,q.eval (a,b)*r^2]) =
      ![-b*r + f.eval (a,b)*r^2 + u.eval (a,b)*r^3 + r^4*R r 0,
        a*r + g.eval (a,b)*r^2 + v.eval (a,b)*r^3 + r^4*R r 1,
        fderiv ℝ q.eval (a,b) (rotation 1 (a,b))*r^2 + r^3*R r 2]

def coefficient (f g : Quadratic) (u v : Cubic) : ℝ :=
  firstLyapunov 1 (2*f.xx) f.xy (2*f.yy) (2*g.xx) g.xy (2*g.yy)
    (6*u.xxx) (2*u.xyy) (2*v.xxy) (6*v.yyy)

theorem resonant_value (f g : Quadratic) (u v : Cubic) :
    let H := quadraticChange 1 f g
    radialCoefficient (correctedCubic u f H.1 H.2) (correctedCubic v g H.1 H.2) =
      coefficient f g u v :=
  firstLyapunov_eq_resonant one_ne_zero f g u v

end CatalysisHopfERK.FeliuKaihnsa
