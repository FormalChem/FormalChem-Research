module

public import FormalChemResearch.EnzymeCRNT.Domain
public import FormalChemResearch.EnzymeCRNT.Rays43885
public import FormalChemResearch.EnzymeCRNT.RegionCheck

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree Chemlib.Kinetics

-- The Horner subtrees are checked separately and recombined by Tree.join.
-- The evaluation lemmas identify their sum with the real polynomial.
theorem band_poly_nonneg (p : Params) (hp : CorePositive p) : 0 ≤ bandPolynomial p :=
  envelope_nonneg envChecked p hp

theorem band_boundary_D₀_nonneg (p : Params) (hp : CorePositive p) (h : P₆ p = 6*N₆ p) :
    0 ≤ (coefficients p).D₀ := by
  simpa only [bandPolynomial,h,sub_self,mul_zero,add_zero] using band_poly_nonneg p hp

theorem conditional_leaf_nonneg : ConditionalLeaf :=
  fun p hp => value_nonneg (inputs p) (core_inputs hp) formula43885 checked43885_all

theorem vassena_conjecture_3_1_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hd : 0 ≤ (G_red p).det) : N₆ p ≤ (coefficients p).R (coefficients p).upper :=
  upper_on_domain envChecked conditional_leaf_nonneg p hp hd

theorem vassena_conjecture_3_1 (p : Params) (hp : p.Positive) (hd : 0 < (G_red p).det) :
    ∀ s : ℂ, characteristic (G_red p) s = 0 → s.re < 0 :=
  stability_on_domain envChecked conditional_leaf_nonneg p hp hd

theorem vassena_stability : StabilityClaim := vassena_conjecture_3_1

theorem vassena_conjecture_3_1_eigenvalue (p : Params) (hp : p.Positive)
    (hd : 0 < (G_red p).det) (s : ℂ)
    (he : Module.End.HasEigenvalue (complexify (G_red p)).mulVecLin s) : s.re < 0 :=
  vassena_stability.eigenvalue hp hd he

theorem cycle_hurwitz {f : State → Flux} {x : State} {p : Params}
    (h : HasResponse f x p) (hp : p.Positive) (hd : 0 < (jacobian f x).det) :
    Hurwitz (jacobian f x) :=
  vassena_stability.cycle_hurwitz h hp hd

theorem mass_action_hurwitz {k : Flux} {x : State} (hk : PosRates k) (hx : IsPos x)
    (hd : 0 < (jacobian (massAction k) x).det) : Hurwitz (jacobian (massAction k) x) :=
  vassena_stability.mass_action_hurwitz hk hx hd

theorem monotone_cycle_hurwitz {f : State → Flux} {x : State}
    (hf : MonotoneRates f) (hx : IsPos x) (hd : 0 < (jacobian f x).det) :
    Hurwitz (jacobian f x) :=
  vassena_stability.monotone_cycle_hurwitz hf hx hd

theorem realized_conjecture {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det) :
    ∃ f x, MonotoneRates f ∧ IsPos x ∧ ode f x = 0 ∧ HasResponse f x p ∧
      jacobian f x = G_red p ∧ Hurwitz (jacobian f x) :=
  vassena_stability.realized_conjecture hp hd
