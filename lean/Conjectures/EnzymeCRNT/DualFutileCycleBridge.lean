import Conjectures.EnzymeCRNT.DualFutileCycleNetwork
import Conjectures.EnzymeCRNT.VassenaConj31

set_option autoImplicit false
namespace Conjectures.EnzymeCRNT.DualFutileCycleBridge
open VassenaBoundary15D VassenaGPlus16D DualFutileCycleNetwork
noncomputable section

def Hurwitz (J : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (J.map Complex.ofReal).toLin' μ → μ.re < 0

attribute [local irreducible] Matrix.det

theorem cycle_hurwitz {r : State → Flux} {x : State} {p : VassenaParams}
    (h : HasResponse r x p) (hp : AllPositive p) (hd : 0 < (jacobian r x).det) :
    Hurwitz (jacobian r x) := by
  rw [jacobian_eq h] at hd ⊢
  exact VassenaConj31.vassena_conjecture_3_1_eigenvalue p hp hd

theorem mass_action_hurwitz {k : Flux} {x : State}
    (hk : ∀ i, 0 < k i) (hx : ∀ i, 0 < x i) (hd : 0 < (jacobian (massAction k) x).det) :
    Hurwitz (jacobian (massAction k) x) :=
  cycle_hurwitz (mass_response k x) (partials_positive hk hx) hd

theorem monotone_cycle_hurwitz {r : State → Flux} {x : State}
    (hr : MonotoneRates r) (hx : ∀ i, 0 < x i) (hd : 0 < (jacobian r x).det) :
    Hurwitz (jacobian r x) := by
  obtain ⟨p, hp, h⟩ := (hr x hx).2
  exact cycle_hurwitz h hp hd

theorem realized_conjecture (p : VassenaParams) (hp : AllPositive p)
    (hd : 0 < (G_red p).det) :
    ∃ (r : State → Flux) (x : State), MonotoneRates r ∧ (∀ i, 0 < x i) ∧
      ode r x = 0 ∧ HasResponse r x p ∧ jacobian r x = G_red p ∧ Hurwitz (jacobian r x) := by
  obtain ⟨hr, hs, h, he⟩ := monotone_realization p hp
  exact ⟨powerRates p, 1, hr, by simp, hs, h, he, cycle_hurwitz h hp (by rw [he]; exact hd)⟩

end
end Conjectures.EnzymeCRNT.DualFutileCycleBridge
