import Conjectures.FancherHorowitz.BipartiteCutMin3
import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.Potential
import Conjectures.FancherHorowitz.BipartiteGate2.FiniteCover3.Relabel

/-!
# Unconditional three-vertex side of the mixed binary cut

The zero-arc induction gives the head test directly. The existing
bounded-order equivalence and response bound then apply verbatim.
-/

open Relation
namespace FancherHorowitz
noncomputable section
open BipartiteGate2

theorem bounded_head_three_nine_unconditional : BoundedHead 3 9 := by
  intro K _ H _ T _ _ _ _ hconn _ h
  exact FiniteCover3.mixed_of_connected T hconn (headData h)

theorem mixed_at_three_unconditional : MixedAt 3 :=
  bipartite_three_mixed_iff_nine.mpr bounded_head_three_nine_unconditional

/-- The mixture and potential work uniformly in the rates. The dominant
family witnessing the response inequality may depend on the rates. -/
theorem bipartite_three_eq8_unconditional {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N))
    (hS : S.card = 3) (hSc : Sᶜ.Nonempty) (hG : PureBipartite G S)
    (d : Fin N × Fin N → ℝ) :
    (∃ θ ψ, MixedBinaryCutPotential G S d θ ψ) ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        ∃ α : TreeFamily G, IsDominant G α ∧
          let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
          (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
            covariance (steadyState G W) Q (G_factor d α) :=
  bipartite_three_eq8_of_nine bounded_head_three_nine_unconditional hConn S hS hSc hG d

end
end FancherHorowitz
