import Conjectures.FancherHorowitz.BipartiteGate2.Certificates

/-!
# Fixed-size side of a pure bipartite cut

For a left side of size k, the mixed potential statement for all orders
is equivalent to the head-cost statement on independent arc sets of order
at most 4k - 3. In particular the bound is nine for k = 3.

The bounded hypothesis in the Eq. (8) corollary is explicit. The stronger
single-family cover on those bounded graphs can be checked using
`single_iff_cycle_hulls`. No computational search results are imported.
-/

open Relation
namespace FancherHorowitz
noncomputable section
open BipartiteGate2

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- On a three-vertex side the converse is also valid. -/
theorem bipartite_three_mixed_iff_nine :
    MixedAt 3 ↔ BoundedHead 3 9 :=
  mixed_iff_bounded_head 3

/-- A failure requires a common separating circulation on a graph with
at most nine vertices. All costs in the separation depend only on heads. -/
theorem bipartite_three_obstruction_iff :
    ¬ MixedAt 3 ↔
      ∃ (K : ℕ), K ≤ 9 ∧ ∃ (H : Fin K → Fin K → Prop) (T : Finset (Fin K)),
        T.card = 3 ∧ T.Nonempty ∧ Tᶜ.Nonempty ∧ PureBipartite H T ∧
        (∀ i j, ReflTransGen H i j) ∧ IndependentArcs H ∧
        ∃ (q : MatrixData K) (h : Fin K → ℝ), Flow H q ∧
          ∀ β : TreeFamily H, IsDominant H β → energy T (headData h) q β < 0 := by
  classical
  rw [bipartite_three_mixed_iff_nine]
  constructor
  · intro hn
    unfold BoundedHead at hn
    push Not at hn
    obtain ⟨K,hK,H,inst,T,hk,hs,hsc,hH,hconn,hi,h,he⟩ := hn
    have bad : ¬ ∃ θ ψ, MixedBinaryCutPotential H T (headData h) θ ψ :=
      fun ⟨θ,ψ,hp⟩ => he θ ψ hp
    rw [mixed_iff_flow] at bad
    push Not at bad
    obtain ⟨q,hq,hneg⟩ := bad
    exact ⟨K,hK,H,T,hk,hs,hsc,hH,hconn,hi,q,h,hq,hneg⟩
  · rintro ⟨K,hK,H,T,hk,hs,hsc,hH,hconn,hi,q,h,hq,hneg⟩ ht
    obtain ⟨β,hβ,he⟩ := (mixed_iff_flow T (headData h)).mp
      (ht hK H T hk hs hsc hH hconn hi h) q hq
    exact he.not_gt (hneg β hβ)

namespace BipartiteGate2

/-- A purely combinatorial filter for the bounded cover. Each direction
has at most two arcs beyond one per right vertex. No pair of distinct
sources can have two distinct common destinations. -/
def ThreeSideShape (H : Fin N → Fin N → Prop) [DecidableRel H] (T : Finset (Fin N)) : Prop :=
  TwoExceptions T (ArcMask H) ∧
    ∀ i j a b, H i a → H i b → H j a → H j b → i = j ∨ a = b

theorem IndependentArcs.three_shape [DecidableRel G] {S : Finset (Fin N)}
    (hi : IndependentArcs G) (hs : S.card = 3) : ThreeSideShape G S := by
  have ht : TransportIndependent (ArcMask G) := by
    intro d
    obtain ⟨t,h,he⟩ := hi d
    exact ⟨t,h,fun a b hp => he a b (by by_contra hn; simp [ArcMask,hn] at hp)⟩
  refine ⟨ht.two_exceptions hs,fun i j a b hia hib hja hjb => ?_⟩
  by_contra! h
  obtain ⟨t,u,he⟩ := hi (Pi.single (i,a) 1)
  have h1 := he i a hia
  have h2 := he i b hib
  have h3 := he j a hja
  have h4 := he j b hjb
  simp [h.1.symm,h.2.symm] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

end BipartiteGate2

/-- A finite subset of dominant families suffices on each bounded graph.
The cycle choice here may vary with the family. -/
theorem bipartite_three_of_cycle_covers
    (covers : ∀ {K : ℕ}, K ≤ 9 → ∀ (H : Fin K → Fin K → Prop) [DecidableRel H] (T : Finset (Fin K)),
      T.card = 3 → T.Nonempty → Tᶜ.Nonempty → PureBipartite H T →
      (∀ i j, ReflTransGen H i j) → ThreeSideShape H T →
      ∃ (m : ℕ) (A : Fin m → TreeFamily H), (∀ i, IsDominant H (A i)) ∧
        ∀ C : Fin m → SimpleDirectedCycle H,
          0 ∈ convexHull ℝ (Set.range fun i => cycleRow T (A i) (C i))) :
    MixedAt 3 := by
  apply bipartite_three_mixed_iff_nine.mpr
  intro K hK H _ T hk hs hsc hH hconn hi h
  obtain ⟨m,A,ha,hc⟩ := covers hK H T hk hs hsc hH hconn (hi.three_shape hk)
  obtain ⟨i,ψ,hψ⟩ := (single_iff_cycle_hulls T A).mpr hc (headData h)
  apply (mixed_iff_flow _ _).mpr
  exact fun q hq => ⟨A i,ha i,hq.bound (c := cost T (headData h) (A i)) (ψ := ψ) hψ⟩

/-- The weights and potential are uniform in the rates. A winning individual
family in the covariance inequality can depend on the rates. -/
theorem bipartite_three_eq8_of_nine [DecidableRel G] (h9 : BoundedHead 3 9)
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N))
    (hS : S.card = 3) (hSc : Sᶜ.Nonempty) (hG : PureBipartite G S)
    (d : Fin N × Fin N → ℝ) :
    (∃ θ ψ, MixedBinaryCutPotential G S d θ ψ) ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        ∃ α : TreeFamily G, IsDominant G α ∧
          let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
          (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
            covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨θ,ψ,h⟩ := bipartite_three_mixed_iff_nine.mpr h9 G S hS
    (Finset.card_pos.mp (by omega)) hSc hG hConn d
  exact ⟨⟨θ,ψ,h⟩,mixedBinaryCut_eq8 hConn h⟩

/-- Unconditional single-family result with no restriction on either
cardinality, for a right side with a unique predecessor at every vertex. -/
theorem bipartite_unique_in_eq8 [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hG : PureBipartite G S)
    (hin : ∀ r, r ∉ S → ∃! a, G a r) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ BinaryCutBound G S d α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) :=
  bipartite_allN_conjectureC_of_exists_dominant_potential hConn S hS hSc hG d
    (unique_in_potential hConn S hG hin d)

end
end FancherHorowitz
