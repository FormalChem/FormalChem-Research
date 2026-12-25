import Conjectures.FancherHorowitz.AllNConjectureC.Marginals
import Conjectures.FancherHorowitz.AllNConjectureC.Aligned
import Conjectures.FancherHorowitz.AllNConjectureC.LocalSupport

/-! All binary cuts, cycle-wise extreme potentials, and arbitrary potentials
for data with at most one nonconstant outgoing row. -/

open Finset Relation
namespace FancherHorowitz
open AllNConjectureC FixedWDAndSI1
noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]

/-- All binary cuts of an arbitrary strongly connected digraph. The two
constant cuts are included. The family may depend on the rates. -/
theorem all_n_all_binary_cuts_eq8 (hc : ∀ i j, ReflTransGen G i j)
    (S : Finset (Fin N)) (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ IsDominant G α ∧
      let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
      (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
        covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨θ,ψ,h⟩ := BipartiteGate2.FiniteCover3.mixed_of_connected S hc d
  obtain ⟨α,ha,he⟩ := mixedBinaryCut_eq8 hc h W hW
  exact ⟨α,isDominant_implies_unique ha,ha,he⟩

/-- Arbitrarily many levels. After subtracting a row constant, each
nonzero arc must leave the appropriate extremum on every simple cycle
containing that arc. One mixture works for every rate matrix. -/
theorem all_n_cycle_aligned_potential (hc : ∀ i j, ReflTransGen G i j)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) (t : Fin N → ℝ)
    (hd : CycleAligned G v (fun e => d e - t e.1)) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤
        (v a - v b) * ((∑ α, θ α * G_factor d α a) + d (a,b)) :=
  minimax_theta_phi_of_forall_circulation G v d hc (adaptive_of_aligned hc t hd)

theorem all_n_cycle_aligned_eq8 (hc : ∀ i j, ReflTransGen G i j)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) (t : Fin N → ℝ)
    (hd : CycleAligned G v (fun e => d e - t e.1))
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      let Q r := adjObs G W v r / steadyState G W r
      (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
        covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨θ,hθ,φ,hφ⟩ := all_n_cycle_aligned_potential G hc v d t hd
  obtain ⟨α,hu,he⟩ := (globalW_potential_implies_adjObs_bound G v d θ hθ φ hφ
    W (fun a b h => (hW a b h).le)).2
  exact ⟨α,hu,(eq8_div_iff_zeroSum_bound G W (treeSum_pos_of_connected G W hc hW)
    d _ (sum_adjObs_eq_zero G W v) α).mpr he⟩

/-- A common mixture for all perturbations that are constant on the outgoing
arcs of each vertex other than x. The exceptional row is unrestricted. -/
theorem all_n_one_row_mixture (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b) (x : Fin N) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
      ∀ d : Fin N × Fin N → ℝ, (∀ a, a ≠ x → ∃ k, ∀ b, G a b → d (a,b) = k) →
        ∀ r, F_vec G W d r = ∑ α, θ α * G_factor d α r := by
  obtain ⟨θ,hθ,hx⟩ := source_marginals hc W hW x
  refine ⟨θ,hθ,fun d hd r => ?_⟩
  have const (a : Fin N) (ha : a ≠ x) :
      ∃ k, ∀ α : TreeFamily G, (∑ b, M_mat α r (a,b) * d (a,b)) = k := by
    obtain ⟨k,h⟩ := hd a ha
    by_cases he : a = r
    · exact ⟨0,fun α => by simp [M_mat,he]⟩
    refine ⟨k,fun α => ?_⟩
    simp [M_mat,RootedTree.usesEdge,he,ite_mul,h _ ((α r).valid_edge a he)]
  have expand (a) (η : TreeFamily G → ℝ) :
      (∑ b, (∑ α, η α * M_mat α r (a,b)) * d (a,b)) =
        ∑ α, η α * ∑ b, M_mat α r (a,b) * d (a,b) := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [F_vec,G_factor,Fintype.sum_prod_type]
  conv_rhs => enter [2,α]; rw [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a = x
  · subst a
    simp_rw [hx]
    exact expand x θ
  obtain ⟨k,hk⟩ := const a h
  obtain ⟨η,hη,he⟩ := source_marginals hc W hW a
  simp_rw [he]
  rw [expand a η]
  simp only [hk,← Finset.sum_mul,hη.2.2,hθ.2.2]

/-- Full fixed-data Conjecture C on any strongly connected graph, for
one arbitrary row modulo row translations. No restriction on v. -/
theorem conjectureC_all_N_one_row (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b)
    (x : Fin N) (d : Fin N × Fin N → ℝ)
    (hd : ∀ a, a ≠ x → ∃ k, ∀ b, G a b → d (a,b) = k) : ConjectureC G W d := by
  obtain ⟨θ,hθ,hm⟩ := all_n_one_row_mixture G hc W hW x
  refine ⟨θ,hθ,fun r => ?_⟩
  simp only [logResponse,hm d hd,mul_sub,sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun α _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

end
end FancherHorowitz
