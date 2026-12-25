module

public import FormalChemResearch.FancherHorowitz.Uncentered
public import FormalChemResearch.FancherHorowitz.SparseCases
public import FormalChemResearch.FancherHorowitz.HullFlow
public import FormalChemResearch.FancherHorowitz.LiftWinner
public import FormalChemResearch.FancherHorowitz.Threshold

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Relation Chemlib.Foundations.MatrixTree FiniteGraph FiniteGraph.OrderFive
open scoped Classical

variable {n : ℕ} [NeZero n] {E : Type} [Fintype E] (G : Chemlib.Foundations.MatrixTree.Graph (Fin n) E)

/-- Any obstruction survives restriction to a simple strongly connected support.
The reduced graph has a K₄ minor, and the reduced flow remains independent. -/
theorem sparse_minor_obstruction (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (h : ¬ FixedC G W d) :
    ∃ (H : Fin n → Fin n → Prop) (p : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
      (D : Fin n × Fin n → ℝ),
      (∀ i, ¬ H i i) ∧ (∀ i j, ReflTransGen H i j) ∧
      (univ.filter (fun a : Fin n × Fin n => H a.1 a.2)).card ≤ 2*n-2 ∧
      HasK4Minor (underlyingUndir H) ∧ Balanced H p ∧ (∀ i j, H i j → 0 < p i j) ∧
      IndependentMatrix v p ∧ ¬ Wins H p v D := by
  obtain ⟨v,q,hq,hc,hi,hcard,hneg⟩ := sparse_strong_counterexample G hs hl W d hp h
  let H := relation G q
  have hl' : ∀ i, ¬ H i i := support_loopless G hl
  have hc' := support_connected G hc
  have hb := matrix_balanced G hi hq
  have hp' : ∀ i j, H i j → 0 < matrix G q i j := fun i j => (matrix_pos G hi i j).mpr
  have hw : ¬ Wins H (matrix G q) v (asData G q d) := by
    intro ha
    obtain ⟨F,hF⟩ := lift_winner G hl hi hq d ha
    exact (hneg F).not_ge hF
  refine ⟨H,matrix G q,v,asData G q d,hl',hc',?_,?_,hb,hp',matrix_independent G hi,hw⟩
  · have eq : univ.filter (fun a : Fin n × Fin n => H a.1 a.2) = picture G q := by
      ext a
      simp [H,relation]
    rw [eq,picture]
    exact card_image_le.trans (by simpa using hcard)
  · by_contra hm
    exact hw (hull_wins hl' hc' hb hp'
      (conjectureADom_noK4Minor hl' hc' hm _ hp').toConjectureA v _)

theorem conjectureC_le_five (hn : n ≤ 5) (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) : FixedC G W d := by
  by_contra h
  obtain ⟨H,p,v,D,hl',hc',hk,hm,hb,hp',hi,hw⟩ := sparse_minor_obstruction G hs hl W d hp h
  by_cases he : n = 5
  · subst n
    exact hw (sparse_win H hl' hc' hk hm p hb hp' ⟨v,hi⟩ v D)
  exact hw (hull_wins hl' hc' hb hp' (small_state_hulls (by omega) hl' hc' p hp').2.1 v D)

theorem global_adjoint_le_five (hn : n ≤ 5) (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v : Fin n → ℝ) (d : E → ℝ) : GlobalAdjoint G v d :=
  fun W hp => (fixed_iff_adjoint G hs hl W d hp).mp (conjectureC_le_five G hn hs hl W d hp) v

theorem five_state_separation :
    HasK4Minor (underlyingUndir wheel) ∧ ¬ Hull wheel Five.W_n5 ∧
    ¬ CenteredHull wheel Five.W_n5 ∧
    (∀ W : Fin 5 → Fin 5 → ℝ, (∀ i j, wheel i j → 0 < W i j) →
      ∀ d : Fin 5 × Fin 5 → ℝ, ∃ θ : Profile wheel → ℝ, (∀ σ, 0 ≤ θ σ) ∧
      (∀ σ, ¬ Identifiable wheel σ → θ σ = 0) ∧ (∑ σ, θ σ = 1) ∧
      ∀ r, Gibbs.mean wheel W d r = ∑ σ, θ σ * totalData d σ r) ∧
    ∀ W d : Label wheel → ℝ, (∀ e, 0 < W e) → FixedC (network wheel) W d :=
  ⟨G_n5_hasK4Minor,Five.not_conjectureA_G_n5,Five.not_conjectureB_G_n5,
    Five.conjectureC_prime_G_n5,
    fun W d hp => conjectureC_le_five _ le_rfl (network_strong Five.G_n5_strongly_connected)
      (FiniteGraph.loopless _) W d hp⟩

end FormalChemResearch.FancherHorowitz
