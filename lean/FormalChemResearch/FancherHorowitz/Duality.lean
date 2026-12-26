module

public import FormalChemResearch.FancherHorowitz.Response
public import FormalChemResearch.FancherHorowitz.Rank

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree Filter Topology
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

theorem constant_of_zero_power (hs : Strong G) (q : E → ℝ)
    (hq : Circulation G q) (hp : ∀ e, 0 < q e) (v : V → ℝ)
    (hz : obs G v q v = 0) (a b : V) : v a = v b := by
  have he : ∑ e, q e * (dropAcross G v e)^2 = 0 := by
    calc
      _ = 2 * obs G v q v - q ⬝ᵥ dropAcross G (fun i => v i ^ 2) := by
        simp only [obs, dotProduct, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro e _
        unfold dropAcross
        ring
      _ = 0 := by rw [hz, hq.2]; ring
  have hd : dropAcross G v = 0 := by
    funext e
    have h := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hp i).le (sq_nonneg (dropAcross G v i)))).mp he e (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hp e).ne')
  obtain ⟨z, h⟩ := hs a b
  exact sub_eq_zero.mp (by rw [← h.2, hd, dotProduct_zero])

theorem balanced_treeSum (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (q : E → ℝ) (hq : Circulation G q) (hp : ∀ e, 0 < q e) (a b : V) :
    treeSum G q a = treeSum G q b := by
  apply constant_of_zero_power G hs q hq hp _ _ a b
  refine Eq.trans ?_ (kirchhoff G hl q (treeSum G q))
  apply sum_congr rfl
  intro e _
  dsimp
  ring

variable [Fintype V] [Nonempty V]

def GlobalAdjoint (v : V → ℝ) (d : E → ℝ) : Prop :=
  ∀ W : E → ℝ, (∀ e, 0 < W e) → ∃ F : Family G,
    obs G v (flux G W) (response G W d) ≤ obs G v (flux G W) (factors F.val d)

omit [Fintype V] [Nonempty V] in
theorem adjoint_gap (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (v g : V → ℝ) :
    obs G v (flux G W) (response G W d) ≤ obs G v (flux G W) g ↔
      0 ≤ flux G W ⬝ᵥ gap G v d g := by
  rw [← energy_identity G _ _ g _ _ (tree_adjoint G hs hl W d hp v), ← sub_nonneg]
  simp only [obs, dotProduct, ← sum_sub_distrib, mul_sub, mul_assoc]

theorem global_iff_adaptive (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v : V → ℝ) (d : E → ℝ) :
    GlobalAdjoint G v d ↔ Adaptive G (fun F : Family G => gap G v d (factors F.val d)) := by
  constructor
  · intro h
    have pos (q : E → ℝ) (hq : Circulation G q) (hp : ∀ e, 0 < q e) :
        ∃ F : Family G, 0 ≤ q ⬝ᵥ gap G v d (factors F.val d) := by
      obtain ⟨F, hf⟩ := h q hp
      rw [adjoint_gap G hs hl q d hp v] at hf
      let a := Classical.arbitrary V
      have he : flux G q = treeSum G q a • q := by
        ext e
        simp [flux, balanced_treeSum G hs hl q hq hp (G.tail e) a]
      rw [he, smul_dotProduct, smul_eq_mul] at hf
      exact ⟨F, nonneg_of_mul_nonneg_right hf (treeSum_pos G hs q hp a)⟩
    intro q hq
    by_contra! hn
    let p := flux G 1
    have hp : Circulation G p := tree_flux G hs hl 1 (fun _ => one_pos)
    have hpos (e : E) : 0 < p e := mul_pos (treeSum_pos G hs 1 (fun _ => one_pos) _) one_pos
    have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ F : Family G,
        (q + t • p) ⬝ᵥ gap G v d (factors F.val d) < 0 := by
      apply eventually_all.mpr
      intro F
      let c := gap G v d (factors F.val d)
      have hc : Continuous (fun t : ℝ => q ⬝ᵥ c + t * (p ⬝ᵥ c)) := by fun_prop
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [c] using hn F))
    obtain ⟨t, ht, hbad⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
      self_mem_nhdsWithin) (eventually_nhdsWithin_of_eventually_nhds hneg)).exists
    have ht' (e : E) : 0 < (q + t • p) e :=
      add_pos_of_nonneg_of_pos (hq.1 e) (mul_pos ht (hpos e))
    obtain ⟨F, hf⟩ := pos (q + t • p) ⟨fun e => (ht' e).le, fun u => by
      simp [add_dotProduct, smul_dotProduct, hq.2, hp.2]⟩ ht'
    exact (not_lt.mpr hf) (hbad F)
  intro h W hp
  obtain ⟨F, hf⟩ := h _ (tree_flux G hs hl W hp)
  exact ⟨F, (adjoint_gap G hs hl W d hp v _).mpr hf⟩

theorem global_iff_mixed (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v : V → ℝ) (d : E → ℝ) :
    GlobalAdjoint G v d ↔ Mixed G (fun F : Family G => gap G v d (factors F.val d)) :=
  (global_iff_adaptive G hs hl v d).trans (reverse_minimax G hs _)

theorem binary_adjoint (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v : V → ℝ) (hv : ∀ a, v a = 0 ∨ v a = 1) (d : E → ℝ) :
    GlobalAdjoint G v d :=
  (global_iff_mixed G hs hl v d).mpr (binary_cuts G hs hl v hv d)

end FormalChemResearch.FancherHorowitz
