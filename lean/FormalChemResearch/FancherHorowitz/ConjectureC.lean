module

public import FormalChemResearch.FancherHorowitz.Duality

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

def adjoint (q : E → ℝ) (r : V) : (V → ℝ) →ₗ[ℝ] Module.Dual ℝ (V → ℝ) where
  toFun v := {
    toFun := fun x => obs G v q x + v r * x r
    map_add' := by
      intro x y
      simp [obs, dotProduct, mul_add, sum_add_distrib]
      ring
    map_smul' := by
      intro c x
      simp only [obs, dotProduct, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro e _
        ring
      ring }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro x
    change obs G (v + w) q x + (v r + w r) * x r = _
    simp [obs, dropAcross, dotProduct, add_sub_add_comm, add_mul, mul_add, sum_add_distrib]
    ring
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      obs, dropAcross, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro e _
      ring
    ring

variable [Fintype V] [Nonempty V]

theorem adjoint_onto (hs : Strong G) (q : E → ℝ) (hq : Circulation G q)
    (hp : ∀ e, 0 < q e) (L : Module.Dual ℝ (V → ℝ)) (hL : L 1 = 0) :
    ∃ v, ∀ x, obs G v q x = L x := by
  let r := Classical.arbitrary V
  have aux (v : V → ℝ) : adjoint G q r v 1 = v r := by
    change obs G v q 1 + v r * 1 = v r
    simp [obs, hq.2]
  have inj : Function.Injective (adjoint G q r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hr : v r = 0 := by rw [← aux v, hv]; rfl
    have hz : obs G v q v + v r * v r = 0 := DFunLike.congr_fun hv v
    rw [hr, zero_mul, add_zero] at hz
    exact funext fun a => (constant_of_zero_power G hs q hq hp v hz a r).trans hr
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).mp inj L
  have hr : v r = 0 := by rw [← aux v, hv, hL]
  refine ⟨v, fun x => ?_⟩
  have he : obs G v q x + v r * x r = L x := DFunLike.congr_fun hv x
  simpa [hr] using he

def FixedC (W d : E → ℝ) : Prop :=
  ConjectureC (law G W) (response G W d) (fun F : Family G => factors F.val d)

theorem fixed_iff_adjoint (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) :
    FixedC G W d ↔ ∀ v, ∃ F : Family G,
      obs G v (flux G W) (response G W d) ≤ obs G v (flux G W) (factors F.val d) := by
  let q := flux G W
  let π := law G W
  have hq := tree_flux G hs hl W hp
  have hn := (stationary G hs hl W hp).2.1
  constructor
  · intro h v
    by_contra! hb
    let L := adjoint G q (Classical.arbitrary V) v - v (Classical.arbitrary V) •
      (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (Classical.arbitrary V))
    have he (x : V → ℝ) : L (center π x) = obs G v q x := by
      change obs G v q (center π x) + _ - _ = _
      simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, add_sub_cancel_right]
      have hz : q ⬝ᵥ dropAcross G v = 0 := hq.2 v
      simp only [obs, center, dotProduct, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
      rw [show ∑ e, q e * dropAcross G v e = 0 from hz, zero_mul, sub_zero]
    have sub : Set.range (fun F : Family G => center π (factors F.val d)) ⊆
        {x | L x < L (center π (response G W d))} := by
      rintro _ ⟨F, rfl⟩
      simp only [Set.mem_ofPred_eq, he]
      exact hb F
    exact lt_irrefl (L (center π (response G W d)))
      (convexHull_min sub (convex_halfSpace_lt L.isLinear _) h)
  intro h
  apply (conjectureC_iff_eq8 _ _ _ (stationary G hs hl W hp).1).mpr
  intro Q
  let L : Module.Dual ℝ (V → ℝ) := {
    toFun := fun x => observable π Q (center π x)
    map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      ext i
      simp [center, dotProduct_add]
      ring
    map_smul' := by
      intro c x
      rw [RingHom.id_apply, ← map_smul]
      congr 1
      ext i
      simp [center, dotProduct_smul, mul_sub] }
  have hz : L 1 = 0 := by
    have hc : center π 1 = 0 := by ext i; simp [center, dotProduct, π, hn]
    change observable π Q (center π 1) = 0
    rw [hc, map_zero]
  obtain ⟨v, hv⟩ := adjoint_onto G hs _ hq (fun e =>
    mul_pos (treeSum_pos G hs W hp _) (hp e)) L hz
  obtain ⟨F, hf⟩ := h v
  rw [hv, hv] at hf
  exact ⟨F, hf⟩

theorem all_rates_iff_mixed (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (d : E → ℝ) :
    (∀ W, (∀ e, 0 < W e) → FixedC G W d) ↔
      ∀ v, Mixed G (fun F : Family G => gap G v d (factors F.val d)) := by
  simp_rw [← global_iff_mixed G hs hl]
  exact ⟨fun h v W hp => (fixed_iff_adjoint G hs hl W d hp).mp (h W hp) v,
    fun h W hp => (fixed_iff_adjoint G hs hl W d hp).mpr fun v => h v W hp⟩

end FormalChemResearch.FancherHorowitz
