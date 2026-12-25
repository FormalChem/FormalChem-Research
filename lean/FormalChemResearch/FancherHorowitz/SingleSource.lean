module

public import FormalChemResearch.FancherHorowitz.Harmonic

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Function Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

omit [Fintype V] in
private theorem incoming (q : E → ℝ) (hq : Circulation G q) (v c : V → ℝ)
    (x : V) (hz : c x = 0) (e : E) (he : G.tail e = x) :
    ∑ j, q j * (v (G.head j) - v x) *
      (c (G.head j) - input G x (fun f => if f = e then 1 else 0) c j) =
        obs G v q c - q e * (v (G.head e) - v x) := by
  let u (a : V) := (v a - v x) * c a
  have eq : q e * (v (G.head e) - v x) =
      ∑ j, if j = e then q j * (v (G.head j) - v x) else 0 := by simp
  conv_rhs => rw [← sub_zero (obs G v q c), ← hq.2 u, eq]
  simp only [obs, dotProduct, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = e
  · subst j
    simp [input,he,hz,dropAcross,u]
    ring
  by_cases ha : G.tail j = x <;> simp [input,ha,hj,hz,dropAcross,u] <;> ring

omit [Fintype V] in
theorem edge_adjoint (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W : E → ℝ) (hp : ∀ e, 0 < W e) (v : V → ℝ) (e : E) :
    obs G v (flux G W) (fun i => marginal G W i e) =
      flux G W e * (v (G.head e) - v (G.tail e)) := by
  let d : E → ℝ := Pi.single e 1
  have eq (r : V) : response G W d r = marginal G W r e := by
    rw [← marginal_response]
    simp [d]
  have h := tree_adjoint G hs hl W d hp v
  simp only [gap, dotProduct, eq, mul_add, sum_add_distrib] at h
  have hz : ∑ i, flux G W i * (dropAcross G v i * d i) =
      flux G W e * dropAcross G v e := by simp [d,Pi.single_apply,mul_ite]
  rw [hz,dropAcross] at h
  unfold obs dotProduct
  rw [← neg_sub, mul_neg]
  exact eq_neg_of_add_eq_zero_left h

omit [Fintype E] in
private theorem at_root (hl : ∀ e, G.tail e ≠ G.head e) (r : V)
    (F : Family G) (e : E) (he : G.tail e = r) : incidence F.val r e = 0 :=
  ite_eq_right fun h => (tree_rows G hl (F.property.1 r) r).1 _ h he rfl

theorem single_source_marginals (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W : E → ℝ) (hp : ∀ e, 0 < W e) (x : V) :
    ∃ θ : Family G → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      ∀ r e, G.tail e = x → marginal G W r e = mixture G θ r e := by
  have : Nonempty V := ⟨x⟩
  cases isEmpty_or_nonempty E with
  | inl hempty =>
    obtain ⟨F,_⟩ := unique_optimum G hs 0
    exact ⟨fun A => if A = F then 1 else 0, fun A => by dsimp; split <;> norm_num,
      by simp, fun _ e => isEmptyElim e⟩
  | inr hne =>
    have : Nonempty (Fan G x) := fan_exists hs hl x
    choose A ha using fun T : Fan G x => branches hs hl T
    let q := flux G W
    have hq : Circulation G q := tree_flux G hs hl W hp
    have hpos (e : E) : 0 < q e := mul_pos (treeSum_pos G hs W hp _) (hp _)
    let z := ∑ T : Fan G x, fanMass q T
    have hz : 0 < z := sum_pos (fun T _ => prod_pos (fun i _ => hpos _)) univ_nonempty
    let θ (F : Family G) := ∑ T with A T = F, fanMass q T / z
    have int (f : Family G → ℝ) :
        (∑ F, θ F * f F) = (∑ T, fanMass q T * f (A T)) / z := by
      rw [← sum_fiberwise univ A (fun T => fanMass q T * f (A T)),sum_div]
      exact sum_congr rfl fun α _ => by
        unfold θ
        rw [sum_mul,sum_div]
        exact sum_congr rfl fun T hT => by simp only [(mem_filter.mp hT).2,div_mul_eq_mul_div]
    refine ⟨θ,fun F => sum_nonneg fun T _ => div_nonneg (prod_nonneg fun i _ =>
      (hpos _).le) hz.le,?_,?_⟩
    · simpa [show (∑ T : Fan G x, fanMass q T) = z from rfl,div_self hz.ne'] using int (fun _ => 1)
    intro r e he
    let L : Module.Dual ℝ (V → ℝ) := LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) r - LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x
    obtain ⟨v,hv⟩ := adjoint_onto G hs q hq hpos L (by simp [L])
    have hd (f : V → ℝ) : obs G v q f = f r - f x := hv f
    have hm : marginal G W x e = 0 := by
      unfold marginal
      rw [sum_eq_zero,zero_div]
      intro T ht
      have hne : e ∉ T := fun h => (tree_rows G hl (mem_filter.mp ht).2 x).1 _ h he rfl
      simp [hne]
    have hed := edge_adjoint G hs hl W hp v e
    rw [hd,hm,sub_zero,he] at hed
    let c (T : Fan G x) (i : V) := incidence (A T).val i e
    have hlabel : Labels c (fun f => if f = e then 1 else 0) := fun T => ha T e he
    have h := harmonic hlabel q (fun i => v i - v x) (sub_self _)
    have heq (T : Fan G x) : c T x = 0 := at_root G hl x _ _ he
    simp_rw [fun T => incoming G q hq v (c T) x (heq T) e he, hd, heq, sub_zero,
      mul_sub (fanMass q _), sum_sub_distrib] at h
    rw [← sum_mul] at h
    unfold mixture
    rw [int (fun F => incidence F.val r e), hed, eq_div_iff hz.ne', mul_comm _ z]
    exact (sub_eq_zero.mp h).symm

theorem conjectureC_all_N_one_source (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (x : V) (k : V → ℝ)
    (hk : ∀ e, G.tail e ≠ x → d e = k (G.tail e)) : FixedC G W d := by
  obtain ⟨θ,ht,hn,hm⟩ := single_source_marginals G hs hl W hp x
  let g := d - k ∘ G.tail
  have marginal_g (r : V) : response G W g r = ∑ F, θ F * factors F.val g r := by
    rw [← marginal_response]
    have eq (e : E) : marginal G W r e * g e = ∑ F, θ F * (incidence F.val r e * g e) := by
      by_cases he : G.tail e = x
      · rw [hm _ _ he, mixture, sum_mul]
        simp [mul_assoc]
      simp [g,hk e he]
    simp only [dotProduct,eq]
    rw [sum_comm]
    apply sum_congr rfl
    intro F _
    simp [incidence,factors,cost,ite_mul,mul_ite,mul_sum]
  apply uncentered_to_C G _ _ _ θ ht hn
  intro r
  let b := ∑ a, k a - k r
  have eq (T : Finset E) (h : Tree G r T) : cost d T = cost g T + b := by
    unfold b
    rw [← row_cost G hl h]
    simp [cost,g, sum_sub_distrib]
  have hx : response G W d r = response G W g r + b := by
    have ha := (treeSum_pos G hs W hp r).ne'
    unfold response
    rw [div_eq_iff ha, add_mul, div_mul_cancel₀ _ ha, mul_comm b, treeSum, sum_mul,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro T hT
    rw [eq T (mem_filter.mp hT).2,mul_add]
  rw [hx,marginal_g]
  change _ = ∑ F, θ F * cost d (F.val r)
  simp_rw [fun F : Family G => eq _ (F.property.1 r),mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  rfl

end FormalChemResearch.FancherHorowitz
