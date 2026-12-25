module

public import FormalChemResearch.FancherHorowitz.Defs

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree

variable {V E I : Type} [Fintype E] (G : Graph V E)

/-- Bellman potential from the infimal cost of sending one unit to a fixed sink. -/
theorem potential_of_circulations [Nonempty V] (hs : Strong G) (c : E → ℝ)
    (hc : ∀ q, Circulation G q → 0 ≤ q ⬝ᵥ c) :
    ∃ φ, ∀ e, dropAcross G φ e ≤ c e := by
  classical
  let z := Classical.arbitrary V
  let costs (a : V) := {x : ℝ | ∃ p, Route G a z p ∧ p ⬝ᵥ c = x}
  have lower (a : V) : BddBelow (costs a) := by
    obtain ⟨q, hq⟩ := hs z a
    refine ⟨-(q ⬝ᵥ c), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h := route_comp G hp hq
    have hn := hc (p + q) ⟨h.1, fun v => (h.2 v).trans (sub_self _)⟩
    rw [add_dotProduct] at hn
    linarith
  refine ⟨fun a => sInf (costs a), fun e => ?_⟩
  unfold dropAcross
  rw [sub_le_comm]
  obtain ⟨q, hq⟩ := hs (G.head e) z
  apply le_csInf (show (costs (G.head e)).Nonempty from ⟨_, q, hq, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  have h := csInf_le (lower (G.tail e))
    (show (Pi.single e (1 : ℝ) + p) ⬝ᵥ c ∈ costs (G.tail e) from
      ⟨_, route_comp G (edge_route G e) hp, rfl⟩)
  simp only [add_dotProduct, single_dotProduct, one_mul] at h
  linarith

variable [Fintype I]

def Adaptive (c : I → E → ℝ) : Prop :=
  ∀ q, Circulation G q → ∃ i, 0 ≤ q ⬝ᵥ c i

def Mixed (c : I → E → ℝ) : Prop :=
  ∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
    ∃ φ, ∀ e, dropAcross G φ e ≤ ∑ i, θ i * c i e

private theorem separate (c : I → E → ℝ) (h : Adaptive G c) :
    ∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
      ∀ q, Circulation G q → 0 ≤ ∑ i, θ i * (q ⬝ᵥ c i) := by
  classical
  let U := {x : I → ℝ | ∃ q, Circulation G q ∧ ∀ i, x i < -(q ⬝ᵥ c i)}
  have op : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨q, hq, hx⟩
    refine ⟨⋂ i, {y : I → ℝ | y i < -(q ⬝ᵥ c i)}, ?_,
      isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i) continuous_const),
      Set.mem_iInter.mpr hx⟩
    exact fun y hy => ⟨q, hq, Set.mem_iInter.mp hy⟩
  have cv : Convex ℝ U := by
    rintro x ⟨p, hp, hx⟩ y ⟨q, hq, hy⟩ a b ha hb hab
    refine ⟨a • p + b • q, ⟨fun e => add_nonneg (mul_nonneg ha (hp.1 e))
      (mul_nonneg hb (hq.1 e)), fun v => ?_⟩, fun i => ?_⟩
    · simp [add_dotProduct, smul_dotProduct, hp.2, hq.2]
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add_rev, ← mul_neg, add_comm]
    rcases ha.eq_or_lt with h0 | h0
    · subst a
      simp_all only [zero_add, zero_mul, one_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) h0)
      (mul_le_mul_of_nonneg_left (hy i).le hb)
  have hz : (0 : I → ℝ) ∉ U := by
    rintro ⟨q, hq, hn⟩
    obtain ⟨i, hi⟩ := h q hq
    exact (not_lt.mpr (neg_nonpos.mpr hi)) (hn i)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point cv op hz
  rw [map_zero] at hf
  have hzero : Circulation G 0 := ⟨fun _ => le_rfl, fun _ => zero_dotProduct _⟩
  have h1 : 0 < f 1 := by
    have ht := hf (-1) ⟨0, hzero, fun i => by simp⟩
    simpa using ht
  have weak (x : I → ℝ) (q : E → ℝ) (hq : Circulation G q)
      (hx : ∀ i, x i ≤ -(q ⬝ᵥ c i)) : f x ≤ 0 := by
    by_contra! ht
    let a := f x / f 1
    have ha : 0 < a := div_pos ht h1
    have hh := hf (x - a • 1) ⟨q, hq, fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (sub_lt_self _ ha) (hx i)⟩
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne', sub_self] at hh
    exact lt_irrefl _ hh
  let w (i : I) := f (Pi.single i 1)
  have repr (x : I → ℝ) : ∑ i, w i * x i = f x := by
    have he : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
      ext j
      simp [Pi.single_apply]
    calc
      _ = f (∑ i, x i • (Pi.single i 1 : I → ℝ)) := by
        simp [map_sum, w, mul_comm]
      _ = _ := congrArg f he
  refine ⟨fun i => w i / f 1, fun i => div_nonneg ?_ h1.le, ?_, fun q hq => ?_⟩
  · have hw := weak (-Pi.single i 1) 0 hzero (fun j => by
      simp [Pi.single_apply]; split <;> norm_num)
    rwa [map_neg, neg_nonpos] at hw
  · have hs := repr 1
    simp only [Pi.one_apply, mul_one] at hs
    rw [← sum_div, hs, div_self h1.ne']
  · simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, repr (fun i => q ⬝ᵥ c i)]
    have hn := weak (-(fun i => q ⬝ᵥ c i)) q hq (fun _ => le_rfl)
    rw [map_neg, neg_nonpos] at hn
    exact div_nonneg hn h1.le

theorem reverse_minimax [Nonempty V] (hs : Strong G) (c : I → E → ℝ) :
    Adaptive G c ↔ Mixed G c := by
  have expand (q : E → ℝ) (θ : I → ℝ) :
      q ⬝ᵥ (fun e => ∑ i, θ i * c i e) = ∑ i, θ i * (q ⬝ᵥ c i) := by
    simp only [dotProduct, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  constructor
  · intro h
    obtain ⟨θ, hp, hn, ht⟩ := separate G c h
    exact ⟨θ, hp, hn, potential_of_circulations G hs _ (fun q hq => by
      rw [expand]; exact ht q hq)⟩
  rintro ⟨θ, hp, hn, φ, hh⟩ q hq
  have h : 0 ≤ q ⬝ᵥ (fun e => ∑ i, θ i * c i e) := by
    rw [← hq.2 φ]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hh e) (hq.1 e)
  rw [expand] at h
  by_contra! hneg
  have hex : ∃ i, 0 < θ i := by
    by_contra! he
    have := sum_nonpos (s := univ) (fun i _ => he i)
    linarith
  obtain ⟨i, hi⟩ := hex
  exact (not_lt.mpr h) (sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (hp j) (hneg j).le) ⟨i, mem_univ i, mul_neg_of_pos_of_neg hi (hneg i)⟩)

end FormalChemResearch.FancherHorowitz
