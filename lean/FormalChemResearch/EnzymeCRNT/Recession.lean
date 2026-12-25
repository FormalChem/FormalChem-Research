module

public import FormalChemResearch.EnzymeCRNT.Faces

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

open Filter Topology Set

namespace Sextic

def along (s v : Sextic) (t : ℝ) : Sextic :=
  ⟨s.c₁+t*v.c₁,s.c₂+t*v.c₂,s.c₃+t*v.c₃,s.c₄+t*v.c₄,s.p₅+t*v.p₅,s.p₆+t*v.p₆⟩

def evenPart (v : Sextic) (u : ℝ) := v.p₆ - v.c₄*u + v.c₂*u^2

def rayD (v : Sextic) := v.c₄*(v.c₂*v.c₃-v.c₁*v.c₄) - v.p₅*v.c₂^2

def rayH (v : Sextic) (n : ℝ) :=
  let d := v.p₆ - n
  (v.c₄*v.p₅ - v.c₃*d)*(v.c₂*v.c₃-v.c₁*v.c₄) - (v.c₂*v.p₅-v.c₁*d)^2

def Regular (s : Sextic) := 0 < s.c₁ ∧ 0 < s.c₃ ∧ 0 < s.p₅ ∧ s.Stable

variable {s v : Sextic}

theorem Regular.roots (h : s.Regular) :
    s.c₃ = s.c₁*(s.lower+s.upper) ∧ s.p₅ = s.c₁*s.lower*s.upper ∧
    s.lower < s.upper ∧ s.R s.lower < 0 ∧ 0 < s.R s.upper := by
  obtain ⟨a,c,e,hs⟩ := h
  obtain ⟨ht,hp⟩ := s.vieta a (discriminant_nonneg hs a)
  exact ⟨ht,hp,(interlace hs a c e).2⟩

theorem Regular.root (h : s.Regular) : s.Q s.upper = 0 := by
  obtain ⟨a,b,_⟩ := h.roots
  unfold Q
  rw [a,b]
  ring

theorem Regular.direction (h : s.Regular) (z : ℝ) (hz : s.Q z = 0) :
    2*s.c₁*z-s.c₃ ≠ 0 ∧ (0 < 2*s.c₁*z-s.c₃ ↔ z = s.upper) := by
  obtain ⟨a,b,c,_⟩ := h.roots
  have e : s.c₁*((z-s.lower)*(z-s.upper)) = 0 := by
    unfold Q at hz
    rw [a,b] at hz
    linarith
  have g := mul_lt_mul_of_pos_left c h.1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h.1.ne') with he|he
  · rw [sub_eq_zero.mp he]
    exact ⟨by linarith,iff_of_false (by linarith) c.ne⟩
  · rw [sub_eq_zero.mp he]
    exact ⟨by linarith,iff_of_true (by linarith) rfl⟩

theorem fixed_upper (hs : s.Regular) (hq : v.Q s.upper = 0)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, (s.along v r).Regular) :
    (s.along v t).upper = s.upper := by
  have root (r : ℝ) : (s.along v r).Q s.upper = 0 := by
    have he := hs.root
    unfold Q along at *
    dsimp only
    linear_combination he + r*hq
  let f (r : ℝ) := 2*(s.c₁+r*v.c₁)*s.upper-(s.c₃+r*v.c₃)
  have h₀ : 0 < f 0 := by simpa [f] using ((hs.direction _ hs.root).2.mpr rfl)
  apply Eq.symm
  apply ((h t (right_mem_Icc.mpr ht)).direction _ (root t)).2.mp
  change 0 < f t
  by_contra! hn
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' ht (show ContinuousOn f _ by
    unfold f; fun_prop) ⟨hn,h₀.le⟩
  exact ((h r hr).direction _ (root r)).1 he

-- Normalizing the lower root by the affine leading coefficient gives
-- the complementary root c₃/c₁ - u on the limiting quadratic.
theorem ray_sign (hs : s.Regular) (ha : 0 < v.c₁) (hq : v.Q s.upper = 0)
    (h : ∀ t : ℝ, 0 ≤ t → (s.along v t).Regular) :
    0 ≤ v.p₅ ∧ v.evenPart (v.c₃/v.c₁-s.upper) ≤ 0 ∧ 0 ≤ v.evenPart s.upper := by
  have limit (a b : ℝ) : Tendsto (fun t : ℝ => (a+t*b)/t) atTop (𝓝 b) := by
    have he := (tendsto_const_nhds (x := a) |>.div_atTop tendsto_id (α := ℝ))
    have ht := he.add_const b
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [id_eq]
    field_simp
  have hu (t : ℝ) (ht : 0 ≤ t) := fixed_upper hs hq ht (fun r hr => h r hr.1)
  have hl : Tendsto (fun t => (s.along v t).lower) atTop (𝓝 (v.c₃/v.c₁-s.upper)) := by
    apply (((limit s.c₃ v.c₃).div (limit s.c₁ v.c₁) ha.ne').sub_const s.upper).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ ht.ne']
    change (s.along v t).c₃/(s.along v t).c₁-s.upper = _
    rw [(h t ht.le).roots.1,mul_div_cancel_left₀ _ (h t ht.le).1.ne',hu t ht.le]
    ring
  have he {z : ℝ → ℝ} {l : ℝ} (hz : Tendsto z atTop (𝓝 l)) :
      Tendsto (fun t => (s.along v t).R (z t)/t) atTop (𝓝 (v.evenPart l)) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hr := (((limit s.p₆ v.p₆).sub ((limit s.c₄ v.c₄).mul hz)).add
      ((limit s.c₂ v.c₂).mul (hz.pow 2))).sub (hi.mul (hz.pow 3))
    rw [zero_mul,sub_zero] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [R,along]
    field_simp
  refine ⟨ge_of_tendsto (limit s.p₅ v.p₅) ?_,le_of_tendsto (he hl) ?_,
    ge_of_tendsto (he tendsto_const_nhds) ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (h t ht.le).2.2.1.le ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonpos_of_nonpos_of_nonneg (h t ht.le).roots.2.2.2.1.le ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← hu t ht.le]
    exact div_nonneg (h t ht.le).roots.2.2.2.2.le ht.le

theorem ray_bound (hs : s.Regular) (ha : 0 < v.c₁) (hq : v.Q s.upper = 0)
    (h : ∀ t : ℝ, 0 ≤ t → (s.along v t).Regular)
    {n : ℝ} (hb : 6*n ≤ v.p₆) (hc : 0 ≤ v.rayD ∨ 0 ≤ v.rayH n) :
    n ≤ v.evenPart s.upper := by
  obtain ⟨he,hl,hu⟩ := ray_sign hs ha hq h
  let l := v.c₃/v.c₁-s.upper
  have ht : v.c₃ = v.c₁*(l+s.upper) := by unfold l; field_simp; ring
  have hp : v.p₅ = v.c₁*l*s.upper := by
    unfold Q at hq
    rw [ht] at hq
    linarith
  have eq (k : ℝ) : v.rayH k =
      -(v.c₁^2)*(v.evenPart l-k)*(v.evenPart s.upper-k) := by
    unfold rayH evenPart
    rw [ht,hp]
    ring
  by_contra! hn
  have neg (k : ℝ) (hk : n ≤ k) : v.rayH k < 0 := by
    rw [eq]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity))
      (sub_neg.mpr (hl.trans_lt ((hu.trans_lt hn).trans_le hk)))) (sub_neg.mpr (hn.trans_le hk))
  rcases hc with hd|hh
  · have iden : v.rayH v.p₆ = v.p₅*v.rayD := by unfold rayH rayD; ring
    exact (neg _ (by linarith : n ≤ v.p₆)).not_ge (iden.symm ▸ mul_nonneg he hd)
  · exact (neg n le_rfl).not_ge hh
