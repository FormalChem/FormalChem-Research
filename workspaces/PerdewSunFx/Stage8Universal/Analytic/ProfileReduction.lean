import Mathlib
import Stage8Universal.Core.IntegerDefs

noncomputable section
namespace Stage8Universal.Profile
open MeasureTheory Set Stage8Universal.Core
set_option maxHeartbeats 1200000

def node (a : ℕ) : ℝ := a / (U : ℝ)

theorem node_lt {a b : ℕ} (h : a < b) : node a < node b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num [U])

@[simp] theorem node_zero : node 0 = 0 := by simp [node]

def quintic (p : Piece) (x : ℝ) : ℝ :=
  (p.c0*(1-x)^5 + 5*p.c1*x*(1-x)^4 + 10*p.c2*x^2*(1-x)^3 +
   10*p.c3*x^3*(1-x)^2 + 5*p.c4*x^4*(1-x) + p.c5*x^5) / V

def segment (a : ℕ) (p : Piece) (t : ℝ) :=
  quintic p ((t - node a) / (node p.right - node a))

def H (M : ℝ) : ℕ → List Piece → ℝ → ℝ
  | _, [], t => M / t^3
  | a, p :: ps, t =>
    if t < node p.right then segment a p t
    else if t = node p.right then max (segment a p t) (H M p.right ps t)
    else H M p.right ps t

def g (M : ℝ) (ps : List Piece) (x : ℝ) :=
  let t := 1/(3*x)
  t^3 * H M 0 ps t

theorem knot (M : ℝ) (a : ℕ) (p : Piece) (ps : List Piece) :
    H M a (p :: ps) (node p.right) =
      max (segment a p (node p.right)) (H M p.right ps (node p.right)) := by simp [H]

theorem quintic_floor (p : Piece) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    (p.floor : ℝ) / V ≤ quintic p x := by
  have h := sub_nonneg.mpr hy
  have hf : (p.floor : ℝ) ≤ p.c0 ∧ (p.floor : ℝ) ≤ p.c1 ∧ (p.floor : ℝ) ≤ p.c2 ∧
      (p.floor : ℝ) ≤ p.c3 ∧ (p.floor : ℝ) ≤ p.c4 ∧ (p.floor : ℝ) ≤ p.c5 := by
    simp only [Piece.floor, Nat.cast_min]
    simp only [← le_min_iff, le_refl]
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hf
  unfold quintic
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    (p.floor : ℝ) = p.floor*(1-x)^5 + 5*p.floor*x*(1-x)^4 + 10*p.floor*x^2*(1-x)^3 +
        10*p.floor*x^3*(1-x)^2 + 5*p.floor*x^4*(1-x) + p.floor*x^5 := by ring
    _ ≤ _ := by gcongr

theorem segment_floor {a : ℕ} {p : Piece} {t : ℝ} (ha : a < p.right)
    (ht : node a ≤ t) (hu : t ≤ node p.right) :
    (p.floor : ℝ) / V ≤ segment a p t := by
  have hd := sub_pos.mpr (node_lt ha)
  exact quintic_floor p (div_nonneg (sub_nonneg.mpr ht) hd.le)
    ((div_le_one hd).mpr (sub_le_sub_right hu _))

private theorem unit_integral (p : Piece) :
    (∫ x in (0:ℝ)..1, quintic p x) = (p.total : ℝ) / (6 * V) := by
  let f (x : ℝ) := (p.c0*x + (-5*p.c0+5*p.c1)*x^2/2 +
    (10*p.c0-20*p.c1+10*p.c2)*x^3/3 + (-10*p.c0+30*p.c1-30*p.c2+10*p.c3)*x^4/4 +
    (5*p.c0-20*p.c1+30*p.c2-20*p.c3+5*p.c4)*x^5/5 +
    (- (p.c0 : ℝ)+5*p.c1-10*p.c2+10*p.c3-5*p.c4+p.c5)*x^6/6) / (V : ℝ)
  have hd (x : ℝ) (_ : x ∈ uIcc (0:ℝ) 1) : HasDerivAt f (quintic p x) x := by
    unfold f
    convert! (show HasDerivAt _ _ x from
      (((((((hasDerivAt_id' x).const_mul (p.c0 : ℝ)).add
        ((((hasDerivAt_id' x).pow 2).const_mul (-5*p.c0+5*(p.c1:ℝ))).div_const 2)).add
        ((((hasDerivAt_id' x).pow 3).const_mul (10*p.c0-20*p.c1+10*(p.c2:ℝ))).div_const 3)).add
        ((((hasDerivAt_id' x).pow 4).const_mul (-10*p.c0+30*p.c1-30*p.c2+10*(p.c3:ℝ))).div_const 4)).add
        ((((hasDerivAt_id' x).pow 5).const_mul (5*p.c0-20*p.c1+30*p.c2-20*p.c3+5*(p.c4:ℝ))).div_const 5)).add
        ((((hasDerivAt_id' x).pow 6).const_mul (-(p.c0:ℝ)+5*p.c1-10*p.c2+10*p.c3-5*p.c4+p.c5)).div_const 6)).div_const (V:ℝ)) using 1
    norm_num [quintic]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (quintic p) by unfold quintic; fun_prop).intervalIntegrable _ _)]
  simp only [f, Piece.total, Nat.cast_add]
  ring

theorem segment_integral {a : ℕ} {p : Piece} (ha : a < p.right) :
    (∫ t in Ioc (node a) (node p.right), segment a p t) =
      ((p.right-a : ℕ) : ℝ) * p.total / (6*U*V) := by
  have hd := sub_pos.mpr (node_lt ha)
  rw [← intervalIntegral.integral_of_le (node_lt ha).le]
  have e := intervalIntegral.integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (segment a p) hd.ne' (node a)
  have eq : (fun x => segment a p ((node p.right-node a)*x+node a)) = quintic p := by
    funext x
    unfold segment
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hd.ne']
  rw [eq, unit_integral, mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul,
    ← div_eq_inv_mul, eq_div_iff hd.ne'] at e
  rw [← e, Nat.cast_sub ha.le]
  unfold node
  ring

theorem knot_lower {l r M : ℝ} {a : ℕ} {p : Piece} {ps : List Piece}
    (hl : l ≤ segment a p (node p.right)) (hr : r ≤ H M p.right ps (node p.right)) :
    min l r ≤ segment a p (node p.right) ∧ min l r ≤ H M p.right ps (node p.right) ∧
      min l r ≤ H M a (p :: ps) (node p.right) := by
  rw [knot]
  exact ⟨min_le_of_left_le hl, min_le_of_right_le hr, le_max_of_le_left (min_le_of_left_le hl)⟩

theorem H_integral {T m d a : ℕ} {ps : List Piece} (M : ℝ)
    (hT : 0 < T) (ho : ordered T m d a ps = true) :
    IntegrableOn (H M a ps) (Ioi (node a)) ∧
    (∫ t in Ioi (node a), H M a ps t) =
      (mass a ps : ℝ) / (6*U*V) + M/(2*node T^2) := by
  induction ps generalizing a with
  | nil =>
    simp only [ordered, beq_iff_eq] at ho
    subst a
    have ht : 0 < node T := by simpa using node_lt hT
    have he : EqOn (H M T []) (fun t => M * t^(-3 : ℝ)) (Ioi (node T)) := by
      intro t h
      dsimp only
      rw [H, Real.rpow_neg (ht.trans h).le, Real.rpow_ofNat, div_eq_mul_inv]
    constructor
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ht).const_mul M) he.symm measurableSet_Ioi
    · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num) ht, show (-3:ℝ)+1 = -2 by norm_num,
        Real.rpow_neg ht.le, Real.rpow_ofNat, mass, Nat.cast_zero]
      ring
  | cons p ps ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
    have ha := ho.1.1
    have hab := node_lt ha
    obtain ⟨hi, he⟩ := ih ho.2
    have ea : H M a (p :: ps) =ᵐ[volume.restrict (Ioc (node a) (node p.right))] segment a p := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [H, ite_eq_left ht.2]
    have eb : EqOn (H M a (p :: ps)) (H M p.right ps) (Ioi (node p.right)) := by
      intro t ht
      rw [H, ite_eq_right (not_lt.mpr (le_of_lt ht)), ite_eq_right (ne_of_gt ht)]
    have ha' : IntegrableOn (H M a (p :: ps)) (Ioc (node a) (node p.right)) :=
      ((show Continuous (segment a p) by unfold segment quintic; fun_prop).integrableOn_Icc
        (a := node a) (b := node p.right) |>.mono_set Ioc_subset_Icc_self).congr_fun_ae ea.symm
    have hb' := hi.congr_fun eb.symm measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hab.le]
    refine ⟨ha'.union hb', ?_⟩
    have dis : Disjoint (Ioc (node a) (node p.right)) (Ioi (node p.right)) :=
      disjoint_left.mpr fun _ h k => not_lt.mpr h.2 k
    rw [setIntegral_union dis
      measurableSet_Ioi ha' hb', integral_congr_ae ea, setIntegral_congr_fun measurableSet_Ioi eb,
      he, segment_integral ha, mass, Nat.cast_add, Nat.cast_mul]
    ring


def objective (T : ℕ) (M : ℝ) (ps : List Piece) : ℝ :=
  (mass 0 ps : ℝ) / massDen + M/(18 * (node T)^2)

theorem g_integral {T m d : ℕ} {ps : List Piece} (M : ℝ)
    (hT : 0 < T) (ho : ordered T m d 0 ps = true) :
    (∫ x in Ioi (0:ℝ), x * g M ps x) = objective T M ps := by
  have hi := (H_integral M hT ho).2
  rw [node_zero] at hi
  let f (x : ℝ) := x * g M ps x
  have e := integral_comp_mul_left_Ioi f 0 (b := 1/3) (by norm_num)
  rw [mul_zero, smul_eq_mul, ← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)] at e
  have h : EqOn (fun x : ℝ => (|(-1:ℝ)| * x ^ ((-1:ℝ)-1)) • f (1/3 * x^(-1:ℝ)))
      (fun x => H M 0 ps x / 3) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [f, g]
    rw [show (-1:ℝ)-1 = -2 by norm_num, Real.rpow_neg hx'.le, Real.rpow_ofNat,
      Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one,
      show 1/(3*(1/3*x⁻¹)) = x by field_simp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_div, hi] at e
  change (∫ x in Ioi 0, f x) = _
  unfold objective massDen
  push_cast
  norm_num [U,V] at e ⊢
  linear_combination (norm := ring_nf) -e/3

end Stage8Universal.Profile
