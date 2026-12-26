module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.RowSemantics

@[expose] public section
set_option warningAsError false

/-! Axial separation on the Route-S2 sections with three or more contacts.
We use squared distances and a slightly enlarged contact region. -/

open LJ8SoundnessKernel Finset
namespace Pure3DLJ8
noncomputable section

def Shortest (X : Config 8) : Prop := ∀ i j, i ≠ j → axis X ≤ sqDist X i j

def Contact (d a b : ℝ) : Prop := a ≤ 95/100 ∧ proj d a b ≤ -d/5

def Contacts (X : Config 8) : Finset (Fin 6) := by
  classical
  exact univ.filter fun k => Contact (axis X) (leftQ X k) (rightQ X k) ∨
    Contact (axis X) (rightQ X k) (leftQ X k)

def field (d a b : ℝ) := bond 2 (5/2) d a b + bond 2 (5/2) d b a

theorem general_bond {d a b : ℝ} (t : Triangle d a b) :
    -13/8 ≤ bond 2 (5/2) d a b := by
  rcases le_total a 1 with ha|ha
  · have h := div_le_div_of_nonneg_right t.projection.1 (t.pos.trans_le t.da).le
    rw [neg_div,div_self (t.pos.trans_le t.da).ne'] at h
    have hv : 0 ≤ vir a := by
      have hu : 1 ≤ a⁻¹^3 := by simpa using inv_cube (t.pos.trans_le t.da) ha
      unfold vir
      linarith only [mul_nonneg (by linarith : 0 ≤ a⁻¹^3) (sub_nonneg.mpr hu)]
    have e := mul_nonneg (sub_nonneg.mpr h) hv
    unfold bond shift force vir
    unfold vir at e
    linarith only [e,sq_nonneg (a⁻¹^3-3/2)]
  have e := rowCheck_sound (d := d) (a := a) (b := b) (l := 1) (h := 7) (p := 1/2)
    (w := 5/2) (g := -13/8) (by push_cast; exact ha) (by push_cast; exact t.capA)
    (.inr (by norm_num)) t.db (by decide +kernel)
  push_cast at e
  exact e

theorem outward_bond {d a b : ℝ} (t : Triangle d a b) (hz : proj d a b ≤ 0) :
    -4/3 ≤ bond 2 (5/2) d a b := by
  have ap := t.pos.trans_le t.da
  have h := div_le_div_of_nonneg_right t.projection.1 ap.le
  rw [neg_div,div_self ap.ne'] at h
  have hp := div_nonpos_of_nonpos_of_nonneg hz ap.le
  rcases le_total 0 (vir a) with hv|hv
  · have e := mul_nonneg (sub_nonneg.mpr h) hv
    unfold bond shift force vir
    unfold vir at e
    linarith only [e,sq_nonneg (a⁻¹^3-3/2)]
  have e := mul_nonneg_of_nonpos_of_nonpos hp hv
  unfold bond shift force
  linarith only [e,sq_nonneg (3*a⁻¹^3-2)]

theorem inward_bond {d a b : ℝ} (t : Triangle d a b) (hz : 0 ≤ proj d a b) :
    -4/3 - 11/20*proj d a b ≤ bond 2 (5/2) d a b := by
  have ap := t.pos.trans_le t.da
  have h : -(11/50)*a ≤ vir a := by
    unfold vir
    rcases le_total (57/50) a with ha|ha
    · linarith only [ha,sq_nonneg (a⁻¹^3-1/2)]
    by_cases h1 : a ≤ 1
    · have hu : 1 ≤ a⁻¹^3 := by simpa using inv_cube ap h1
      linarith only [ap,mul_nonneg (by linarith : 0 ≤ a⁻¹^3) (sub_nonneg.mpr hu)]
    have hu : 674/1000 ≤ a⁻¹^3 := le_trans (by norm_num) (inv_cube ap ha)
    linarith only [h1,hu,sq_nonneg (a⁻¹^3-674/1000)]
  have e := mul_le_mul_of_nonneg_left ((le_div_iff₀ ap).mpr h) hz
  rw [← mul_div_assoc, mul_comm (proj d a b) (vir a), mul_div_assoc] at e
  unfold bond shift force
  linarith only [e,sq_nonneg (3*a⁻¹^3-2)]

theorem field_lower {d a b : ℝ} (t : Triangle d a b) (hd : d ≤ (9013/10000)^2) :
    -312/100 ≤ field d a b := by
  unfold field
  rcases le_total (proj d a b) 0 with ha|ha
  · linarith only [outward_bond t ha,general_bond t.swap]
  rcases le_total (proj d b a) 0 with hb|hb
  · linarith only [outward_bond t.swap hb,general_bond t]
  have he : proj d a b + proj d b a = d := by unfold proj; ring
  linarith only [he,hd,inward_bond t ha,inward_bond t.swap hb]

theorem contact_cell {d a b : ℝ} (t : Triangle d a b) (hd : 77/100 ≤ d)
    (h : Contact d a b) (p l x y : ℚ) (hp : (p:ℝ)*a ≤ proj d a b) (hl : (l:ℝ) ≤ b)
    (test : rowCheck (77/100) (95/100) p (5/2) x = true ∧
      rowCheck l 7 (1/2) (5/2) y = true ∧ 1 ≤ l ∧ -3/2 ≤ x+y) :
    -3/2 ≤ field d a b := by
  have e := rowCheck_sound (a := a) (by push_cast; exact hd.trans t.da)
    (by push_cast; exact h.1) (.inl hp) t.db test.1
  have f := rowCheck_sound (a := b) hl (by push_cast; exact t.capB)
    (.inr (by exact_mod_cast test.2.2.1)) t.da test.2.1
  push_cast at e f
  exact le_trans (by exact_mod_cast test.2.2.2) (add_le_add e f)

theorem contact_lower {d a b : ℝ} (t : Triangle d a b) (hd : 77/100 ≤ d)
    (h : Contact d a b) : -3/2 ≤ field d a b := by
  have ha := t.da
  have hh := h.2
  unfold proj at hh
  rcases le_total (-(3/10)*a) (proj d a b) with h1|h1
  · apply contact_cell t hd h (-3/10) (1848/1000) (-74/100) (-74/100)
    · push_cast; linarith
    · push_cast; linarith
    · decide +kernel
  unfold proj at h1
  rcases le_total (-(45/100)*a) (proj d a b) with h2|h2
  · apply contact_cell t hd h (-45/100) 2 (-82/100) (-6/10)
    · push_cast; linarith
    · push_cast; linarith
    · decide +kernel
  unfold proj at h2
  rcases le_total (-(65/100)*a) (proj d a b) with h3|h3
  · apply contact_cell t hd h (-65/100) (223/100) (-91/100) (-45/100)
    · push_cast; linarith
    · push_cast; linarith
    · decide +kernel
  unfold proj at h3
  apply contact_cell t hd h (-1) (254/100) (-113/100) (-31/100)
  · simpa using t.projection.1
  · push_cast; linarith
  · decide +kernel

theorem axial_estimate {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) (hd : axis X ≤ (9013/10000)^2)
    (S : Finset (Fin 6)) (hc : ∀ k ∈ S, -3/2 ≤ field (axis X) (leftQ X k) (rightQ X k)) :
    4/3 * (-3267/257) + (8*(axis X)⁻¹^6-9*(axis X)⁻¹^3) +
      6*(-312/100) + S.card*(162/100:ℝ) ≤ U8 := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin 6)))
    (f := fun k => -312/100 + if k ∈ S then (162/100 : ℝ) else 0)
    (g := fun k => field (axis X) (leftQ X k) (rightQ X k)) (by
      intro k _
      by_cases h : k ∈ S
      · rw [ite_eq_left h]; linarith only [hc k h]
      rw [ite_eq_right h,add_zero]
      exact field_lower (Triangle.of_axis X hf he hm k) hd)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have h := (hs.two_center hf 2 (5/2) (by norm_num)).trans he
  unfold field at hsum
  unfold shift vir at h
  unfold bond at hsum h
  linarith only [hsum,h]

theorem shortest_gt_078 {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) : 78/100 < axis X := by
  by_contra! hd
  have e := axial_estimate hs hf he hm (hd.trans (by norm_num)) ∅ (by simp)
  have u : 2107/1000 ≤ (axis X)⁻¹^3 :=
    le_trans (by norm_num) (inv_cube (hf 0 1 (by decide)) hd)
  simp only [U8,card_empty,Nat.cast_zero,zero_mul,add_zero] at e
  linarith only [e,u,sq_nonneg ((axis X)⁻¹^3-2107/1000)]

/-- The enlarged contact set includes every Route-S2 contact. All tasks with
at least three distinct contacts are excluded by a single inequality. -/
theorem separation_three_contacts {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8) (hm : Shortest X) (hc : 3 ≤ (Contacts X).card) :
    (9013/10000 : ℝ)^2 < axis X := by
  by_contra! hd
  classical
  have hlo : 77/100 ≤ axis X := by linarith only [shortest_gt_078 hs hf he hm]
  have e := axial_estimate hs hf he hm hd (Contacts X) (by
    intro k hk
    have t := Triangle.of_axis X hf he hm k
    rcases (mem_filter.mp hk).2 with h|h
    · exact contact_lower t hlo h
    simpa only [field,add_comm] using contact_lower t.swap hlo h)
  have u : 18654/10000 ≤ (axis X)⁻¹^3 :=
    le_trans (by norm_num) (inv_cube (hf 0 1 (by decide)) hd)
  have hc' : (3:ℝ) ≤ (Contacts X).card := by exact_mod_cast hc
  unfold U8 at e
  linarith only [hc',e,u,sq_nonneg ((axis X)⁻¹^3-18654/10000)]

end
end Pure3DLJ8
