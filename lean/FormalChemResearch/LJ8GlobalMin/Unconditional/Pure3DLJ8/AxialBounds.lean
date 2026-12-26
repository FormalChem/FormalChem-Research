module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Star

@[expose] public section
set_option warningAsError false

/-! Bounds for the two distinguished particles and the four remaining
particles. The second multiplier adds the axial force on each contact. -/

open LJ8SoundnessKernel
namespace Pure3DLJ8
noncomputable section

def adjusted (d a b : ℝ) := bond 2 (5/2) d a b + bond 2 (45/2) d b a
def middle (d a b : ℝ) := bond 2 (25/2) d a b + bond 2 (25/2) d b a

theorem double_cell {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d)
    (h : Deep d a b) (p l x y z : ℚ) (hp : (p:ℝ)*a ≤ proj d a b) (hl : (l:ℝ) ≤ b)
    (test : rowCheck (78/100) (95/100) p (5/2) x = true ∧
      rowCheck l 7 (1/2) (5/2) y = true ∧ rowCheck l 7 (1/2) (45/2) z = true ∧
      1 ≤ l ∧ -135/100 ≤ x+y ∧ -5/2 ≤ x+z) :
    -135/100 ≤ field d a b ∧ -5/2 ≤ adjusted d a b := by
  obtain ⟨tx,ty,tz,lo,hxy,hxz⟩ := test
  have ex := rowCheck_sound (a := a) (by push_cast; exact hd.le.trans t.da)
    (by push_cast; exact h.1) (.inl hp) t.db tx
  have ey := rowCheck_sound (a := b) hl (by push_cast; exact t.capB)
    (.inr (by exact_mod_cast lo)) t.da ty
  have ez := rowCheck_sound (a := b) hl (by push_cast; exact t.capB)
    (.inr (by exact_mod_cast lo)) t.da tz
  push_cast at ex ey ez
  exact ⟨le_trans (by exact_mod_cast hxy) (add_le_add ex ey),
    le_trans (by exact_mod_cast hxz) (add_le_add ex ez)⟩

theorem deep_bounds {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d) (h : Deep d a b) :
    -135/100 ≤ field d a b ∧ -5/2 ≤ adjusted d a b := by
  have ha := t.da
  have h0 := h.2
  unfold proj at h0
  rcases le_total (-33/100*a) (proj d a b) with h1|h1
  · apply double_cell t hd h (-33/100) (1248/625) (-745/1000) (-593/1000) (-1691/1000)
    · push_cast; exact h1
    · push_cast; linarith only [ha,hd,h0]
    · decide +kernel
  unfold proj at h1
  rcases le_total (-42/100*a) (proj d a b) with h2|h2
  · apply double_cell t hd h (-42/100) (5187/2500) (-789/1000) (-535/1000) (-1529/1000)
    · push_cast; exact h2
    · push_cast; linarith only [ha,hd,h1]
    · decide +kernel
  unfold proj at h2
  rcases le_total (-55/100*a) (proj d a b) with h3|h3
  · apply double_cell t hd h (-55/100) (2769/1250) (-852/1000) (-448/1000) (-1283/1000)
    · push_cast; exact h3
    · push_cast; linarith only [ha,hd,h2]
    · decide +kernel
  unfold proj at h3
  rcases le_total (-70/100*a) (proj d a b) with h4|h4
  · apply double_cell t hd h (-70/100) (1209/500) (-924/1000) (-351/1000) (-1008/1000)
    · push_cast; exact h4
    · push_cast; linarith only [ha,hd,h3]
    · decide +kernel
  unfold proj at h4
  rcases le_total (-85/100*a) (proj d a b) with h5|h5
  · apply double_cell t hd h (-85/100) (663/250) (-997/1000) (-270/1000) (-777/1000)
    · push_cast; exact h5
    · push_cast; linarith only [ha,hd,h4]
    · decide +kernel
  unfold proj at h5
  apply double_cell t hd h (-100/100) (1443/500) (-1125/1000) (-212/1000) (-610/1000)
  · norm_num; exact t.projection.1
  · push_cast; linarith only [ha,hd,h5]
  · decide +kernel

theorem outside_lower {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d)
    (hz : proj d a b ≤ -(28/100)*d) : -182/100 ≤ field d a b := by
  rcases le_total a (95/100) with ha|ha
  · exact le_trans (by norm_num) (contact_lower t (by linarith) ⟨ha,by linarith⟩)
  have hn : proj d a b ≤ 0 := by linarith
  unfold proj at hz
  have e := rowCheck_sound (d := d) (a := b) (b := a) (l := 216/100) (h := 7) (p := 1/2)
    (w := 5/2) (g := -48/100) (by push_cast; linarith) (by push_cast; exact t.capB)
    (.inr (by norm_num)) t.da (by decide +kernel)
  push_cast at e
  unfold field
  linarith only [outward_bond t hn,e]

theorem virial_linear {a : ℝ} (ap : 0 < a) : -(214/1000)*a ≤ vir a := by
  unfold vir
  rcases le_total (117/100) a with ha|ha
  · linarith only [ha,sq_nonneg (a⁻¹^3-1/2)]
  rcases le_total (111/100) a with h1|h1
  · have hu : 624/1000 ≤ a⁻¹^3 := le_trans (by norm_num) (inv_cube ap ha)
    linarith only [h1,hu,sq_nonneg (a⁻¹^3-624/1000)]
  rcases le_total 1 a with h2|h2
  · have hu : 73/100 ≤ a⁻¹^3 := le_trans (by norm_num) (inv_cube ap h1)
    linarith only [h2,hu,sq_nonneg (a⁻¹^3-73/100)]
  have hu : 1 ≤ a⁻¹^3 := by simpa using inv_cube ap h2
  linarith only [ap,mul_nonneg (by linarith : 0 ≤ a⁻¹^3) (sub_nonneg.mpr hu)]

theorem projected_lower {d a z : ℝ} (ap : 0 < a) (hd : d ≤ (9013/10000)^2)
    (hz : 0 ≤ z) (hu : z ≤ 2/5*a + 5/8*d) : -21/100 ≤ z/a * vir a := by
  have h : -(214/1000) ≤ vir a/a := (le_div_iff₀ ap).mpr (virial_linear ap)
  have v : -1/4 ≤ vir a := by unfold vir; linarith only [sq_nonneg (a⁻¹^3-1/2)]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  rcases le_total 0 (vir a/a) with e|e
  · exact le_trans (by norm_num) (mul_nonneg hz e)
  have b : z ≤ 2/5*a+51/100 := by linarith
  have he := mul_le_mul_of_nonpos_right b e
  have eq : a*(vir a/a) = vir a := by field_simp
  linarith only [v,h,he,eq]

theorem positive_row {d a b : ℝ} (t : Triangle d a b) (hz : 0 ≤ proj d a b) :
    -4/3 - (25/2)*(214/1000)*proj d a b ≤ bond 2 (25/2) d a b := by
  have ap := t.pos.trans_le t.da
  have e := mul_le_mul_of_nonneg_left ((le_div_iff₀ ap).mpr (virial_linear ap)) hz
  rw [← mul_div_assoc, mul_comm (proj d a b) (vir a), mul_div_assoc] at e
  unfold bond shift force
  linarith only [e,sq_nonneg (3*a⁻¹^3-2)]

theorem negative_row {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d)
    (hl : -(28/100)*d ≤ proj d a b) (hz : proj d a b ≤ 0) :
    -491/100 ≤ middle d a b := by
  have ha := t.da
  have hb : 156/100 ≤ b := by unfold proj at hz; linarith
  have e := rowCheck_sound (d := d) (a := b) (b := a) (l := 156/100) (h := 7) (p := 1/2)
    (w := 25/2) (g := -21/10) (by push_cast; exact hb) (by push_cast; exact t.capB)
    (.inr (by norm_num)) t.da (by decide +kernel)
  push_cast at e
  unfold middle
  rcases le_total 1 a with h1|h1
  · have hv : vir a ≤ 0 := by
      have hu : a⁻¹^3 ≤ 1 := by simpa using inv_cube zero_lt_one h1
      unfold vir
      linarith only [mul_nonneg (show 0 ≤ a⁻¹^3 by positivity) (sub_nonneg.mpr hu)]
    have hq := mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hz (t.pos.trans_le t.da).le) hv
    have v : -4/3 ≤ bond 2 (25/2) d a b := by
      unfold bond shift force
      linarith only [hq,sq_nonneg (3*a⁻¹^3-2)]
    linarith only [e,v]
  rcases le_total (-(1/5)*d) (proj d a b) with h2|h2
  · have f := rowCheck_sound (d := d) (a := a) (b := b) (l := 78/100) (h := 1) (p := -1/5)
      (w := 25/2) (g := -12/10) (by push_cast; linarith) (by push_cast; exact h1)
      (.inl (by push_cast; linarith)) t.db (by decide +kernel)
    push_cast at f
    linarith only [e,f]
  unfold proj at h2
  have g := rowCheck_sound (d := d) (a := b) (b := a) (l := 187/100) (h := 7) (p := 1/2)
    (w := 25/2) (g := -14/10) (by push_cast; linarith) (by push_cast; exact t.capB)
    (.inr (by norm_num)) t.da (by decide +kernel)
  have f := rowCheck_sound (d := d) (a := a) (b := b) (l := 78/100) (h := 1) (p := -28/100)
    (w := 25/2) (g := -33/10) (by push_cast; linarith) (by push_cast; exact h1)
    (.inl (by push_cast; linarith)) t.db (by decide +kernel)
  push_cast at f g
  linarith only [g,f]

theorem middle_lower {d a b : ℝ} (t : Triangle d a b) (hd : 78/100 < d)
    (hu : d ≤ (9013/10000)^2)
    (hl : -(28/100)*d ≤ proj d a b) (hr : -(28/100)*d ≤ proj d b a) :
    -491/100 ≤ middle d a b := by
  rcases le_total (proj d a b) 0 with ha|ha
  · exact negative_row t hd hl ha
  rcases le_total (proj d b a) 0 with hb|hb
  · simpa only [middle,add_comm] using negative_row t.swap hd hr hb
  have he : proj d a b + proj d b a = d := by unfold proj; ring
  unfold middle
  linarith only [he,hu,positive_row t ha,positive_row t.swap hb]

end
end Pure3DLJ8
