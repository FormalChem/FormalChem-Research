module

public import FormalChemResearch.Morse8GlobalMin.Full.Hessian

@[expose] public section


/-! Lower quadratic forms along the segment to the critical configuration.
For a stretching short bond the fraction of longitudinal motion increases.
For compression and long bonds we use a signed Young inequality. -/

namespace Morse8
open MorseSeparationAndTransition GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1200000

noncomputable def radialValues (r : Band) : Band :=
  let l := (expRange 7 (3*(1-r.hi))).1
  let h := (expRange 7 (3*(1-r.lo))).2
  ⟨⌊l*10^9⌋/10^9,⌈h*10^9⌉/10^9⟩

def radialDomain (r : Band) : Prop :=
  0 < r.lo ∧ |3*(1-r.lo)| ≤ 8 ∧ |3*(1-r.hi)| ≤ 8

instance (r : Band) : Decidable (radialDomain r) := by unfold radialDomain; infer_instance

noncomputable def lowA (r : Band) :=
  let u := radialValues r
  (exactBand 6*u*(exactBand 1-u)*r⁻¹).lo

noncomputable def lowL (r : Band) :=
  let u := radialValues r
  (exactBand 18*u*(exactBand 2*u-exactBand 1)).lo

theorem radial_bounds (r : Band) (h : radialDomain r) {x : ℝ} (hx : r.holds x) :
    (lowA r:ℝ) ≤ transverse x ∧ (lowL r:ℝ) ≤ longitudinal x := by
  have hu : (radialValues r).holds (morseU 3 x) := by
    have hlo := (expRange_sound 7 _ h.2.2).1
    have hhi := (expRange_sound 7 _ h.2.1).2
    have h₁ : (radialValues r).lo ≤ (expRange 7 (3*(1-r.hi))).1 :=
      (div_le_iff₀ (by norm_num : (0:ℚ) < 10^9)).mpr (Int.floor_le _)
    have h₂ : (expRange 7 (3*(1-r.lo))).2 ≤ (radialValues r).hi :=
      (le_div_iff₀ (by norm_num : (0:ℚ) < 10^9)).mpr (Int.le_ceil _)
    push_cast at hlo hhi
    exact ⟨((Rat.cast_le.mpr h₁).trans hlo).trans (Real.exp_le_exp.mpr (by linarith only [hx.2])),
      (Real.exp_le_exp.mpr (by linarith only [hx.1])).trans (hhi.trans (Rat.cast_le.mpr h₂))⟩
  constructor
  · simpa only [lowA,transverse,Rat.cast_ofNat,Rat.cast_one,div_eq_mul_inv] using
      ((((exact_holds 6).mul hu).mul ((exact_holds 1).sub hu)).mul (hx.inv h.1)).1
  · simpa only [lowL,longitudinal,Rat.cast_ofNat,Rat.cast_one] using
      (((exact_holds 18).mul hu).mul (((exact_holds 2).mul hu).sub (exact_holds 1))).1

private theorem curvature_floor {x m z a b : ℝ} (hp : 0 < x) (hc : z^2 ≤ x^2*m)
    (ha : a ≤ transverse x) (hb : a+b*x^2 ≤ longitudinal x) :
    a*m + b*z^2 ≤ curvature x m z := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z)
  unfold curvature
  field_simp
  linarith only [h₁,h₂]

def compressionOK (r : Band) (h t a b B : ℚ) : Prop :=
  radialDomain r ∧ t ≠ 0 ∧ 0 ≤ B*t ∧ B-B/t ≤ 0 ∧
  a ≤ lowA r + (B-B/t)*h^2 ∧ b ≤ B*(1-t) ∧
  lowA r + B*r.lo^2 ≤ lowL r ∧ lowA r + B*r.hi^2 ≤ lowL r

noncomputable instance (r : Band) (h t a b B : ℚ) : Decidable (compressionOK r h t a b B) := by
  unfold compressionOK; infer_instance

theorem compression_lower {r : Band} {h t a b B : ℚ} (ok : compressionOK r h t a b B)
    {x m z w : ℝ} (hx : r.holds x) (hm : 0 ≤ m) (hw : w^2 ≤ (h:ℝ)^2*m)
    (hc : (z+w)^2 ≤ x^2*m) :
    (a:ℝ)*m + b*z^2 ≤ curvature x m (z+w) := by
  obtain ⟨hr,ht,hs,hn,ha,hb,hl,hu⟩ := ok
  obtain ⟨h₁,h₂⟩ := radial_bounds r hr hx
  have hpos := hx.pos hr.1
  have hc' : (lowA r:ℝ)+B*x^2 ≤ longitudinal x := by
    apply le_trans _ h₂
    have h₃ := (Rat.cast_le (K := ℝ)).mpr hl
    have h₄ := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at h₃ h₄
    rcases le_total (0:ℝ) B with he|he
    · exact le_trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hx.2 2) he) _) h₄
    · exact le_trans (add_le_add_right (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (by exact_mod_cast hr.1.le) hx.1 2) he) _) h₃
  refine le_trans ?_ (curvature_floor hpos hc h₁ hc')
  have hv := (Rat.cast_le (K := ℝ)).mpr ha
  have hq := (Rat.cast_le (K := ℝ)).mpr hb
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have hy : 0 ≤ (B:ℝ)*t*(z+w/t)^2 :=
    mul_nonneg (by exact_mod_cast hs) (sq_nonneg _)
  have hy' : (B:ℝ)*(1-t)*z^2 + (B-B/t)*w^2 ≤ B*(z+w)^2 := by
    apply sub_nonneg.mp
    convert hy using 1
    field_simp
    ring
  have hh := (Rat.cast_le (K := ℝ)).mpr hn
  push_cast at hv hq hh
  linarith only [mul_le_mul_of_nonpos_left hw hh,hy',
    mul_le_mul_of_nonneg_right hv hm,mul_le_mul_of_nonneg_right hq (sq_nonneg z)]

def extensionOK (r : Band) (q a b : ℚ) : Prop :=
  radialDomain r ∧ 0 ≤ b ∧ a ≤ lowA r ∧ a+b*q ≤ lowL r

noncomputable instance (r : Band) (q a b : ℚ) : Decidable (extensionOK r q a b) := by
  unfold extensionOK; infer_instance

theorem extension_lower {r : Band} {q a b : ℚ} (ok : extensionOK r q a b)
    {x y m z w : ℝ} (hx : r.holds x) (hy : y^2 ≤ q) (hs : y^2 ≤ x^2)
    (hz : z^2 ≤ y^2*m) (he : (z+w)^2 = z^2+(x^2-y^2)*m) :
    (a:ℝ)*m + b*z^2 ≤ curvature x m (z+w) := by
  obtain ⟨hr,hb,ha,hl⟩ := ok
  obtain ⟨h₁,h₂⟩ := radial_bounds r hr hx
  have hpos := hx.pos hr.1
  have h₃ := ((Rat.cast_le (K := ℝ)).mpr ha).trans h₁
  have h₄ := ((Rat.cast_le (K := ℝ)).mpr hl).trans h₂
  push_cast at h₄
  have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
  have h₅ : (a:ℝ)+b*y^2 ≤ longitudinal x :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hy hb') _).trans h₄
  have h₆ : (z+w)^2 ≤ x^2*m := by linarith only [he,hz]
  have H := curvature_floor (b := (b:ℝ)*y^2/x^2) hpos h₆ h₃
    (by rw [div_mul_cancel₀ _ (by positivity)]; exact h₅)
  refine le_trans (add_le_add_right ?_ _) H
  field_simp
  rw [he]
  linarith only [mul_nonneg hb' (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz))]

end Morse8
