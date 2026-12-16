import Stage7CClosure.SignedContact
import Stage7CClosure.SignedRemainder

noncomputable section
namespace Stage7C.Signed
open PerdewSunSchurPSD6
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

theorem lift_val (x : ℕ) : Dyad.val (x*2^224) = val x := by
  norm_num [Dyad.val,Dyad.D,val,unit]; ring

theorem round_up (x : ℕ) : Dyad.val x ≤ val (↑(x / 2^224 + 1 : ℕ) : ℤ) := by
  have h := Dyad.up_spec x (2^224) (by positivity)
  unfold Dyad.up at h
  generalize x / 2^224 + 1 = z at h ⊢
  norm_num [Dyad.val,Dyad.D,val,unit] at h ⊢
  linarith only [h]

theorem unit_has : Has (point unit) 1 := by
  have h : val unit = 1 := by rw [val,Int.cast_natCast,div_self upos.ne']
  rw [← h]; exact point_has _

theorem alpha_has : Has alpha (spec.alpha : ℝ) := by
  rw [← Dyad.damp_eq]
  have e : Dyad.val Dyad.damp = val (51222766366769 * 2^82) := by
    norm_num [Dyad.val,Dyad.damp,Dyad.D,val,unit]
  rw [e]; exact point_has _

theorem residual_upper {s : Span} {U : Range} {t u : ℝ} {k : ℤ} (h : s.check = true)
    (ht : val s.a < t) (ht' : t ≤ val s.b) (hu : Has U u) (ht0 : 0 < t) (hu0 : 0 < u)
    (hk : t*u*complexNonDirectKernel certificate t u ≤ val k) :
    u * complexResidual certificate spec.alpha profile t u ≤
      val (residual s U k).hi - profile u := by
  have hT : Has ⟨s.a,s.b⟩ t := ⟨ht.le,ht'⟩
  have hM := unit_has.sub ((alpha_has.mul (unit_has.add hT)).mul hu)
  have hC := (point_has (direct s U).hi).add (point_has k)
  have hZ := ((hT.mul hT).mul ((hT.mul hM).add (hC.scale 2))).2
  rw [Nat.cast_ofNat] at hZ
  have hs := add_le_add (direct_le h ht ht' hu ht0 hu0) hk
  rw [← mul_add,← complexOffDiagKernel_eq_direct_add_nondirect] at hs
  have hn := mul_nonneg (pow_nonneg ht0.le 6) (profile_nonneg (t*u))
  have he : u * complexResidual certificate spec.alpha profile t u =
      t*t * (t*(1 - (spec.alpha:ℝ)*(1+t)*u) + t*u*complexOffDiagKernel certificate 1 t u*2)
        - profile u - t^6 * profile (t*u) := by
    unfold complexResidual
    field_simp
    ring
  rw [he]
  refine (sub_le_self _ hn).trans (sub_le_sub ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hs (by norm_num))) (mul_nonneg ht0.le ht0.le)).trans hZ

theorem radius_val (v : ℕ) : Dyad.pos v = val (↑(v*2^111 : ℕ) : ℤ) := by
  norm_num [Dyad.pos,val,unit]; ring

theorem price_sub {k : ℤ} {q h : ℕ} {z : ℝ}
    (hz : k + (↑q : ℤ)*2^28 ≤ (↑h : ℤ)*2^8) (hh : (h:ℝ)/2^120 ≤ z) :
    val k - z ≤ -(q:ℝ)/2^100 := by
  have he := (Int.cast_le (R := ℝ)).mpr hz
  push_cast at he
  norm_num [val,unit]
  linarith only [he,hh]

theorem rect_sound {s : Span} {g c d h q : ℕ} {tight : Bool} {t u : ℝ}
    (hs : s.check = true) (hz : rect s g c d h q tight = true) (hg : Dyad.StripAt g t)
    (ht : val s.a < t) (ht' : t ≤ val s.b) (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d)
    (hh : (h:ℝ)/2^120 ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  have hp : 0 < s.a := by
    simp only [Span.check,phaseOK,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact hs.1.1.1.1.1.1
  have ha : 0 < Dyad.val (s.a*2^224) := by
    rw [lift_val,val]
    exact div_pos (by positivity) upos
  have ht₀ := ht
  have ht₁ := ht'
  rw [← lift_val] at ht₀ ht₁
  have hu0 : 0 < u := lt_of_le_of_lt (by unfold Dyad.pos; positivity) hu
  have hlo : Dyad.val (if tight then Dyad.radial c else 0) ≤ u := by
    split
    · rw [← Dyad.pos_eq]; exact hu.le
    · simpa [Dyad.val] using hu0.le
  have hr := Dyad.rest_le (d := Dyad.radial d) hg ha ht₀ ht₁ hlo (by rw [← Dyad.pos_eq]; exact hu') hu0
  let U : Range := ⟨↑(c*2^111 : ℕ),↑(d*2^111 : ℕ)⟩
  have hU : Has U u := by rw [radius_val] at hu hu'; exact ⟨hu.le,hu'⟩
  have hres := residual_upper hs ht ht' hU (ha.trans ht₀) hu0 (hr.trans (round_up _))
  exact hres.trans (price_sub (q := q) (of_decide_eq_true hz) hh)

end Stage7C.Signed
