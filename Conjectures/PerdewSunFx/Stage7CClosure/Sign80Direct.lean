import Stage7CClosure.Sign80Panel

namespace Stage7C.Sign80
open Phase

/-- A band can share a phase frame between several radial subintervals.
The two prices are lower bounds on the unscaled and the scaled interval. -/
structure Slab where
  stop : Rat
  directIndex : Nat
  scaledIndex : Nat
  directFee : Rat
  scaledFee : Rat

def interval (a b : Rat) : Box := ⟨(ofRat a).lo,(ofRat b).hi⟩

def subbox (a b c : Rat) (s : Slab) :=
  let t := interval a b
  let u := narrow (interval c s.stop)
  let p := ofRat (s.directFee + a^6 * s.scaledFee)
  admissible t && decide (0 ≤ s.scaledFee) &&
    Factored.line c s.stop 0 s.directFee (segments.drop s.directIndex) &&
    Factored.line (a*c) (b*s.stop) 0 s.scaledFee (segments.drop s.scaledIndex) &&
    decide ((value80 (rounded (frame t)) u).hi ≤ (narrow p).lo)

def slabs (a b c d : Rat) : List Slab → Bool
  | [] => c == d
  | s::ss => decide (0 ≤ s.stop) && subbox a b c s && slabs a b s.stop d ss

def boxes80 (a b c d : Rat) : List (Rat × List Slab) → Bool
  | [] => a == b
  | (r,ss)::more => decide (0 < r) && slabs a r c d ss && boxes80 r b c d more

noncomputable section
open PerdewSunSchurPSD6
set_option maxHeartbeats 800000

theorem interval_has {a b : ℚ} {x : ℝ} (hl : (a:ℝ) < x) (hr : x ≤ b) :
    Has (interval a b) x := ⟨(ofRat_has a).1.trans hl.le,hr.trans (ofRat_has b).2⟩

theorem subbox_sound {a b c : ℚ} {s : Slab} (h : subbox a b c s = true)
    {t u : ℝ} (ht : (a:ℝ) < t) (ht' : t ≤ b) (hu : (c:ℝ) < u) (hu' : u ≤ s.stop)
    (ha : 0 < (a:ℝ)) (hc : 0 ≤ (c:ℝ)) :
    u * complexResidual certificate spec.alpha profile t u ≤ 0 := by
  simp only [subbox,admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htime,hs⟩,hd⟩,hv⟩,hb⟩ := h
  have ht0 := ha.trans ht
  have hu0 := hc.trans_lt hu
  have hh : Time (interval a b) t := ⟨interval_has ht ht',htime⟩
  have hw := value80_has hh (narrow_has (interval_has hu hu')) hu0.le
  have hf := narrow_has (ofRat_has (s.directFee + a^6 * s.scaledFee))
  have hm := hw.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hb) pos80.le).trans hf.1)
  have h₁ := Packed.price_le hd hu hu' hu0
  have h₂ := Packed.price_le hv (u := t*u)
    (by rw [Rat.cast_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht hu.le ha.le hu0)
    (by rw [Rat.cast_mul]; exact mul_le_mul ht' hu' hu0.le (ht0.le.trans ht')) (mul_pos ht0 hu0)
  simp only [Rat.cast_zero,zero_mul,zero_add] at h₁ h₂
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_pow] at hm
  have he := hm.trans (add_le_add h₁ (mul_le_mul (pow_le_pow_left₀ ha.le ht.le 6) h₂
    (by exact_mod_cast hs) (by positivity)))
  rw [complexResidual_eq_scaled certificate _ profile ht0 hu0,mul_div_cancel₀ _ hu0.ne']
  linarith only [he]

theorem slabs_sound {a b c d : ℚ} {ss : List Slab} (h : slabs a b c d ss = true)
    {t u : ℝ} (ht : (a:ℝ) < t) (ht' : t ≤ b) (hu : (c:ℝ) < u) (hu' : u ≤ d)
    (ha : 0 < (a:ℝ)) (hc : 0 ≤ (c:ℝ)) :
    u * complexResidual certificate spec.alpha profile t u ≤ 0 := by
  induction ss generalizing c with
  | nil =>
    rw [slabs,beq_iff_eq] at h
    exact False.elim (hu.not_ge (h.symm ▸ hu'))
  | cons s ss ih =>
    rw [slabs,Bool.and_eq_true] at h
    rcases le_or_gt u (s.stop:ℝ) with hl|hl
    · exact subbox_sound (Bool.and_eq_true_iff.mp h.1).2 ht ht' hu hl ha hc
    · exact ih h.2 hl (by exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h.1).1 :
        0 ≤ s.stop))

theorem boxes_sound {a b c d : ℚ} {xs : List (ℚ × List Slab)} (h : boxes80 a b c d xs = true)
    {t u : ℝ} (ht : (a:ℝ) < t) (ht' : t ≤ b) (hu : (c:ℝ) < u) (hu' : u ≤ d)
    (ha : 0 < (a:ℝ)) (hc : 0 ≤ (c:ℝ)) :
    u * complexResidual certificate spec.alpha profile t u ≤ 0 := by
  induction xs generalizing a with
  | nil =>
    rw [boxes80,beq_iff_eq] at h
    exact False.elim (ht.not_ge (h.symm ▸ ht'))
  | cons s xs ih =>
    rcases s with ⟨r,ss⟩
    simp only [boxes80,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt t (r:ℝ) with hl|hl
    · exact slabs_sound h.1.2 ht hl hu hu' ha hc
    · exact ih h.2 hl (by exact_mod_cast h.1.1)

theorem direct_nonpos {b : S6Band} {z : S6Box} (hb : b ∈ spec.bands) (hz : z ∈ b.boxes)
    {xs : List (ℚ × List Slab)} (h : boxes80 z.ta z.tb z.uc z.ud xs = true) : LeafNonpos z := by
  obtain ⟨ha,_,_,hc,_⟩ := corners hb hz
  exact fun _ _ ht ht' hu hu' => boxes_sound h ht ht' hu hu' ha hc

end
end Stage7C.Sign80
