import Stage7CClosure.FactoredProducts
import Stage7CClosure.SignedLeaves

noncomputable section
namespace Stage7C.Factored
open Signed PerdewSunSchurPSD6
set_option maxHeartbeats 800000

theorem line_sound {a b m z : ℚ} {ss : List Segment} {u : ℝ} (hw : line a b m z ss = true)
    (hl : (a:ℝ) < u) (hr : u ≤ (b:ℝ)) : (m:ℝ)*u + z ≤ price ss u := by
  induction ss generalizing a with
  | nil => simp [line] at hw
  | cons x xs ih =>
    simp only [line,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨_,h1⟩,_⟩,hc⟩,ht⟩ := hw
    have hL : ((qLeft x):ℝ) = x.left := by simp [qLeft,Segment.left]
    have hR : ((qRight x):ℝ) = x.right := by simp [qRight,Segment.right]
    rcases le_or_gt u x.right with hu | hu
    · have hs : x.left < u := by
        rw [← hL]
        exact lt_of_le_of_lt (by exact_mod_cast h1) hl
      exact (checkSegment_sound (s := x) (a := a) (b := b) (m := m) (c := z) hc
        ⟨hl.le,hr⟩ ⟨hs,hu⟩).trans (segment_price ⟨hs,hu⟩ List.mem_cons_self)
    · rw [← hR] at hu
      have hx : ¬ b ≤ qRight x := by exact_mod_cast (hu.trans_le hr).not_ge
      exact (ih (ht.resolve_left hx) hu).trans (price_mono x xs u)

theorem argU_has {c d : ℕ} {u : ℝ} (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d) (side : Bool) :
    let v := if side then Dyad.pos d else Dyad.pos c
    Models (u-v) (argU c d side) v u ∧ 0 ≤ v := by
  have h := hu.le.trans hu'
  have hn : 0 ≤ Dyad.pos c := by unfold Dyad.pos; positivity
  have hI : Has (argU c d side).full u := by
    rw [radius_val] at hu hu'
    exact ⟨hu.le,hu'⟩
  rw [radius_val,radius_val] at h
  rw [radius_val] at hn
  dsimp only
  rw [radius_val c, radius_val d]
  cases side
  · exact ⟨variable_has (point_has (↑(c*2^111 : ℕ) : ℤ)) ⟨le_rfl,h⟩ hI,hn⟩
  · exact ⟨variable_has (point_has (↑(d*2^111 : ℕ) : ℤ)) ⟨h,le_rfl⟩ hI,hn.trans h⟩

theorem priced_sound {c d h idx : ℕ} {right : Bool} {D : Range} {u δ : ℝ}
    (hc : priced c d h idx right D = true) (hd : Has D δ)
    (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d) :
    (h:ℝ)/2^120 + (u - if right then Dyad.pos d else Dyad.pos c)*δ ≤ profile u := by
  let a : ℚ := c/2^17
  let b : ℚ := d/2^17
  have ca : (a : ℝ) = Dyad.pos c := by simp [a,Dyad.pos]
  have cb : (b : ℝ) = Dyad.pos d := by simp [b,Dyad.pos]
  let m : ℚ := (if right then D.lo else D.hi : ℤ) / (2^128:ℚ)
  let z := (h:ℚ)/2^120 - m * (if right then b else a)
  have hp := line_sound (a := a) (b := b) (m := m) (z := z) (ss := segments.drop idx)
    hc (u := u) (by rwa [ca]) (by rwa [cb])
  have hpos := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hu
  rw [profile,ite_eq_right hpos.ne']
  refine le_trans ?_ (hp.trans (Dyad.price_drop _ _ _))
  unfold z
  push_cast
  have hm : (m : ℝ) = val (if right then D.lo else D.hi) := by
    unfold m val unit
    cases right <;> norm_num
  rw [hm]
  cases right
  · simp only [Bool.false_eq_true,↓reduceIte,ca]
    linarith only [mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hu.le)]
  · simp only [↓reduceIte,cb]
    linarith only [mul_le_mul_of_nonpos_left hd.1 (sub_nonpos.mpr hu')]

end Stage7C.Factored
