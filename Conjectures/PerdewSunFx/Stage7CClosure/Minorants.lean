import Stage7CClosure.Floors

noncomputable section
namespace Stage7C

def linked (x : ℕ) : List Segment → Bool
  | [] => x == 1024 * 2^35
  | s :: ss => x == s.a && linked s.b ss

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem linked_ok : linked 0 segments = true := by decide +kernel

theorem linked_cover {l : List Segment} {x : ℕ} (h : linked x l = true) {u : ℝ}
    (hl : x / (2:ℝ)^35 < u) (hu : u ≤ 1024) :
    ∃ s ∈ l, u ∈ Set.Ioc s.left s.right := by
  induction l generalizing x with
  | nil =>
    rw [linked, beq_iff_eq] at h
    rw [h] at hl
    norm_num at hl
    exact False.elim ((not_lt_of_ge hu) hl)
  | cons s ss ih =>
    rw [linked, Bool.and_eq_true, beq_iff_eq] at h
    rcases le_or_gt u s.right with h1 | h1
    · exact ⟨s,List.mem_cons_self,by rw [h.1] at hl; exact ⟨hl,h1⟩⟩
    · obtain ⟨s',hs',hu'⟩ := ih h.2 h1
      exact ⟨s',List.mem_cons_of_mem s hs',hu'⟩

theorem segment_price {s : Segment} {u : ℝ} (hu : u ∈ Set.Ioc s.left s.right)
    {l : List Segment} (hs : s ∈ l) : s.line u ≤ price l u := by
  induction l with
  | nil => simp at hs
  | cons q qs ih =>
    rcases List.mem_cons.mp hs with rfl | hr
    · change _ ≤ s.value u + price qs u
      rw [Segment.value, Set.indicator_of_mem hu]
      exact le_add_of_nonneg_right (price_nonneg _ _)
    · exact (ih hr).trans (price_mono q qs u)

def qLeft (s : Segment) : ℚ := s.a / 2^35
def qRight (s : Segment) : ℚ := s.b / 2^35

def compareAt (s : Segment) (m c v : ℚ) : Bool :=
  decide ((m*v+c)*(qRight s-qLeft s)*2^48 ≤
    (qRight s-v)*s.x + (v-qLeft s)*s.y)

def checkSegment (a b m c : ℚ) (s : Segment) : Bool :=
  let l := max a (qLeft s)
  let r := min b (qRight s)
  decide (r < l) || (compareAt s m c l && compareAt s m c r)

def lineOK (a b m c : ℚ) : Bool :=
  (decide (0 < a) || decide (c ≤ 51547063337317 / 140737488355328)) &&
  (decide (b ≤ 1024) || (decide (m * max a 1024 + c ≤ 0) && decide (m*b+c ≤ 0))) &&
  segments.all (checkSegment a b m c)

theorem compareAt_sound {s : Segment} {m c v : ℚ} (hc : compareAt s m c v = true)
    (hp : s.left < s.right) : (m:ℝ)*v + c ≤ s.line v := by
  unfold compareAt at hc
  rw [decide_eq_true_eq] at hc
  have hm := (Rat.cast_le (K := ℝ)).mpr hc
  unfold qLeft qRight at hm
  push_cast at hm
  unfold Segment.line
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  unfold Segment.left Segment.right
  linarith only [hm]

theorem checkSegment_sound {s : Segment} {a b m c : ℚ}
    (hc : checkSegment a b m c s = true) {u : ℝ} (hu : u ∈ Set.Icc (a:ℝ) b)
    (hs : u ∈ Set.Ioc s.left s.right) : (m:ℝ)*u+c ≤ s.line u := by
  have h1 : ((max a (qLeft s) : ℚ) : ℝ) ≤ u := by
    rw [Rat.cast_max]
    exact max_le hu.1 (by simpa [qLeft,Segment.left] using hs.1.le)
  have h2 : u ≤ ((min b (qRight s) : ℚ) : ℝ) := by
    rw [Rat.cast_min]
    exact le_min hu.2 (by simpa [qRight,Segment.right] using hs.2)
  have he : ¬ min b (qRight s) < max a (qLeft s) :=
    not_lt_of_ge (by exact_mod_cast h1.trans h2)
  simp only [checkSegment, decide_eq_false he, Bool.false_or, Bool.and_eq_true] at hc
  have h := hs.1.trans_le hs.2
  have hl := compareAt_sound hc.1 h
  have hr := compareAt_sound hc.2 h
  unfold Segment.line at hl hr ⊢
  rw [le_div_iff₀ (sub_pos.mpr h)] at hl hr ⊢
  rcases le_total ((s.y:ℝ)/2^48) (s.x/2^48+(m:ℝ)*(s.right-s.left)) with ht | ht
  · nlinarith only [hr, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h2)]
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h1)]

theorem line_sound {a b m c : ℚ} (hc : lineOK a b m c = true)
    {u : ℝ} (hu : u ∈ Set.Icc (a:ℝ) b) (ha : 0 ≤ (a:ℝ)) :
    (m:ℝ)*u+c ≤ profile u := by
  simp only [lineOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  by_cases h0 : u = 0
  · subst u
    have h : ¬0 < a := not_lt_of_ge (by exact_mod_cast hu.1)
    simp only [profile, ite_true, mul_zero, zero_add]
    have hh := (Rat.cast_le (K := ℝ)).mpr (hc.1.1.resolve_left h)
    push_cast at hh
    exact hh
  rw [profile, ite_eq_right h0]
  rcases le_or_gt u 1024 with h | h
  · obtain ⟨s,hs,hs'⟩ := linked_cover linked_ok (u := u)
      (by simpa using lt_of_le_of_ne (ha.trans hu.1) (Ne.symm h0)) h
    exact (checkSegment_sound (List.all_eq_true.mp hc.2 s hs) hu hs').trans (segment_price hs' hs)
  · have hb : ¬b ≤ 1024 := not_le.mpr (by exact_mod_cast h.trans_le hu.2)
    obtain ⟨hl,hr⟩ := hc.1.2.resolve_left hb
    apply le_trans _ (price_nonneg _ _)
    rcases le_total (0:ℝ) m with hm | hm
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left hu.2 hm) _).trans (by exact_mod_cast hr)
    · have hle : ((max a 1024 : ℚ):ℝ) ≤ u := by
        rw [Rat.cast_max]; exact max_le hu.1 (by simpa using h.le)
      exact (add_le_add_left (mul_le_mul_of_nonpos_left hle hm) _).trans (by exact_mod_cast hl)

end Stage7C
