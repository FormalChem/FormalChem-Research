import Stage7CClosure.Cover
import PerdewSunSchurPSD6.S6CompactInterior

namespace Stage7C
open PerdewSunSchurPSD6

def radius (n : ℕ) : ℚ := n / 2^17
def scale (n : ℕ) : ℚ := n / 2^31

def box (a b : ℚ) (lo : ℕ) (c : Cell) : S6Box :=
  ⟨a,b,radius lo,radius c.hi,[⟨0,0,-((c.negTop : ℚ) / 2^100)⟩],c.err / 2^100⟩

def boxes (a b : ℚ) (lo : ℕ) : List Cell → List S6Box
  | [] => []
  | c :: cs => box a b lo c :: boxes a b c.hi cs

def band (s : Strip) : S6Band :=
  ⟨scale s.left, scale s.right, s.cutoff, boxes (scale s.left) (scale s.right) 0 s.cells⟩

theorem radius_lt {i j : ℕ} (h : i < j) : radius i < radius j :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem box_upper (a b : ℚ) (lo : ℕ) (c : Cell) (hc : c.err < c.negTop) :
    s6BoxUpper (box a b lo c) + (box a b lo c).rem ≤ 0 := by
  have hh : (c.err : ℚ) ≤ c.negTop := by exact_mod_cast hc.le
  simp [box, s6BoxUpper, s6TermUpper]
  linarith

theorem boxes_ok {a b : ℚ} (ha : 0 ≤ a) (hb : a ≤ b) {stop start : ℕ}
    {cs : List Cell} (ht : tiles stop start cs = true) :
    (boxes a b start cs).all (fun z => z.valid && (z.ta == a) && (z.tb == b) && replayBox z) =
      true := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [tiles, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hu := box_upper a b start c ht.1.2
    have hv : (box a b start c).valid = true :=
      (s6Box_valid_iff _).mpr ⟨ha,hb,by change 0 ≤ radius _; unfold radius; positivity,
        (radius_lt ht.1.1).le, by change (0 : ℚ) ≤ c.err / 2^100; positivity,hu⟩
    rw [boxes, List.all_cons, ih ht.2]
    simp only [hv, replayBox, decide_eq_true hu, Bool.and_true, Bool.true_and]
    simp [box]

theorem boxes_chain {a b : ℚ} {stop start : ℕ} {cs : List Cell}
    (ht : tiles stop start cs = true) (hne : cs ≠ []) :
    chainCheck (radius start) (radius stop)
      ((boxes a b start cs).map fun z => (z.uc,z.ud)) = true := by
  induction cs generalizing start with
  | nil => contradiction
  | cons c cs ih =>
    simp only [tiles, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hlt := radius_lt ht.1.1
    cases cs with
    | nil =>
      have he : c.hi = stop := by simpa [tiles] using ht.2
      subst stop
      simp [boxes, box, chainCheck, hlt]
    | cons d ds =>
      have rest := ih ht.2 (by simp)
      rw [boxes, List.map_cons, boxes, List.map_cons, chainCheck]
      simp only [boxes, List.map_cons] at rest
      simp only [box, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true] at *
      exact ⟨by exact decide_eq_true hlt,rest⟩

theorem band_valid (s : Strip) (hs : s.valid = true) : (band s).check = true := by
  simp only [Strip.valid, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hlt : scale s.left < scale s.right :=
    div_lt_div_of_pos_right (by exact_mod_cast hs.1.1) (by positivity)
  have hne : s.cells ≠ [] := by
    intro he
    have h := hs.2
    rw [he, tiles, beq_iff_eq] at h
    have := hs.1.2
    omega
  have hchain := boxes_chain (a := scale s.left) (b := scale s.right) hs.2 hne
  rw [show radius 0 = 0 by simp [radius],
    show radius (s.cutoff * 2^17) = s.cutoff by norm_num [radius]] at hchain
  simp only [band, S6Band.check, Bool.and_eq_true]
  exact ⟨⟨⟨by exact decide_eq_true hlt,by apply decide_eq_true; exact_mod_cast hs.1.2⟩,hchain⟩,boxes_ok (by unfold scale; positivity) hlt.le hs.2⟩

theorem bands_ok : (strips.map band).all S6Band.check = true := by
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp hb
  exact band_valid s (List.all_eq_true.mp strips_valid s h)

end Stage7C
