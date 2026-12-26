module

public import FormalChemResearch.PerdewSunFx.Sub120.Group

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

abbrev Modes := List (ℕ × ℤ)

structure Wedge where
  l : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  left : Modes
  right : Modes

@[expose] def first (s : Wedge) (p : Corner) : Bool := p.1.1*s.m ≤ p.1.2*s.l

@[expose] def project (s : Wedge) (side : Bool) (ps : List Corner) : Modes :=
  ps.filterMap fun p => if first s p == side then
    some (if side then p.1.1 else p.1.2,p.2) else none

@[expose] def Wedge.check (s : Wedge) (ps : List Corner) : Bool :=
  0 < s.m && 0 < s.v && ps.all (fun p => first s p || p.1.2*s.u ≤ p.1.1*s.v) &&
  combine id 7 (project s true ps) == s.left &&
  combine id 7 (project s false ps) == s.right

noncomputable section

@[expose] def signal (xs : Modes) (t : ℝ) := total (fun k : ℕ => Si (k*t)) xs

@[expose] def Wedge.contains (s : Wedge) (a b : ℝ) :=
  s.l*a ≤ s.m*b ∧ s.v*b ≤ s.u*a

theorem wedge_split (s : Wedge) {ps : List Corner} (h : s.check ps = true)
    {a b : ℝ} (ha : 0 < a) (hs : s.contains a b) :
    total (fun ij => Si (min (ij.1*a) (ij.2*b))) ps =
      signal s.left a + signal s.right b := by
  simp only [Wedge.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hm,hv⟩,hc⟩,hl⟩,hr⟩ := h
  rw [← hl,← hr,signal,signal,total_combine,total_combine]
  clear hl hr
  induction ps with
  | nil => simp [total,project]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    have hi := ih hc.2
    unfold total project at hi ⊢
    simp at hi
    by_cases hp : first s p = true
    · have h₁ : (p.1.1:ℝ)*s.m ≤ (p.1.2:ℝ)*s.l := by
        exact_mod_cast of_decide_eq_true hp
      have he : p.1.1*a ≤ p.1.2*b := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.m by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₁ ha.le,
          mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg (α := ℝ) p.1.2)]
      simp [hp,min_eq_left he]
      rw [hi]
      ring
    · have h₁ : (p.1.2:ℝ)*s.u ≤ (p.1.1:ℝ)*s.v := by
        exact_mod_cast of_decide_eq_true ((Bool.or_eq_true _ _).mp hc.1 |>.resolve_left hp)
      have he : p.1.2*b ≤ p.1.1*a := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.v by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₁ ha.le,
          mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α := ℝ) p.1.2)]
      simp [hp,min_eq_right he]
      rw [hi]
      ring

end
end FormalChemResearch.PerdewSunFx.Sub120
