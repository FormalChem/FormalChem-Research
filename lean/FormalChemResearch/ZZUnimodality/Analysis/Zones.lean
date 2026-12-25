module

public import FormalChemResearch.ZZUnimodality.Analysis.Activity
public import FormalChemResearch.ZZUnimodality.Analysis.LowRanks

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis.Calibration
open Polynomial FormalChemResearch.ZZ.Tilt

structure ActivityZone where
  lo : ℚ
  hi : ℚ
  θ : ℚ
  deriving DecidableEq

def zones : List ActivityZone :=
  [⟨1/3, 3/5, 1⟩, ⟨3/5, 39/50, 7/10⟩, ⟨39/50, 4/5, 13/20⟩,
   ⟨4/5, 13/10, 3/5⟩, ⟨13/10, 8/5, 7/10⟩, ⟨8/5, 33/20, 9/10⟩,
   ⟨33/20, 7/4, 19/20⟩, ⟨7/4, 7/3, 1⟩]

theorem zone_exists : ∀ r ∈ activityTable, ∃ z ∈ zones,
    z.lo ≤ r.lo ∧ r.hi ≤ z.hi ∧ r.theta ≤ z.θ := by decide +kernel

/-- Left and right endpoints refer to the evaluation point 1+s. -/
structure Segment where
  lo : ℚ
  hi : ℚ
  A : ℚ

def admissible (z : ActivityZone) (b : Segment) : Prop :=
  0 ≤ b.A ∧ (z.θ ≤ (b.lo-1)*b.A ∨ (z.hi ≤ 263/200 ∧ 6/5 ≤ b.A))

instance (z : ActivityZone) (b : Segment) : Decidable (admissible z b) := by
  unfold admissible
  infer_instance

variable {α : Type} (seg : α → Segment) (ok : α → Prop) [DecidablePred ok]

def chain (z : ActivityZone) (u : ℚ) : ℚ → List α → Bool
  | l, [] => decide (l = u)
  | l, b :: bs =>
    decide (l = (seg b).lo ∧ ok b ∧ admissible z (seg b)) &&
      chain z u (seg b).hi bs

def checked (rows : List (ActivityZone × List α)) : Prop :=
  rows.map Prod.fst = zones ∧
  ∀ p ∈ rows, p.2 ≠ [] ∧ chain seg ok p.1 (1+p.1.hi) (1+p.1.lo) p.2

instance (rows : List (ActivityZone × List α)) : Decidable (checked seg ok rows) := by
  unfold checked
  infer_instance

private theorem locate {z : ActivityZone} {u : ℚ} {t : ℝ} (hu : t ≤ u)
    (bs : List α) {l : ℚ} (hl : (l:ℝ) ≤ t) (ne : bs ≠ []) (hc : chain seg ok z u l bs) :
    ∃ b, ok b ∧ admissible z (seg b) ∧ ((seg b).lo:ℝ) ≤ t ∧ t ≤ (seg b).hi := by
  induction bs generalizing l with
  | nil => contradiction
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl,hb,ha⟩,rest⟩ := hc
    by_cases h : t ≤ (seg b).hi
    · exact ⟨b,hb,ha,hl,h⟩
    · apply ih (le_of_not_ge h) _ rest
      rintro rfl
      simp only [chain,decide_eq_true_eq] at rest
      exact h (by rwa [rest])

theorem select {rows : List (ActivityZone × List α)} (hc : checked seg ok rows)
    {P : ℕ[X]} {s : ℝ} {r : ActivityRow} (hs : 0 < s) (hm : 0 ≤ expectation (1+s) P)
    (hr : r ∈ activityTable) (hl : (r.lo:ℝ) ≤ s) (hu : s ≤ r.hi) (mom : ActivityConditions r P s) :
    ∃ b, ok b ∧ ((seg b).lo:ℝ) ≤ 1+s ∧ 1+s ≤ (seg b).hi ∧
      dispersion (1+s) P ≤ (seg b).A*expectation (1+s) P := by
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := zone_exists r hr
  rw [← hc.1] at hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ne,hch⟩ := hc.2 p hp
  have hls := (show (p.1.lo:ℝ) ≤ r.lo by exact_mod_cast h₁).trans hl
  have hus := hu.trans (show (r.hi:ℝ) ≤ p.1.hi by exact_mod_cast h₂)
  obtain ⟨b,hb,⟨ha,alt⟩,bl,bu⟩ := locate seg ok (t := 1+s) (by push_cast; linarith)
    p.2 (by push_cast; linarith) ne hch
  refine ⟨b,hb,bl,bu,?_⟩
  rcases alt with h | ⟨h,c⟩
  · have e : r.theta ≤ ((seg b).lo-1)*(seg b).A := h₃.trans h
    have e' : (r.theta:ℝ) ≤ ((seg b).lo-1)*(seg b).A := by exact_mod_cast e
    have hA : (0:ℝ) ≤ (seg b).A := by exact_mod_cast ha
    have pay := e'.trans (mul_le_mul_of_nonneg_right (by linarith : ((seg b).lo:ℝ)-1 ≤ s) hA)
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc s ((seg b).A:ℝ)]
    exact mom.2.1.trans (mul_le_mul_of_nonneg_right pay hm)
  · have h' : s ≤ 263/200 := hus.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h)
    apply mom.2.2.1.trans
    apply mul_le_mul_of_nonneg_right _ hm
    rw [globalCap, ite_eq_left h']
    simpa using (Rat.cast_le (K := ℝ)).mpr c

def rankSegment (b : RankInterval) : Segment := ⟨b.lo,b.hi,b.A⟩

def rankOK (k : ℕ) (b : RankInterval) : Prop := b.k = k ∧ b.Valid

instance (k : ℕ) : DecidablePred (rankOK k) := fun b => by unfold rankOK; infer_instance

end FormalChemResearch.ZZ.Analysis.Calibration
