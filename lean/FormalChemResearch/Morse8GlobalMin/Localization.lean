module

public import FormalChemResearch.Morse8GlobalMin.Census
public import FormalChemResearch.Morse8GlobalMin.Procrustes

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Rational localization boxes and transport of distance bounds -/

abbrev GaugeBox := Fin 8 → Fin 3 → ℚ × ℚ

def Fits (box : GaugeBox) (Y : Points 3 8) : Prop :=
  ∃ Z : ConfigN 8, (∀ i a, (box i a).1 ≤ Z i a ∧ Z i a ≤ (box i a).2) ∧
    ∀ i j, sqDist Y i j = sqDist Z i j

def sqInterval (l h : ℚ) : ℚ × ℚ :=
  ((max 0 (max l (-h))) ^ 2, (max h (-l)) ^ 2)

theorem sqInterval_sound (l h : ℚ) (x : ℝ) (hx : l ≤ x ∧ x ≤ h) :
    (sqInterval l h).1 ≤ x ^ 2 ∧ x ^ 2 ≤ (sqInterval l h).2 := by
  have hl : max 0 (max (l : ℝ) (-h)) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
      ((neg_le_neg hx.2).trans (neg_le_abs _)))
  have hh : |x| ≤ max (h : ℝ) (-l) :=
    abs_le.mpr ⟨by linarith only [hx.1, le_max_right (h : ℝ) (-l)],
      hx.2.trans (le_max_left _ _)⟩
  have h₁ := pow_le_pow_left₀ (le_max_left _ _) hl 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h₁ h₂
  push_cast [sqInterval]
  exact ⟨h₁, h₂⟩

def referenceError (b : Centre) (box : GaugeBox) : ℚ :=
  ∑ p ∈ unorderedPairs 8,
    let v := ∑ a, (b p.1 a - b p.2 a) ^ 2
    let q := fun a => sqInterval ((box p.1 a).1 - (box p.2 a).2)
      ((box p.1 a).2 - (box p.2 a).1)
    (sqInterval (v - ∑ a, (q a).2) (v - ∑ a, (q a).1)).2

theorem reference_sound (b : Centre) (box : GaugeBox) (Y : Points 3 8) (hf : Fits box Y) :
    distanceError (reference b) Y ≤ (referenceError b box : ℝ) := by
  obtain ⟨Z, hz, he⟩ := hf
  unfold distanceError referenceError
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [he]
  have hq (a : Fin 3) := sqInterval_sound ((box p.1 a).1 - (box p.2 a).2)
    ((box p.1 a).2 - (box p.2 a).1) (Z p.1 a - Z p.2 a)
    (by push_cast; exact ⟨sub_le_sub (hz _ _).1 (hz _ _).2,
      sub_le_sub (hz _ _).2 (hz _ _).1⟩)
  refine (sqInterval_sound _ _ _ ?_).2
  rw [sqDist_eq_sum, sqDist_eq_sum]
  simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_pow, reference]
  exact ⟨sub_le_sub_left (Finset.sum_le_sum fun a _ => (hq a).2) _,
    sub_le_sub_left (Finset.sum_le_sum fun a _ => (hq a).1) _⟩

structure Limits where
  distance : ℚ
  error : ℚ
  epsilon : ℚ
  radius : ℚ
  lam : ℚ

def Limits.ok (c : Limits) : Bool :=
  let slack := 2 * c.epsilon ^ 2 - c.distance - c.error
  decide (0 ≤ c.epsilon ∧ c.epsilon < c.lam ∧ 0 ≤ c.radius ∧
    c.epsilon ^ 2 ≤ 2 * c.radius ^ 2 * (c.lam - c.epsilon) ∧ 0 ≤ slack ∧
    4 * c.distance * c.error ≤ slack ^ 2)

theorem limits_sound (c : Limits) (h : c.ok = true) :
    0 ≤ (c.epsilon : ℝ) ∧ (c.epsilon : ℝ) < c.lam ∧ 0 ≤ (c.radius : ℝ) ∧
    (c.epsilon : ℝ) ^ 2 ≤ 2 * (c.radius : ℝ) ^ 2 * ((c.lam : ℝ) - c.epsilon) := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := of_decide_eq_true h
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h₄⟩

theorem transfer (c : Limits) (h : c.ok = true) (X B Y : Points 3 8)
    (hx : distanceError X B ≤ c.distance) (hy : distanceError B Y ≤ c.error) :
    distanceError X Y ≤ 2 * (c.epsilon : ℝ) ^ 2 := by
  obtain ⟨_, _, _, _, ha, hb⟩ := of_decide_eq_true h
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at ha' hb'
  let f (p : Fin 8 × Fin 8) := sqDist X p.1 p.2 - sqDist B p.1 p.2
  let g (p : Fin 8 × Fin 8) := sqDist B p.1 p.2 - sqDist Y p.1 p.2
  let s := ∑ p ∈ unorderedPairs 8, f p * g p
  have hs : s ^ 2 ≤ (c.distance : ℝ) * c.error := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans ?_
    have hy' : 0 ≤ distanceError B Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx' : 0 ≤ distanceError X B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul hx hy hy' (hx'.trans hx)
  have hcross : 2 * s ≤ 2 * (c.epsilon : ℝ) ^ 2 - c.distance - c.error := by
    apply le_of_sq_le_sq _ ha'
    linarith only [hs, hb']
  have heq : distanceError X Y = distanceError X B + distanceError B Y + 2 * s := by
    unfold distanceError s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold f g
    ring
  linarith only [heq, hx, hy, hcross]

end FormalChemResearch.Morse8GlobalMin
