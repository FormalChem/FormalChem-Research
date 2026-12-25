module

public import FormalChemResearch.UniversalIonization.Curvature

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate
variable {d : Data}

theorem shifted (h : Valid d) (z : ℝ) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 3)
      (fun x => witness d x - d.curvature/2*(x-z)^2) := by
  have h1 (x : ℝ) : HasDerivAt (fun y => witness d y - d.curvature/2*(y-z)^2)
      (slope d x - d.curvature*(x-z)) x := by
    convert (witness_derivatives d x).1.sub
      ((((hasDerivAt_id' x).sub_const z).pow 2).const_mul ((d.curvature : ℝ)/2)) using 1
    ring
  have h2 (x : ℝ) : HasDerivAt (fun y => slope d y - d.curvature*(y-z))
      (bend d x - d.curvature) x := by
    convert (witness_derivatives d x).2.sub
      (((hasDerivAt_id' x).sub_const z).const_mul (d.curvature : ℝ)) using 1
    ring
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc ..)
    (fun x _ => (h1 x).continuousAt.continuousWithinAt) (fun x _ => (h1 x).hasDerivWithinAt)
    (fun x _ => (h2 x).hasDerivWithinAt)
    (fun _ hx => sub_nonpos.mpr (bend_bound h (interior_subset hx)))

theorem check_end {l : ℚ} {xs : List ℚ} (hc : check d l xs = true) : l ≤ 3 := by
  induction xs generalizing l with
  | nil => simp [check] at hc; exact hc.le
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.trans (ih hc.2)

theorem check_sound (h : Valid d) {l : ℚ} {xs : List ℚ} (hc : check d l xs = true)
    (hl : 0 ≤ l) {u : ℝ} (hu : l ≤ u) : 0 ≤ witness d u := by
  induction xs generalizing l with
  | nil =>
    simp [check] at hc
    subst l
    exact tail_bound h (by exact_mod_cast hu)
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlr, ha, hb⟩, hr⟩ := hc
    by_cases he : (r : ℝ) ≤ u
    · exact ih hr (hl.trans hlr) he
    have h0 : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have h3 : (r : ℝ) ≤ 3 := by exact_mod_cast check_end hr
    have hle : (l : ℝ) ≤ r := by exact_mod_cast hlr
    have hm := (shifted h (((l : ℝ)+r)/2)).ge_on_segment
      (show (l : ℝ) ∈ Set.Icc (0:ℝ) 3 from ⟨h0, hle.trans h3⟩)
      (show (r : ℝ) ∈ Set.Icc (0:ℝ) 3 from ⟨h0.trans hle, h3⟩)
      (z := u) (by rw [segment_eq_Icc hle]; exact ⟨hu, (lt_of_not_ge he).le⟩)
    have a := (Rat.cast_le (K := ℝ)).mpr ha
    have b := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at a b
    have hs := mul_nonneg h.m0 (sq_nonneg (u-((l : ℝ)+r)/2))
    have hm' := le_trans (le_min (by linarith only [a, (box_mem d l).1] : (0:ℝ) ≤ _)
      (by linarith only [b, (box_mem d r).1])) hm
    linarith only [hm', hs]

end UniversalIonization.Certificate
