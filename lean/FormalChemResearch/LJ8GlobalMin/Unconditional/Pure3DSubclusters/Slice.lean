module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Bipyramid

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

/-- Fix particle 2, move 3 only along y, and keep 4 in the equatorial plane.
The two poles move freely. -/
def velocity (v : Fin 9 → ℝ) : Config 5 :=
  ![![v 0,v 1,v 2], ![v 3,v 4,v 5], ![0,0,0], ![0,v 6,0], ![v 7,v 8,0]]

def line (X V : Config 5) (t : ℝ) : Config 5 := fun i k => X i k + t * V i k

def rate (X V : Config 5) (p : Pair) :=
  2 * ∑ k : Fin 3, (X p.1 k - X p.2 k) * (V p.1 k - V p.2 k)

theorem line_zero (X V : Config 5) : line X V 0 = X := by
  funext i k; simp [line]

theorem q_line (X V : Config 5) (p : Pair) (t : ℝ) :
    q (line X V t) p = q X p + t * (rate X V p + t * q V p) := by
  simp only [q,line,rate,sqDist,Fin.sum_univ_three]
  ring

theorem pole_fixed {s t u x y z : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (h1 : -s*x + u*z = 0) (h2 : s/2*x - t/2*y + u*z = 0)
    (h3 : s/2*x + t/2*y + u*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  exact ⟨(mul_eq_zero.mp (show s*x = 0 by linarith)).resolve_left hs,
    (mul_eq_zero.mp (show t*y = 0 by linarith)).resolve_left ht,
    (mul_eq_zero.mp (show u*z = 0 by linarith)).resolve_left hu⟩

set_option maxHeartbeats 1000000 in
theorem slice_injective {b c : ℝ} (h : Box b c) {v : Fin 9 → ℝ}
    (hz : ∀ p ∈ rest, rate (bipyramid b c) (velocity v) p = 0) : v = 0 := by
  let s := Real.sqrt b / Real.sqrt 3
  let t := Real.sqrt b
  let u := Real.sqrt (axis b c) / 2
  have hs : s ≠ 0 := by
    have hb : 0 < b := by linarith [h.bmin]
    unfold s; positivity
  have ht : t ≠ 0 := (Real.sqrt_pos.2 (show 0 < b by linarith [h.bmin])).ne'
  have hu : u ≠ 0 := div_ne_zero (Real.sqrt_pos.2
    (show 0 < axis b c by linarith [(box_axis h).1])).ne' (by norm_num)
  have h23 := hz (2,3) (by decide)
  have h24 := hz (2,4) (by decide)
  have h34 := hz (3,4) (by decide)
  have h02 := hz (0,2) (by decide)
  have h03 := hz (0,3) (by decide)
  have h04 := hz (0,4) (by decide)
  have h12 := hz (1,2) (by decide)
  have h13 := hz (1,3) (by decide)
  have h14 := hz (1,4) (by decide)
  simp [bipyramid, rate, velocity, Fin.sum_univ_three, -mul_eq_zero] at h23 h24 h34 h02 h03 h04 h12 h13 h14
  have h6 : v 6 = 0 := (mul_eq_zero.mp (show t * v 6 = 0 by unfold t; linarith only [h23])).resolve_left ht
  rw [h6] at h34 h03 h13
  have h8 : v 8 = 0 := (mul_eq_zero.mp (show t * v 8 = 0 by unfold t; linarith only [h34])).resolve_left ht
  rw [h8] at h24 h04 h14
  have h7 : v 7 = 0 := (mul_eq_zero.mp (show s * v 7 = 0 by unfold s; linarith only [h24])).resolve_left hs
  rw [h7] at h04 h14
  obtain ⟨h0,h1,h2⟩ := pole_fixed (x := v 0) (y := v 1) (z := v 2) hs ht hu
    (by unfold s u; linarith only [h02]) (by unfold s t u; linarith only [h03])
    (by unfold s t u; linarith only [h04])
  obtain ⟨h3,h4,h5⟩ := pole_fixed (x := v 3) (y := v 4) (z := v 5) hs ht (neg_ne_zero.mpr hu)
    (by unfold s u; linarith only [h12]) (by unfold s t u; linarith only [h13])
    (by unfold s t u; linarith only [h14])
  funext i
  fin_cases i <;> assumption

end
end Pure3DSubclusters
