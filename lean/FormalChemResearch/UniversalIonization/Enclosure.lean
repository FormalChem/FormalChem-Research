module

public import FormalChemResearch.Common.IntervalExp
public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate
open FormalChemResearch.Common QInterval

def cosBox (q : ℚ) : ℕ → QInterval
  | 0 =>
    if |q| ≤ 1 then
      let m := 1 - q^2/2
      let e := |q|^4 * (5/96)
      ⟨m-e, m+e, by have he : 0 ≤ e := by unfold e; positivity
                    linarith⟩
    else ⟨-1,1, by norm_num⟩
  | k+1 =>
    let I := cosBox (q/2) k
    ((scaleQ 2 (I.mul I)).sub (point 1)).outward 80

theorem cos_mem (q : ℚ) (n : ℕ) : mem (Real.cos q) (cosBox q n) := by
  induction n generalizing q with
  | zero =>
    rw [cosBox]
    split
    · rename_i h
      have e := abs_le.mp (Real.cos_bound (x := q) (by exact_mod_cast h))
      simp only [mem]
      push_cast
      constructor <;> linarith
    · simpa [mem] using And.intro (Real.neg_one_le_cos (q : ℝ)) (Real.cos_le_one (q : ℝ))
  | succ k ih =>
    have h := ih (q/2)
    have h' := mem_outward (mem_sub (mem_scaleQ 2 (mem_mul h h)) (mem_point 1)) 80
    rw [cosBox]
    convert h' using 1
    push_cast
    rw [← sq, ← Real.cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

abbrev Modes := List (ℚ × ℚ)

def waves (u : ℚ) : Modes → QInterval
  | [] => point 0
  | (c,w)::xs => (scaleQ c (cosBox (w*u) 19)).add (waves u xs)

noncomputable def harmonic (u : ℝ) : Modes → ℝ
  | [] => 0
  | (c,w)::xs => c * Real.cos (w*u) + harmonic u xs

theorem waves_mem (u : ℚ) (xs : Modes) : mem (harmonic u xs) (waves u xs) := by
  induction xs with
  | nil => simp [harmonic, waves, point, mem]
  | cons p xs ih =>
    obtain ⟨c,w⟩ := p
    have h := cos_mem (w*u) 19
    rw [Rat.cast_mul] at h
    exact mem_add (mem_scaleQ c h) ih

structure Data where
  b : ℚ
  κ : ℚ
  curvature : ℚ
  modes : Modes

def box (d : Data) (u : ℚ) : QInterval :=
  (((scaleQ ((1-d.κ)/2) (expPoint u 12)).sub
    (scaleQ (d.κ/2) (expPoint (-u) 12))).add
      (scaleQ (1/2) (expPoint (-d.b*u) 12))).sub (waves u d.modes)

noncomputable def witness (d : Data) (u : ℝ) :=
  (1-(d.κ : ℝ))/2 * Real.exp u - d.κ/2 * Real.exp (-u) +
    1/2 * Real.exp (-d.b*u) - harmonic u d.modes

theorem box_mem (d : Data) (u : ℚ) : mem (witness d u) (box d u) := by
  have h := mem_sub (mem_add (mem_sub
    (mem_scaleQ ((1-d.κ)/2) (mem_expPoint u 12))
    (mem_scaleQ (d.κ/2) (mem_expPoint (-u) 12)))
    (mem_scaleQ (1/2) (mem_expPoint (-d.b*u) 12))) (waves_mem u d.modes)
  push_cast at h
  exact h

def check (d : Data) (l : ℚ) : List ℚ → Bool
  | [] => decide (l = 3)
  | r::rs =>
    let loss := d.curvature * (r-l)^2/8
    decide (l ≤ r ∧ loss ≤ (box d l).lo ∧ loss ≤ (box d r).lo) && check d r rs

end UniversalIonization.Certificate
