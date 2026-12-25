module

public import FormalChemResearch.FancherHorowitz.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.Cube
open Finset Filter Topology

/-- Gray order 000 001 101 111 011 010 110 100.
The third neighbor is the chord of the directed Hamilton cycle. -/
abbrev Site := Fin 8
def chord : Site → Site := ![5,4,7,6,1,0,3,2]
def level : Site → ℕ := ![0,1,2,3,2,1,2,1]
def Q (i : Site) : ℝ := level i / (3 : ℝ)
def d (i j : Site) : ℝ := if level i < level j then 1 else 0
def arc (i j : Site) : Prop := j = i + 1 ∨ i = j + 1 ∨ j = chord i
def q (t : ℝ) (i j : Site) : ℝ :=
  if j = i + 1 then 1 else if i = j + 1 ∨ j = chord i then t else 0

def mass (t : ℝ) (i : Site) := if i = 0 ∨ i = 3 then 1/2 - t else t/3

def D (t : ℝ) := (2*t^2+t+1)*(8*t^4+12*t^3+9*t^2+2*t+1)

/-- Unnormalized logarithmic derivatives in the gauge fixing site zero. -/
def num (t : ℝ) : Site → ℝ :=
  ![0, t^2*(20*t^4+41*t^3+41*t^2+19*t+7),
    t*(32*t^5+74*t^4+83*t^3+47*t^2+17*t+3),
    40*t^6+99*t^5+120*t^4+81*t^3+35*t^2+8*t+1,
    (2*t^2+t+1)*(12*t^4+24*t^3+21*t^2+6*t+1),
    t*(t+1)*(12*t^4+19*t^3+19*t^2+9*t+5),
    (t+1)*(24*t^5+42*t^4+37*t^3+17*t^2+7*t+1),
    (t+1)^3*(8*t^3+5*t^2+2*t+1)]

def avg (t : ℝ) := ∑ i, mass t i * num t i
def slope (t : ℝ) (i : Site) := (num t i - avg t) / D t
def law (t x : ℝ) (i : Site) := mass t i * (1 + x * slope t i)
def flux (t x : ℝ) (i j : Site) := q t i j * (1 + x * (slope t i + d i j))
def rate (t x : ℝ) (i j : Site) := flux t x i j / law t x i
def sensitivity (t : ℝ) := ∑ i, Q i * (mass t i * slope t i)

set_option maxHeartbeats 4000000 in
theorem balance (t x : ℝ) (ht : 0 < t) (i : Site) :
    ∑ j, flux t x i j = ∑ j, flux t x j i := by
  have hd : D t ≠ 0 := by unfold D; positivity
  generalize ha : avg t = a
  unfold flux slope
  rw [ha]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, q, chord, d, level, Fin.reduceFinMk] <;>
    field_simp <;> unfold D num <;> norm_num <;> ring

theorem mass_sum (t : ℝ) : ∑ i, mass t i = 1 := by
  norm_num [Fin.sum_univ_succ, mass]
  ring

theorem law_sum (t x : ℝ) : ∑ i, law t x i = 1 := by
  have hs : ∑ i, mass t i * slope t i = 0 := by
    simp only [slope, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib,
      ← sum_mul, mass_sum, one_mul, avg, sub_self, zero_div]
  simp only [law, mul_add, mul_one, sum_add_distrib, mass_sum]
  simp_rw [mul_left_comm (mass t _) x, ← mul_sum, hs, mul_zero, add_zero]

theorem law_deriv (t : ℝ) (i : Site) :
    HasDerivAt (fun x => law t x i) (mass t i * slope t i) 0 := by
  simpa [law] using (((hasDerivAt_id' (0 : ℝ)).mul_const (slope t i)).const_add 1).const_mul
    (mass t i)

theorem rate_deriv (t : ℝ) (hm : ∀ i, 0 < mass t i) (i j : Site) :
    HasDerivAt (fun x => rate t x i j) (rate t 0 i j * d i j) 0 := by
  have hf := (((hasDerivAt_id' (0 : ℝ)).mul_const (slope t i + d i j)).const_add 1).const_mul
    (q t i j)
  have hn : law t 0 i ≠ 0 := by simpa [law] using (hm i).ne'
  convert hf.div (law_deriv t i) hn using 1
  · rfl
  simp [rate, flux, law]
  field_simp [(hm i).ne']
  ring
end FormalChemResearch.FancherHorowitz.Cube
