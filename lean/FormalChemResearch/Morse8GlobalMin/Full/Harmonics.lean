module

public import FormalChemResearch.Morse8GlobalMin.Full.Physical

@[expose] public section


/-! Integer sum-of-squares expansions of the four normalized kernels
used by colored moment duals in dimension three. -/

namespace Morse8
open GeneralSoundnessKernel
set_option maxHeartbeats 2800000

abbrev Direction := Fin 3 → ℝ
/-- Indices zero through three denote harmonic degrees one through four. -/
abbrev Harmonic := Fin 4

noncomputable def Harmonic.eval (h : Harmonic) (t v : ℝ) : ℝ :=
  match h with
  | 0 => t
  | 1 => 3*t^2-v
  | 2 => 5*t^3-3*t*v
  | _ => 35*t^4-30*t^2*v+3*v^2

noncomputable def Harmonic.kernel (h : Harmonic) (x y : Direction) :=
  h.eval (coordDot x y) (coordDot x x * coordDot y y)

noncomputable def Harmonic.features (h : Harmonic) (v : Direction) : Fin 9 → ℝ :=
  let x := v 0
  let y := v 1
  let z := v 2
  match h with
  | 0 => ![x,y,z,0,0,0,0,0,0]
  | 1 => ![2*x^2-y^2-z^2,x*y,x*z,y^2-z^2,y*z,0,0,0,0]
  | 2 => ![2*x^3-3*x*y^2-3*x*z^2,4*x^2*y-y^3-y*z^2,4*x^2*z-y^2*z-z^3,
      x*y^2-x*z^2,x*y*z,y^3-3*y*z^2,3*y^2*z-z^3,0,0]
  | _ => ![8*x^4-24*x^2*y^2-24*x^2*z^2+3*y^4+6*y^2*z^2+3*z^4,
      4*x^3*y-3*x*y^3-3*x*y*z^2,4*x^3*z-3*x*y^2*z-3*x*z^3,
      6*x^2*y^2-6*x^2*z^2-y^4+z^4,6*x^2*y*z-y^3*z-y*z^3,
      x*y^3-3*x*y*z^2,3*x*y^2*z-x*z^3,y^4-6*y^2*z^2+z^4,y^3*z-y*z^3]

def Harmonic.weights : Harmonic → Fin 9 → ℕ
  | 0 => ![8,8,8,0,0,0,0,0,0]
  | 1 => ![4,48,48,12,48,0,0,0,0]
  | 2 => ![4,6,6,60,240,10,10,0,0]
  | _ => ![1,40,40,20,80,280,280,35,560]

theorem harmonic_decomposition (h : Harmonic) (x y : Direction) :
    8*h.kernel x y = ∑ a, (h.weights a:ℝ)*h.features x a*h.features y a := by
  fin_cases h <;> norm_num [Harmonic.kernel,Harmonic.eval,Harmonic.weights,Harmonic.features,
    coordDot,Fin.sum_univ_succ] <;> ring

theorem harmonic_block {ι : Type} [Fintype ι] (h : Harmonic) (v : ι → Direction) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*h.kernel (v i) (v j) := by
  have he (i j : ι) : 8*(w i*w j*h.kernel (v i) (v j)) =
      ∑ a, (h.weights a:ℝ)*((w i*h.features (v i) a)*(w j*h.features (v j) a)) := by
    rw [mul_left_comm,harmonic_decomposition,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 8)
  simp only [Finset.mul_sum,he]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro a _
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

noncomputable def pairVector (X : Shape) (e : Pair) : Direction := fun i => X e.1 i-X e.2 i

noncomputable def twiceDot (X : Shape) (e f : Pair) :=
  sqDist X e.1 f.2 + sqDist X e.2 f.1 - sqDist X e.1 f.1 - sqDist X e.2 f.2

theorem harmonic_distance (X : Shape) (h : Harmonic) (e f : Pair) :
    h.eval (twiceDot X e f/2) (edgeValue X e*edgeValue X f) =
      h.kernel (pairVector X e) (pairVector X f) := by
  have hd : twiceDot X e f/2 = coordDot (pairVector X e) (pairVector X f) := by
    simp only [twiceDot,coordDot,pairVector,sqDist,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hd]
  simp only [edgeValue,sqDist,pow_two,Harmonic.kernel,coordDot,pairVector]

theorem physical_squares {ι κ : Type} [Fintype ι] [Fintype κ] (X : Shape) (h : Harmonic)
    (edge : ι → Pair) (factor : κ → ι → ℝ) (basis : ι → ℝ) (slack : ℝ) (hs : 0 ≤ slack) :
    0 ≤ slack*∑ i, ∑ j, ((∑ k, factor k i*factor k j)*basis i*basis j)*
      h.eval (twiceDot X (edge i) (edge j)/2) (edgeValue X (edge i)*edgeValue X (edge j)) := by
  refine mul_nonneg hs ?_
  simp only [harmonic_distance,Finset.sum_mul]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => le_trans
    (harmonic_block h (fun i => pairVector X (edge i)) (fun i => factor k i*basis i)) ?_
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

end Morse8
