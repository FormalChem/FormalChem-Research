module

public import FormalChemResearch.RefinedBMV.SpectralReduction

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {A B : Mat 3}

def triple (B : Mat 3) := (B 0 1 * B 1 2 * B 2 0).re

def diagProd (B : Mat 3) := (B 0 0).re * (B 1 1).re * (B 2 2).re

def sigma (B : Mat 3) :=
  (B 0 0).re * normSq (B 1 2) + (B 1 1).re * normSq (B 0 2) +
    (B 2 2).re * normSq (B 0 1)

def fixedOrbit (B : Mat 3) (w : Weight) (t : ℝ) :=
  orbit w (B 0 0).re (B 1 1).re (B 2 2).re
    (normSq (B 1 2)) (normSq (B 0 2)) (normSq (B 0 1)) t

theorem quintic_orbit {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : B.PosSemidef) (n : ℕ) :
    diagonalDefect a B n = 5 * fixedOrbit B (quinticWeight a n) (triple B) := by
  rw [diagonalDefect,path_expansion ha,walks_identity hb (quinticWeight_mono_vertex ha n 0)
    (quinticWeight_mono_vertex ha n 1) (quinticWeight_mono_vertex ha n 2), ofReal_re]
  rfl

theorem d3_m5_half_space_diagonal {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : B.PosSemidef) (hs : diagProd B ≤ sigma B) (n : ℕ) :
    0 ≤ diagonalDefect a B n := by
  have hd (i : Fin 3) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hb.diag_nonneg).1
  have ht : 0 ≤ triple B := by
    unfold diagProd sigma at hs
    unfold triple
    linarith only [determinant_bound hb,hs]
  rw [quintic_orbit ha hb]
  exact mul_nonneg (by norm_num) (orbit_nonnegative_phase (quinticWeight_nonneg ha n)
    (hd 0) (hd 1) (hd 2) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) ht)

theorem d3_m5_unconditional_of_sigma_ge_prod (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : diagProd (basisChange ha.isHermitian.eigenvectorUnitary B) ≤
      sigma (basisChange ha.isHermitian.eigenvectorUnitary B)) (n : ℕ) :
    ((A^((n:ℝ)/5)*B)^5).trace.re ≤ average A B n 5 := by
  rw [← sub_nonneg,defect_basis ha]
  apply d3_m5_half_space_diagonal ha.eigenvalues_nonneg _ hs
  rw [basisChange,Unitary.conjStarAlgAut_star_apply]
  exact hb.conjTranspose_mul_mul_same _

def phaseSlope (w : Weight) (x y z p q r : ℝ) :=
  2*(w 113*z^2 + w 122*(y*z+p) + w 131*y^2 + w 212*(x*z+q) +
     w 221*(x*y+r) + w 311*x^2)

set_option maxHeartbeats 1000000 in
theorem quintic_affine (w : Weight) (x y z p q r t : ℝ) :
    orbit w x y z p q r t = orbit w x y z p q r 0 + t*phaseSlope w x y z p q r := by
  unfold orbit phaseSlope
  ring

theorem quintic_phase_mono (hb : B.PosSemidef) {w : Weight} (hw : ∀ i, 0 ≤ w i) :
    Monotone (fixedOrbit B w) := by
  intro t u h
  unfold fixedOrbit
  rw [quintic_affine,quintic_affine _ _ _ _ _ _ _ u]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right h
  have hd (i : Fin 3) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hb.diag_nonneg).1
  have hx := hd 0
  have hy := hd 1
  have hz := hd 2
  have hp := normSq_nonneg (B 1 2)
  have hq := normSq_nonneg (B 0 2)
  have hr := normSq_nonneg (B 0 1)
  have h1 := hw 113
  have h2 := hw 122
  have h3 := hw 131
  have h4 := hw 212
  have h5 := hw 221
  have h6 := hw 311
  unfold phaseSlope
  positivity

end
end FormalChemResearch.RefinedBMV
