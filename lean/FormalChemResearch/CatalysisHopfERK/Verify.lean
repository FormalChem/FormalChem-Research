module

public import FormalChemResearch.CatalysisHopfERK.Transform

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Cert

open FormalChem.Foundations.Gershgorin

def Result (s : Bool) (J : Block) : Prop :=
  if s then IndexOne (J.map Complex.ofReal)
  else ∀ z : ℂ, (J.map Complex.ofReal).charpoly.IsRoot z → z.re < 0

theorem of_bounds {W : Bounds} {s : Bool} {a : ℝ} (ha : 0 < a) (X : Block)
    (hx : Contains W (a • X)) (hb : ∀ i, strict W s i) : Result s X := by
  let J := X.map Complex.ofReal
  have rad (i : Nine) : a * rowRadius J i ≤ (radius W i : ℝ) := by
    have h := radius_bound hx i
    simp only [rowRadius, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.norm_real, Real.norm_eq_abs,abs_mul,abs_of_pos ha,← Finset.mul_sum] at h
    simpa only [J,rowRadius,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs] using h
  have neg (i : Nine) (h : W i i true < -radius W i) : (J i i).re < -rowRadius J i := by
    have h' : (W i i true : ℝ) < -(radius W i : ℝ) := by exact_mod_cast h
    have hh : a*X i i ≤ (W i i true : ℝ) := (hx i i).2
    simp only [J,Matrix.map_apply,Complex.ofReal_re]
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith [rad i]
  cases s
  · intro z hz
    obtain ⟨i,hi⟩ := root_mem_row_disc (A := J) hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hi
    have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans hi)).2
    rw [Complex.sub_re] at ht
    linarith [neg i (by simpa [strict] using hb i)]
  · apply indexOne_of_row_bounds J 0
    · have h : radius W 0 < W 0 0 false := by simpa [strict] using hb 0
      have h' : (radius W 0 : ℝ) < (W 0 0 false : ℝ) := by exact_mod_cast h
      have hh : (W 0 0 false : ℝ) ≤ a*X 0 0 := (hx 0 0).1
      simp only [J,Matrix.map_apply,Complex.ofReal_re]
      exact lt_of_mul_lt_mul_left ((rad 0).trans_lt (h'.trans_le hh)) ha.le
    · exact fun i hi => neg i (by simpa [strict,hi] using hb i)

theorem verify {M : Data} {u c : ℝ} {l h q d : ℤ} {J : Block} {B T : ZMat} {s : Bool}
    (hl : 0 ≤ l) (hq : 0 < q) (lo : l ≤ u*q) (hi : u*q ≤ h) (hc : 0 < c)
    (he : eval M u = c • J) (hd : 0 < d) (inv : ∀ i, inverseRow B T d i)
    (ok : ∀ i, strict (left B (right (boxes M l h q) T)) s i) : Result s J := by
  let X := ((d : ℝ)⁻¹ • realMat B) * (J * realMat T)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hx : Contains (boxes M l h q) ((q : ℝ)^7 • eval M u) := enclose M hl hq lo hi
  have ht := transform hx B T
  have eq : realMat B * (((q : ℝ)^7 • eval M u) * realMat T) =
      ((q : ℝ)^7*c*d) • X := by
    rw [he]
    simp only [X,Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ hd'.ne', mul_one]
  rw [eq] at ht
  have res := of_bounds (by positivity) X ht ok
  have cp : X.charpoly = J.charpoly := by
    unfold X
    rw [Matrix.charpoly_mul_comm,Matrix.mul_assoc,Matrix.mul_smul,
      inverse_sound inv, Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,inv_smul_smul₀ hd'.ne']
  have cc : (X.map Complex.ofReal).charpoly = (J.map Complex.ofReal).charpoly := by
    change (X.map Complex.ofRealHom).charpoly = (J.map Complex.ofRealHom).charpoly
    rw [Matrix.charpoly_map X Complex.ofRealHom, Matrix.charpoly_map J Complex.ofRealHom,cp]
  unfold Result IndexOne at res ⊢
  rwa [cc] at res

end Cert

end CatalysisHopfERK.ERK
