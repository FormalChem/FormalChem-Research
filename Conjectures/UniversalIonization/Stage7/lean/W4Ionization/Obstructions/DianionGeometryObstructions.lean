import Mathlib

namespace W4Ionization.Obstructions

noncomputable section

open Filter

/-- Outer shell specified by the Gram matrix of its unit directions.
The squared chord length between two shell sites is R²(2-2 cos θ).
A core site at the origin contributes R to each cross pair. Collapsed
core-core terms are assigned zero in this homogeneous shell functional. -/
def shellEnergy (Z k m : ℕ) (R : ℝ) (cosine : ℕ → ℕ → ℝ) : ℝ :=
  (((List.range m).map fun j => ((List.range j).map fun i =>
      (2 * R^2) / (R * Real.sqrt (2 - 2 * cosine i j))).sum).sum)
    + k * m * R - Z * m * R

/-- The two members of each Cartesian axis form an antipodal pair. -/
def octahedralCosine (i j : ℕ) : ℝ := if i / 2 = j / 2 then -1 else 0

abbrev CartesianPoint := ℝ × ℝ × ℝ

def cartesianDot (u v : CartesianPoint) : ℝ :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

/-- Equal-norm Cartesian direction vectors before scaling to radius R. -/
def tetrahedronVertex : Fin 4 → CartesianPoint :=
  ![(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)]

def triangleVertex : Fin 3 → CartesianPoint :=
  ![(1,-1,0), (0,1,-1), (-1,0,1)]

def octahedronVertex : Fin 6 → CartesianPoint :=
  ![(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]

theorem shellGramMatrices :
    (∀ i j, cartesianDot (tetrahedronVertex i) (tetrahedronVertex j) / 3 =
      if i = j then 1 else -1/3) ∧
    (∀ i j, cartesianDot (triangleVertex i) (triangleVertex j) / 2 =
      if i = j then 1 else -1/2) ∧
    (∀ i j, cartesianDot (octahedronVertex i) (octahedronVertex j) =
      if i = j then 1 else octahedralCosine i j) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cartesianDot, tetrahedronVertex, triangleVertex, octahedronVertex, octahedralCosine]

theorem dianionTetrahedron (Z : ℕ) (hZ : 2 ≤ Z) (R : ℝ) (hR : 0 < R) :
    Z - 2 + 4 = Z + 2 ∧
    shellEnergy Z (Z - 2) 4 R (fun _ _ => -1/3) = (3 * Real.sqrt 6 - 8) * R ∧
    (3 * Real.sqrt 6 - 8) * R < 0 := by
  refine ⟨by omega, ?_, mul_neg_of_neg_of_pos ?_ hR⟩
  · have h : Real.sqrt (8/3) = (2/3) * Real.sqrt 6 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    norm_num [shellEnergy, List.range_succ, Nat.cast_sub hZ]
    rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 8), h]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

theorem dianionTriangle (Z : ℕ) (hZ : 2 ≤ Z) (R : ℝ) (hR : 0 < R) :
    Z - 1 + 3 = Z + 2 ∧
    shellEnergy Z (Z - 1) 3 R (fun _ _ => -1/2) = (2 * Real.sqrt 3 - 3) * R ∧
    0 < (2 * Real.sqrt 3 - 3) * R := by
  refine ⟨by omega, ?_, mul_pos ?_ hR⟩
  · norm_num [shellEnergy, List.range_succ, Nat.cast_sub (show 1 ≤ Z by omega)]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem beOctahedron (R : ℝ) (hR : 0 < R) :
    shellEnergy 4 0 6 R octahedralCosine = (12 * Real.sqrt 2 - 21) * R ∧
    (12 * Real.sqrt 2 - 21) * R < 0 := by
  constructor
  · norm_num [shellEnergy, octahedralCosine, List.range_succ]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · apply mul_neg_of_neg_of_pos _ hR
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem beOctahedralShellUnbounded (b : ℝ) :
    ∃ R > 0, shellEnergy 4 0 6 R octahedralCosine < b := by
  let c := 12 * Real.sqrt 2 - 21
  have hc : c < 0 := by simpa [c] using (beOctahedron 1 (by norm_num)).2
  let R := max 1 (b / c + 1)
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨R, hr, ?_⟩
  rw [(beOctahedron R hr).1]
  change c * R < b
  have h : b / c < R := lt_of_lt_of_le (by linarith : b/c < b/c+1) (le_max_right ..)
  simpa [div_mul_cancel₀, hc.ne, mul_comm] using (div_lt_iff_of_neg hc).1 h

/-- Along the same ray the potential part of the *full* multiplier
(sum_i (β + r_i²))(H - E) has a quadratic threshold term. There are
twelve edges of length √2 R and three diagonals of length 2 R. -/
theorem fullThresholdOctahedralPotential (β E : ℝ) (hE : E < 0) :
    Filter.Tendsto (fun R : ℝ => 6 * (β + R^2) *
      ((12 / Real.sqrt 2 + 3/2 - 24) / R - E)) Filter.atTop Filter.atTop := by
  have h₁ : Filter.Tendsto (fun R : ℝ => 6 * (β + R^2)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (Filter.tendsto_atTop_add_const_left _ β (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have h₂ := (tendsto_const_nhds (x := (12/Real.sqrt 2 + 3/2 - 24))).div_atTop
    (Filter.tendsto_id (α := ℝ) (x := Filter.atTop))
  exact h₁.atTop_mul_pos (neg_pos.mpr hE) (by simpa using h₂.sub_const E)

theorem hallPostAntipodalPair (R : ℝ) (hR : 0 < R) :
    (R^2 + R^2) / (2*R) - (4 / (6-1:ℝ)) * (R+R) = -(3/5) * R ∧
    -(3/5:ℝ) * R < 0 := by
  constructor
  · field_simp
    ring
  · exact mul_neg_of_neg_of_pos (by norm_num) hR

theorem heFarElectronConstant : (9/8 - 3/2 : ℝ) = -3/8 ∧ (-3/8 : ℝ) < 0 := by norm_num

def beTrialMean : ℝ := -6484955238738726694731131370425/475703581780714047471590040974

def beVarianceUpper : ℝ :=
  3821747077250046774796695643483949603694828890903751191621343483138664394834170264735997932330243391 /
  9029611277078936353266208666278538648167860853026260930179695144513818031849392925420127250459690500

theorem beTempleRationalCertificate :
    beTrialMean - beVarianceUpper / (-10-beTrialMean) =
      -947952515647457365502416082088351587624705628496697384189901910155944134 /
      68947686377746791839049420189924343693248715882321983586099988960008125 ∧
    -13.748867 < beTrialMean - beVarianceUpper / (-10-beTrialMean) := by
  norm_num [beTrialMean, beVarianceUpper]

/-- Temple's inequality for a spectral probability measure supported at the
ground energy and above a known excited-level floor. -/
theorem templeMomentBound (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    (E μ b : ℝ) (hμ : μ < b) (hmean : ∫ x, x ∂ν = μ)
    (hi : MeasureTheory.Integrable (fun x : ℝ => x) ν)
    (hv : MeasureTheory.Integrable (fun x : ℝ => (x - μ)^2) ν)
    (hs : ∀ᵐ x ∂ν, x = E ∨ (E ≤ x ∧ b ≤ x)) :
    μ - (∫ x, (x - μ)^2 ∂ν) / (b - μ) ≤ E := by
  have h := MeasureTheory.integral_nonneg_of_ae (μ := ν) (f := fun x : ℝ =>
      (x - μ)^2 + (2*μ-E-b) * x + (E*b-μ^2)) (by
    filter_upwards [hs] with x hx
    change 0 ≤ (x - μ)^2 + (2*μ-E-b) * x + (E*b-μ^2)
    rcases hx with rfl | ⟨he, hb⟩
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hb)])
  have hlin := hi.const_mul (2*μ-E-b)
  have hsum : MeasureTheory.Integrable (fun x : ℝ => (x-μ)^2 + (2*μ-E-b)*x) ν := hv.add hlin
  rw [MeasureTheory.integral_add hsum (MeasureTheory.integrable_const (E*b-μ^2)),
      MeasureTheory.integral_add hv hlin, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, hmean] at h
  rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hμ)]
  nlinarith

theorem beTempleEnergy (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    (E : ℝ) (hm : ∫ x, x ∂ν = beTrialMean)
    (hi : MeasureTheory.Integrable (fun x : ℝ => x) ν)
    (hv : MeasureTheory.Integrable (fun x : ℝ => (x-beTrialMean)^2) ν)
    (hvar : ∫ x, (x-beTrialMean)^2 ∂ν ≤ beVarianceUpper)
    (hs : ∀ᵐ x ∂ν, x = E ∨ (E ≤ x ∧ -10 ≤ x)) :
    -13.748867 < E ∧ 2.251 < E + 16 := by
  have hb : beTrialMean < -10 := by norm_num [beTrialMean]
  have ht := templeMomentBound ν E beTrialMean (-10) hb hm hi hv hs
  have hd := div_le_div_of_nonneg_right hvar (sub_nonneg.mpr hb.le)
  have hn := beTempleRationalCertificate.2
  constructor <;> linarith

theorem beDirichletBallGap :
    (6 * (-11/25) - (-11/25 + 269/50) * (1 + 2 * (87606380856030001/1000000000000000000))
      - (4/(4/5) + 4/4 + 4/25 + 8/(12/5) + 8/(129/10) + 8/(29/2))/2 : ℝ)
      = -429534053761084944578009/31175000000000000000000 ∧
    (-429534053761084944578009/31175000000000000000000 : ℝ) > -13.778158 ∧
    (-13.778158 : ℝ) > -14.667356 + 889/1000 := by norm_num

end
end W4Ionization.Obstructions
