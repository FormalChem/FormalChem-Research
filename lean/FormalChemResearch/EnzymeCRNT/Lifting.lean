module

public import FormalChemResearch.EnzymeCRNT.Lyapunov

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Matrix Set Filter Topology
open Chemlib.Dynamics.LaSalle

variable {n : ℕ}

theorem quadratic_continuous (A : Square n) : Continuous (quadratic A) := by
  unfold quadratic
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem quadratic_scale (A : Square n) (v : Fin n → ℝ) (c : ℝ) :
    quadratic A (c • v) = c ^ 2 * quadratic A v := by
  simp [quadratic, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]

theorem quadratic_bound (A : Square n)
    (h : ∀ v, v ≠ 0 → 0 < quadratic A v) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, a * (v ⬝ᵥ v) ≤ quadratic A v := by
  by_cases hs : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
  · let f := fun v => quadratic A v / (v ⬝ᵥ v)
    have hn {v : Fin n → ℝ} (hv : v ∈ Metric.sphere (0 : Fin n → ℝ) 1) : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hp (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
    have cf : ContinuousOn f (Metric.sphere 0 1) :=
      (quadratic_continuous A).continuousOn.div (by simp only [dotProduct]; fun_prop)
        (fun v hv => (hp v (hn hv)).ne')
    obtain ⟨w,hw,hm⟩ := (isCompact_sphere _ _).exists_isMinOn hs cf
    refine ⟨f w, div_pos (h _ (hn hw)) (hp _ (hn hw)), fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv,quadratic]
    have nv := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp [norm_smul,nv.ne']
    have he := (le_div_iff₀ (hp _ (hn hu))).mp (hm hu)
    rw [quadratic_scale, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
    apply le_of_mul_le_mul_left _ (show 0 < (‖v‖⁻¹)^2 by positivity)
    convert he using 1
    ring
  · refine ⟨1,zero_lt_one,fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv,quadratic]
    · exact (hs ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv]⟩).elim

theorem witness_pullback {J K U V P : Square n} (h : U * J = K * U)
    (hu : V * U = 1) (hv : U * V = 1) (hw : Witness K P) :
    Witness J (Uᵀ * P * U) := by
  obtain ⟨hs,⟨a,ha,hd⟩,v,hv'⟩ := hw
  have eq (A : Square n) (x : Fin n → ℝ) :
      quadratic (Uᵀ * A * U) x = quadratic A (U *ᵥ x) := by
    simp only [quadratic, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨by simp [hs,Matrix.mul_assoc], ?_, V *ᵥ v, ?_⟩
  · rw [pullback_identity h]
    apply quadratic_bound
    intro x hx
    rw [eq]
    have hne : U *ᵥ x ≠ 0 := by
      intro he
      apply hx
      simpa [Matrix.mulVec_mulVec,hu] using congrArg (Matrix.mulVec V) he
    exact lt_of_lt_of_le (mul_pos ha (show 0 < (U *ᵥ x) ⬝ᵥ (U *ᵥ x) by simpa using dotProduct_star_self_pos_iff.mpr hne)) (hd _)
  · change 0 < quadratic _ _
    rw [eq, Matrix.mulVec_mulVec,hv,one_mulVec]
    exact hv'

theorem fast_dissipation {l : ℝ} (hl : 0 < l) (x : Fin 2 → ℝ) :
    orbitalDerivative (fastBlock l).mulVec (quadratic (-fastForm l)) x =
      -FormalChem.Kinetics.OscillatoryInstability.energyForm 1 0 (x 0) (x 1) := by
  have he : (fastBlock l)ᵀ * (-fastForm l) + (-fastForm l) * fastBlock l = -(1 : Square 2) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, fast_identity hl]
  rw [quadratic_orbitalDerivative he]
  simp [quadratic, FormalChem.Kinetics.OscillatoryInstability.energyForm, dotProduct,
    Fin.sum_univ_two, pow_two]

theorem witness_open {J P : Square n} (hw : Witness J P) :
    ∀ᶠ K in 𝓝 J, Witness K P := by
  let f : Square n × (Fin n → ℝ) → ℝ :=
    fun z => quadratic (z.1ᵀ * P + P * z.1) z.2
  have cf : Continuous f := by
    unfold f
    simp only [quadratic, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.add_apply, Matrix.transpose_apply]
    fun_prop
  obtain ⟨hs,⟨a,ha,hd⟩,hv⟩ := hw
  have incl : {J} ×ˢ Metric.sphere (0 : Fin n → ℝ) 1 ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨K,x⟩ ⟨rfl : K = J,hx⟩
    have hne : x ≠ 0 := by rintro rfl; simp at hx
    have hpos : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.mpr hne
    exact (mul_pos ha hpos).trans_le (hd x)
  obtain ⟨U,V,ho,_,hu,hv',hi⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_Ioi.preimage cf) incl
  filter_upwards [ho.mem_nhds (hu (mem_singleton J))] with K hK
  refine ⟨hs,quadratic_bound _ ?_,hv⟩
  intro x hx
  have h : 0 < quadratic (Kᵀ * P + P * K) (‖x‖⁻¹ • x) :=
    hi (show (K,‖x‖⁻¹ • x) ∈ U ×ˢ V from ⟨hK,hv' (by simp [norm_smul,hx])⟩)
  rw [quadratic_scale] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem witness_affine {J P : Square n} (hw : Witness J P) (B : Square n) :
    ∀ᶠ M : ℝ in atTop, Witness (J + M⁻¹ • B) P := by
  have lim : Tendsto (fun M : ℝ => J + M⁻¹ • B) atTop (𝓝 J) := by
    simpa using (tendsto_const_nhds (x := J)).add
      ((show Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul (tendsto_const_nhds (x := B)))
  exact lim.eventually (witness_open hw)
