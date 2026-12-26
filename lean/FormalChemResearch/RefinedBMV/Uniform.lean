module

public import FormalChemResearch.RefinedBMV.Euler
public import FormalChemResearch.RefinedBMV.Words

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d]

def approximant (H B : Mat d) (m n : ℕ) (z : ℂ) : Mat d :=
  (exp ((n:ℂ)⁻¹ • H) + z • ((n:ℂ)⁻¹ • B))^(n+m)

omit [NeZero d] in
private theorem eval_exp {K : Type} [TopologicalSpace K] [CompactSpace K] (z : K)
    (F : C(K, Mat d)) : (exp F) z = exp (F z) := by
  let : NormedAlgebra ℚ C(K, Mat d) := NormedAlgebra.restrictScalars ℚ ℂ _
  let ev : C(K, Mat d) →+* Mat d :=
    { toFun := fun f => f z, map_zero' := rfl, map_one' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  exact NormedSpace.map_exp ev (continuous_eval_const z) F

theorem uniform_product (H B : Mat d) (m : ℕ) :
    TendstoLocallyUniformlyOn (approximant H B m)
      (fun z => exp (H + z • B)) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with e | e
  · simp [e]
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := e.to_subtype
  let : NormedAlgebra ℝ (Mat d) := NormedAlgebra.restrictScalars ℝ ℂ _
  let : NormedAlgebra ℚ C(K, Mat d) := NormedAlgebra.restrictScalars ℚ ℂ _
  let X : C(K, Mat d) := ContinuousMap.const K H
  let Y : C(K, Mat d) := ⟨fun z => (z:ℂ) • B,by fun_prop⟩
  let f : ℝ → C(K, Mat d) := fun t => exp (t • X) + t • Y
  have zero (Z : C(K, Mat d)) : (0:ℝ) • Z = 0 := by
    apply ContinuousMap.ext; intro z; simp
  have h0 : f 0 = 1 := by simp [f,zero]
  have hf : HasDerivAt f (X+Y) 0 := by
    simpa [f,zero,Pi.add_def] using (hasDerivAt_exp_smul_const X (0:ℝ)).add
      ((hasDerivAt_id' (0:ℝ)).smul_const Y)
  have ht : Tendsto (fun n : ℕ => f (n:ℝ)⁻¹) atTop (𝓝 1) :=
    h0 ▸ hf.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := (euler_product hf h0).mul (ht.pow m)
  simp only [one_pow,mul_one,← pow_add] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
  rw [dist_eq_norm] at hn
  have he := (ContinuousMap.norm_coe_le_norm _ (⟨z,hz⟩ : K)).trans_lt hn
  rw [dist_comm,dist_eq_norm]
  simpa only [ContinuousMap.sub_apply,ContinuousMap.pow_apply,f,ContinuousMap.add_apply,
    eval_exp,ContinuousMap.smul_apply,X,ContinuousMap.const_apply,Y,ContinuousMap.coe_mk,
    ← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_comm (n:ℂ)⁻¹ z,
    approximant] using he

end
end FormalChemResearch.RefinedBMV
