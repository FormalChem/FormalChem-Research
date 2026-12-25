module

public import FormalChemResearch.RefinedBMV.Strip
public import FormalChemResearch.RefinedBMV.Endpoints

public section
namespace FormalChemResearch.RefinedBMV
open Matrix NormedSpace Strip Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
variable {d m : ℕ} {A B P : Mat d}

theorem positive_log (ha : A.PosDef) :
    ∃ H : Mat d, H.IsHermitian ∧ exp H = A := by
  let : NormedAlgebra ℝ (Mat d) := NormedAlgebra.restrictScalars ℝ ℂ _
  exact ⟨CFC.log A, isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log,
    CFC.exp_log A ha.isStrictlyPositive⟩

theorem positive_half_log (ha : A.PosDef) :
    ∃ H : Mat d, H.IsHermitian ∧ flow H 2 = A := by
  obtain ⟨H,hH,rfl⟩ := positive_log ha
  refine ⟨(2:ℝ)⁻¹ • H,hH.smul (isSelfAdjoint_iff.mpr (star_trivial _)),?_⟩
  rw [flow,← Complex.coe_smul,smul_smul]
  norm_num

theorem positive_sandwich (hp : P.PosDef) (hb : B.PosDef) : (P*B*P).PosDef := by
  have h : (P*B*P).PosSemidef := by
    simpa only [hp.isHermitian.eq] using hb.posSemidef.conjTranspose_mul_mul_same P
  exact h.posDef_iff_isUnit.mpr ((hp.isUnit.mul hb.isUnit).mul hp.isUnit)

private theorem alt_strict (hp : P.PosDef) (hb : B.PosDef) (hm : 0 < m) :
    ((P*B*P)^m).trace.re ≤ (P^(2*m)*B^m).trace.re := by
  obtain ⟨H,hH,eH⟩ := positive_half_log hb
  obtain ⟨K,hK,eK⟩ := positive_log hp
  obtain ⟨L,hL,eL⟩ := positive_half_log (positive_sandwich hp hb)
  have h := trace_interpolation hH hK hL m hm (by rw [eH,eK,eL])
  have e : flow K 2 = P^2 := by
    simpa [eK] using flow_pow K 1 2
  rw [eL,eH,e,← pow_mul,trace_mul_comm] at h
  exact h

theorem psd_extension {f g : Mat d → Mat d → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (h : ∀ P B, P.PosDef → B.PosDef → f P B ≤ g P B)
    (hp : P.PosSemidef) (hb : B.PosSemidef) : f P B ≤ g P B := by
  let u := fun t : ℝ => (P+t • (1:Mat d),B+t • (1:Mat d))
  have ht : Tendsto u (𝓝[>] 0) (𝓝 (P,B)) := by
    have hc : Continuous u := by unfold u; fun_prop
    simpa [u] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto_of_tendsto (hf.continuousAt.tendsto.comp ht)
    (hg.continuousAt.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have e := (PosDef.one (n := Fin d) (R := ℂ)).smul (show 0 < t from ht')
  exact h _ _ (PosDef.posSemidef_add hp e) (PosDef.posSemidef_add hb e)

theorem trace_sandwich_le (hp : P.PosSemidef) (hb : B.PosSemidef) (hm : 0 < m) :
    ((P*B*P)^m).trace.re ≤ (P^(2*m)*B^m).trace.re := by
  refine psd_extension (f := fun P B => ((P*B*P)^m).trace.re)
    (g := fun P B => (P^(2*m)*B^m).trace.re) ?_ ?_
    (fun _ _ hp hb => alt_strict hp hb hm) hp hb
  all_goals unfold Function.uncurry; fun_prop

theorem root_power (ha : A.PosSemidef) (hm : 0 < m) :
    (A^(1/(m:ℝ)))^m = A := by
  rw [← CFC.rpow_natCast _ m, CFC.rpow_rpow_of_exponent_nonneg _ _ _
    (by positivity) (by positivity) ha.nonneg, div_mul_cancel₀ _ (by positivity),
    CFC.rpow_one _ ha.nonneg]

theorem arakiLiebThirring (hp : P.PosSemidef) (hb : B.PosSemidef) (hm : 0 < m) :
    ((P^(1/(m:ℝ))*B*P^(1/(m:ℝ)))^m).trace.re ≤ (P^2 * B^m).trace.re := by
  have h := trace_sandwich_le (P := P^(1/(m:ℝ))) CFC.rpow_nonneg.posSemidef hb hm
  rw [Nat.mul_comm 2 m,pow_mul,root_power hp hm] at h
  exact h

theorem trace_root_mul_pow_le (ha : A.PosSemidef) (hb : B.PosSemidef) (hm : 0 < m) :
    ((A^(1/(m:ℝ))*B)^m).trace.re ≤ (A*B^m).trace.re := by
  let X := A^(1/(m:ℝ))
  have e : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X CFC.rpow_nonneg
  have h := trace_sandwich_le (CFC.sqrt_nonneg X).posSemidef hb hm
  rw [trace_mul_pow_comm (_ * B),← Matrix.mul_assoc,e,pow_mul,sq,e,root_power ha hm] at h
  exact h

theorem refinedBMV_E1m_psd (d m : ℕ) (hm : 0 < m) : ConjectureE d 1 m := by
  intro A B ha hb
  rw [Nat.cast_one,average_swap,average_single,trace_mul_comm (B^m)]
  exact trace_root_mul_pow_le ha hb hm

end FormalChemResearch.RefinedBMV
