module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InnerProjection
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellSum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

open HeShell

namespace HeShell

theorem pair_off {n : ℕ} (hn : 2 ≤ n) (u : PairL) :
    ⟪he1sPairValue,pPair n u⟫_ℂ = 0 := by
  rw [pPair_eq,packPair,inner_add_right]
  have h (b : Bool) (f : Orb) : ⟪he1sPairValue,put b e0 (pN n f)⟫_ℂ = 0 := by
    rw [← he_tens b,put_inner,take_put,he_inner_one e_norm,one_smul,perp_e hn]
  rw [h,h,add_zero]

theorem shell_mass (u : PairL) :
    ‖⟪he1sPairValue,u⟫_ℂ‖^2 + ‖pPair 2 u‖^2 + ‖pPair 3 u‖^2 ≤ ‖u‖^2 := by
  let c := ⟪he1sPairValue,u⟫_ℂ
  let v := c • he1sPairValue
  have hs n (h : 2 ≤ n) : ⟪v,pPair n u⟫_ℂ = 0 := by
    rw [show v = c • he1sPairValue from rfl,inner_smul_left,pair_off h,mul_zero]
  have a := shell_projection 2 (by decide) (by decide) u
  have b := shell_projection 3 (by decide) (by decide) u
  have ho : ⟪v+pPair 2 u,pPair 3 u⟫_ℂ = 0 := by
    rw [inner_add_left,hs _ (by decide),pair_orth (by decide) (by decide) a.1 b.1,add_zero]
  have hv : ⟪v,u⟫_ℂ = (‖c‖:ℂ)^2 := by
    rw [show v = c • he1sPairValue from rfl,inner_smul_left]
    exact Complex.conj_mul' _
  have h := sq_nonneg ‖v+pPair 2 u+pPair 3 u-u‖
  rw [norm_sub_sq (𝕜 := ℂ),add_sq_of_orth ho,
    add_sq_of_orth (hs 2 (by decide)),
    inner_add_left,inner_add_left,hv,a.2,b.2] at h
  simp only [v,c,norm_smul,mul_pow,he1sPairValue_norm,RCLike.re_to_complex,Complex.add_re,
    ← Complex.ofReal_pow,Complex.ofReal_re] at h
  linarith only [h]

theorem spatial_separator (u : H1) :
    -(35/16 : ℝ)*‖val u‖^2 - 29/16 * ‖⟪he1sPairValue,val u⟫_ℂ‖^2 ≤ energyOf u := by
  linarith only [shell_mass (val u),two_shell_bound u,inner_projection u]

end HeShell

theorem real_he_sharp_separator (G : fermionGraph 2) :
    -(35/16 : ℝ) * ‖fermionGraphValue 2 G‖^2 -
      29/16 * ‖⟪he1s2SingletValue,fermionGraphValue 2 G⟫_ℂ‖^2 ≤
      formEnergy 2 (graphFormVector G) := by
  have hm : ‖fermionGraphValue 2 G‖^2 = ∑ s, ‖val (G.val s)‖^2 := by
    change ‖(fermionGraphValue 2 G).val‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hm,he1s2SingletValue,← hePairCoeff_mass,← coulombFormOperator_inner,graph_form,
    Complex.re_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun s _ => spatial_separator (G.val s)

end
end AtomicIonization.Unconditional
