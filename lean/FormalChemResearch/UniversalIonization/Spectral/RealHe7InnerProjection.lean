module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellSchur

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

private theorem pointwise_dual {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    2*(star w*z).re - r * ‖w‖^2 ≤ ‖z‖^2 / r := by
  have h := sq_nonneg ‖(r:ℂ) • w - z‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg hr.le,inner_smul_left,Complex.conj_ofReal,RCLike.inner_apply] at h
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im] at h ⊢
  apply (le_div_iff₀ hr).mpr
  linarith only [h]

theorem dual_bound (u : H1) (g : PairL) (hg : dw g) :
    2*(⟪g,val u⟫_ℂ).re - distMom 1 g ≤ W2 (val u) := by
  have hi := OAI.Coulomb.integrable_star_mul (Lp.memLp g) (Lp.memLp (val u))
  have hd : Integrable (fun x => sep x ^ 1 * ‖g x‖^2) := by
    refine (OAI.Coulomb.integrable_star_mul (Lp.memLp (timesD g)) (Lp.memLp g)).norm.congr ?_
    filter_upwards [timesD_ae hg] with x hx
    rw [hx,norm_mul,norm_star,norm_smul,Real.norm_of_nonneg (show 0 ≤ sep x from norm_nonneg _),
      pow_one,sq,mul_assoc]
  have hw : Integrable (fun x => ‖val u x‖^2 / sep x) :=
    pair_integrable (N := 2) 0 1 (by decide) (f := val u) (g := fun a => grad u 0 a)
      (Lp.memLp _) (fun a => Lp.memLp _) (fun a => (mem_weakGraph _ _).mp u.property (0,a))
  have he : (∫ x, (star (g x) * val u x).re) = (∫ x, star (g x) * val u x).re := integral_re hi
  have hr : Integrable (fun x => (star (g x) * val u x).re) := hi.re
  rw [pair_inner,← he,← integral_const_mul,distMom,← integral_sub (hr.const_mul 2) hd,W2]
  apply integral_mono_ae ((hr.const_mul 2).sub hd) hw
  filter_upwards [configuration_pair_ne (N := 2) 0 1 (by decide)] with x hx
  rw [Pi.sub_apply,pow_one]
  exact pointwise_dual (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _ _

theorem scaled_proj {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) (u : PairL) (z : ℝ) :
    (⟪(z:ℂ) • pPair n u,u⟫_ℂ).re = z * ‖pPair n u‖ ^ 2 := by
  rw [inner_smul_left,Complex.conj_ofReal,(shell_projection n hn hn' u).2,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

end HeShell

theorem inner_projection (u : H1) :
    5/16 * ‖pPair 2 (val u)‖^2 + 5/144 * ‖pPair 3 (val u)‖^2 ≤ W2 (val u) := by
  let a : ℝ := 5/16
  let b : ℝ := 5/144
  have hx := shell_smul (shell_projection 2 (by decide) (by decide) (val u)).1 (a:ℂ)
  have hy := shell_smul (shell_projection 3 (by decide) (by decide) (val u)).1 (b:ℂ)
  have h := dual_bound u _ ((shell_dw (by decide) hx).add (shell_dw (by decide) hy))
  rw [inner_add_left,Complex.add_re,scaled_proj (by decide : 2 ≤ 2) (by decide),
    scaled_proj (by decide : 2 ≤ 3) (by decide)] at h
  have hs := shell_schur _ _ hx hy
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,a,b] at hs
  unfold a b at h
  linarith only [h,hs]

end
end AtomicIonization.Unconditional
