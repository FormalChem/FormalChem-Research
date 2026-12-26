module

public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasWeakImage

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

namespace Hylleraas

theorem singlet_inner {f y : X → ℝ} (hf : MemLp f 2) (hy : MemLp y 2)
    (hs : Symm f) (ht : Symm y) :
    ⟪singlet hf hs, singlet hy ht⟫_ℂ = ↑(∫ x, f x * y x) := by
  have he : ⟪asLp hf,asLp hy⟫_ℂ = ↑(∫ x, f x*y x) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [asLp_ae hf,asLp_ae hy] with x hx hz
    simp only [RCLike.inner_apply,hx,hz,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  change ⟪(singlet hf hs).val,(singlet hy ht).val⟫_ℂ = _
  rw [PiLp.inner_apply]
  change ∑ i, ⟪heSingletSpin i • asLp hf, heSingletSpin i • asLp hy⟫_ℂ = _
  simp only [inner_smul_left,inner_smul_right,← mul_assoc,Complex.mul_conj',← Finset.sum_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_sum,heSingletSpin_mass,Complex.ofReal_one,one_mul,he]

def rawGraph := trial_solution.graph valueSum_symm
def rawImage := singlet trial_solution.out imageSum_symm

theorem raw_value : fermionGraphValue 2 rawGraph = singlet trial_solution.mem valueSum_symm :=
  trial_solution.graph_value valueSum_symm

theorem raw_mass : ‖fermionGraphValue 2 rawGraph‖ ^ 2 = normSq := by
  rw [raw_value,norm_sq_eq_re_inner (𝕜 := ℂ),singlet_inner]
  change (∫ x, valueSum trial x * valueSum trial x) = normSq
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => tau p * tau p))
  exact integral_congr_ae (valueSum_eq.mono fun _ hx => congrArg (fun z => z*z) hx)

theorem raw_pair : ⟪fermionGraphValue 2 rawGraph,rawImage⟫_ℂ = (numerator : ℂ) := by
  rw [raw_value,rawImage,singlet_inner]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => tau p * image p))
  exact integral_congr_ae (valueSum_eq.mono fun x hx => congrArg (· * image (pt x)) hx)

theorem raw_weakImage : HeWeakImage rawGraph rawImage := trial_weakImage

theorem raw_energy : formEnergy 2 (graphFormVector rawGraph) = numerator := by
  rw [← coulombFormOperator_inner,raw_weakImage,raw_pair,Complex.ofReal_re]

theorem raw_residual :
    ‖rawImage - (mu : ℂ) • fermionGraphValue 2 rawGraph‖ ^ 2 = normSq * variance := by
  let p := fun x => imageSum trial x - mu * valueSum trial x
  have hm : MemLp p 2 := trial_solution.out.sub (trial_solution.mem.const_mul mu)
  have hs : Symm p := by
    intro x
    unfold p
    rw [imageSum_symm,valueSum_symm]
  have he : rawImage - (mu : ℂ) • fermionGraphValue 2 rawGraph = singlet hm hs := by
    rw [raw_value,rawImage]
    apply Subtype.ext
    apply PiLp.ext
    intro i
    let V := singlet trial_solution.mem valueSum_symm
    let Y := singlet trial_solution.out imageSum_symm
    change Y.val i - (mu:ℂ) • V.val i = _
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Y.val i) ((mu:ℂ) • V.val i),
      Lp.coeFn_smul (mu:ℂ) (V.val i), singlet_ae trial_solution.out imageSum_symm i,
      singlet_ae trial_solution.mem valueSum_symm i,singlet_ae hm hs i] with x h1 h2 h3 h4 h5
    change Y.val i x = _ at h3
    change V.val i x = _ at h4
    change (Y.val i - (mu:ℂ) • V.val i) x = (singlet hm hs).val i x
    rw [h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,h5]
    simp only [p,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [he,norm_sq_eq_re_inner (𝕜 := ℂ),singlet_inner,← residual_integral]
  change (∫ x, p x * p x) = _
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun z => (image z - mu*tau z)^2))
  apply integral_congr_ae
  filter_upwards [valueSum_eq] with x hx
  change p x * p x = (image (pt x) - mu*tau (pt x))^2
  rw [← sq]
  unfold p
  rw [hx,imageSum_eq]

def scale : ℝ := (Real.sqrt normSq)⁻¹

theorem scale_sq : scale ^ 2 = normSq⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt norm_pos.le]

end Hylleraas

open Hylleraas

/-- The normalized spatial singlet, with the continuous representative at collisions. -/
def he22Spatial (x y : Space) : ℂ :=
  ↑(Hylleraas.scale * (trial.map fun w => w.value (stu (x,y))).sum)

theorem he22Spatial_ae : ∀ᵐ p : Space × Space,
    he22Spatial p.1 p.2 = ↑(Hylleraas.scale * tau p) := by
  filter_upwards [tau_eq] with p hp
  rw [he22Spatial,hp]

theorem he22Spatial_memLp : MemLp (fun p : Space × Space => he22Spatial p.1 p.2) 2 :=
  ((tau_memLp.const_mul Hylleraas.scale).ofReal (K := ℂ)).ae_eq
    (he22Spatial_ae.mono fun _ h => h.symm)

theorem he22Spatial_norm : (∫ p : Space × Space, ‖he22Spatial p.1 p.2‖ ^ 2) = 1 := by
  calc
    _ = ∫ p, Hylleraas.scale ^ 2 * (tau p * tau p) := by
      apply integral_congr_ae
      filter_upwards [he22Spatial_ae] with p hp
      rw [hp,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq (tau p)]
    _ = 1 := by
      rw [integral_const_mul,scale_sq]
      exact inv_mul_cancel₀ norm_pos.ne'

def he22Trial : fermionGraph 2 := (Hylleraas.scale : ℂ) • rawGraph
def he22NormalizedValue : fermionSpace 2 := fermionGraphValue 2 he22Trial
def he22Image : fermionSpace 2 := (Hylleraas.scale : ℂ) • rawImage

attribute [local irreducible] fermionGraph fermionGraphValue graphFormVector
  coulombFormOperator formEnergy rawGraph rawImage

theorem he22_component (i : Spins 2) : ∀ᵐ x : Configuration 2,
    graphComponent i none he22Trial x = heSingletSpin i * he22Spatial (x 0) (x 1) := by
  have e : graphComponent i none he22Trial =
      (Hylleraas.scale : ℂ) • (Hylleraas.singlet trial_solution.mem valueSum_symm).val i := by
    rw [he22Trial,map_smul,graphComponent_apply,← fermionGraphValue_apply,raw_value]
  rw [e]
  filter_upwards [Lp.coeFn_smul (Hylleraas.scale : ℂ)
    ((Hylleraas.singlet trial_solution.mem valueSum_symm).val i),singlet_ae trial_solution.mem valueSum_symm i,
    valueSum_eq,pt_mp.quasiMeasurePreserving.ae he22Spatial_ae] with x h1 h2 h3 h4
  change he22Spatial (x 0) (x 1) = _ at h4
  rw [h1,Pi.smul_apply,smul_eq_mul,h2,h3,h4,Complex.ofReal_mul]
  ring

theorem he22NormalizedValue_ae (i : Spins 2) : ∀ᵐ x : Configuration 2,
    he22NormalizedValue.val i x = heSingletSpin i * he22Spatial (x 0) (x 1) := by
  rw [he22NormalizedValue,fermionGraphValue_apply,← graphComponent_apply]
  exact he22_component i

theorem he22_sobolev : SobolevFermion (graphFormVector he22Trial) :=
  graphFormVector_sobolev _

theorem he22_weakImage : HeWeakImage he22Trial he22Image := by
  intro G
  simp only [he22Trial,he22Image,map_smul,
    inner_smul_right G _ (Hylleraas.scale : ℂ),
    inner_smul_right (fermionGraphValue 2 G) rawImage (Hylleraas.scale : ℂ),raw_weakImage G]

theorem he22_norm : ‖fermionGraphValue 2 he22Trial‖ ^ 2 = 1 := by
  rw [he22Trial,map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    scale_sq,raw_mass,inv_mul_cancel₀ norm_pos.ne']

private theorem scaled_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (h : ⟪x,y⟫_ℂ = (numerator : ℂ)) :
    (⟪(Hylleraas.scale : ℂ) • x,(Hylleraas.scale : ℂ) • y⟫_ℂ).re = mu := by
  rw [inner_smul_left,inner_smul_right,h,Complex.conj_ofReal,← mul_assoc,
    ← sq,← Complex.ofReal_pow,scale_sq,← Complex.ofReal_mul,Complex.ofReal_re,mu,div_eq_inv_mul]

theorem he22_energy : formEnergy 2 (graphFormVector he22Trial) = mu := by
  rw [← coulombFormOperator_inner,he22_weakImage,he22Trial,he22Image,map_smul]
  exact scaled_pair _ _ raw_pair

theorem he22_variance :
    ‖he22Image - (mu : ℂ) • fermionGraphValue 2 he22Trial‖ ^ 2 = variance := by
  rw [he22Image,he22Trial,map_smul,smul_comm (mu : ℂ),← smul_sub,
    norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,scale_sq,raw_residual,
    ← mul_assoc,inv_mul_cancel₀ norm_pos.ne',one_mul]

theorem he22_certificate :
    HeWeakImage he22Trial he22Image ∧ ‖he22NormalizedValue‖ ^ 2 = 1 ∧
    formEnergy 2 (graphFormVector he22Trial) = mu ∧
    ‖he22Image - (mu : ℂ) • he22NormalizedValue‖ ^ 2 = variance ∧
    mu ≤ -(2903723928250691/1000000000000000 : ℝ) ∧ mu < -(5/2 : ℝ) ∧
    -(1451869/500000 : ℝ) ≤ mu - variance / (-(5/2) - mu) ∧
    2 * infidelity / (2-infidelity) ≤ (3/500:ℝ)^2 :=
  ⟨he22_weakImage,he22_norm,he22_energy,he22_variance,certificate.2⟩

end
end AtomicIonization.Unconditional
