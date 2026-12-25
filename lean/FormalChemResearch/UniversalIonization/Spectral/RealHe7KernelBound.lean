module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Kernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open HeSpatial
open OAI.Coulomb (fiberContract fiberContract_memLp tensorPair_memLp integral_tensorPair
  inner_toLp_complex norm_toLp_sq_complex integrable_star_mul memLp_fiber_ae)

def columnZ (Z : ℝ) (φ : Wave) := fiberContract (μ := volume) (hyd1s Z) (waveFn φ)
def residualZ (Z : ℝ) (φ : Wave) : Wave :=
  fun x y => φ x y - columnZ Z φ x * hyd1s Z y

def flipWave (φ : Wave) : Wave := fun x y => φ y x

theorem flipWave_mem {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    MemLp (waveFn (flipWave φ)) 2 := hm.comp_measurePreserving Measure.measurePreserving_swap

theorem flipWave_mass (φ : Wave) : waveMass (flipWave φ) = waveMass φ :=
  Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p => ‖waveFn φ p‖ ^ 2)

theorem columnZ_mem (Z : ℝ) {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    MemLp (columnZ Z φ) 2 := fiberContract_memLp (Lp.memLp (hyd1s Z)) hm

theorem residualZ_mem (Z : ℝ) {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    MemLp (waveFn (residualZ Z φ)) 2 :=
  hm.sub (tensorPair_memLp (columnZ_mem Z hm) (Lp.memLp (hyd1s Z)))

theorem hyd1s_real {Z : ℝ} (hZ : 0 < Z) :
    ∀ᵐ x, star (hyd1s Z x) = hyd1s Z x := by
  filter_upwards [hyd1s_ae hZ] with x hx
  rw [hx,hydFn,Complex.star_def,Complex.conj_ofReal]

theorem columnZ_symm (Z : ℝ) {φ : Wave} (hm : MemLp (waveFn φ) 2)
    (hs : ∀ᵐ p : P, φ p.1 p.2 = φ p.2 p.1) :
    ∀ᵐ x, columnZ Z φ x = conj (Rφ φ (hyd1s Z) x) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hs, Rφ_ae hm (hyd1s Z)] with x hx hx'
  rw [hx',kernelFn_conj,starRingEnd_self_apply]
  exact integral_congr_ae (hx.mono fun y hy => congrArg (star (hyd1s Z y) * ·) hy)

theorem residualZ_mass {Z : ℝ} (hZ : 0 < Z) {φ : Wave} (hf : MemLp (waveFn φ) 2)
    (hs : ∀ᵐ p : P, φ p.1 p.2 = φ p.2 p.1) :
    waveMass (residualZ Z φ) = waveMass φ - ‖Rφ φ (hyd1s Z)‖^2 := by
  let a := columnZ Z φ
  let v := fun p : P => a p.1 * hyd1s Z p.2
  have ha : MemLp a 2 := columnZ_mem Z hf
  have hv : MemLp v 2 := tensorPair_memLp ha (Lp.memLp _)
  have he : ⟪hv.toLp v,hf.toLp (waveFn φ)⟫_ℂ = ↑(∫ x, ‖a x‖^2) := by
    rw [inner_toLp_complex]
    refine (integral_tensorPair ha (Lp.memLp (hyd1s Z)) hf).trans ?_
    change (∫ x, star (a x) * a x) = _
    rw [← inner_toLp_complex ha ha,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,norm_toLp_sq_complex ha]
  have hm : (∫ p, ‖v p‖^2) = ∫ x, ‖a x‖^2 := by
    simp only [v,norm_mul,mul_pow]
    rw [Measure.volume_eq_prod,integral_prod_mul (fun x => ‖a x‖^2) (fun x => ‖hyd1s Z x‖^2),
      ← lp_norm_sq,hyd1s_norm_sq hZ,mul_one]
  have hc : ‖Rφ φ (hyd1s Z)‖ ^ 2 = ∫ x, ‖a x‖^2 := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [columnZ_symm Z hf hs] with x hx
    rw [show a x = _ from hx, Complex.norm_conj]
  rw [hc]
  change (∫ p, ‖(waveFn φ-v) p‖^2) = (∫ p, ‖waveFn φ p‖^2) - _
  rw [← norm_toLp_sq_complex (hf.sub hv), MemLp.toLp_sub hf hv, norm_sub_sq (𝕜 := ℂ),
    inner_re_symm,he,norm_toLp_sq_complex hf,norm_toLp_sq_complex hv,hm]
  change (∫ p, ‖waveFn φ p‖^2) - 2 * (∫ x, ‖a x‖^2) + (∫ x, ‖a x‖^2) = _
  ring

theorem residualZ_kernel {Z : ℝ} (hZ : 0 < Z) {φ : Wave} (hm : MemLp (waveFn φ) 2) (f : Orb) :
    Rφ (residualZ Z φ) f = Q₀Z Z (Rφ φ f) := by
  let e := hyd1s Z
  have hc : ⟪e,Rφ φ f⟫_ℂ = ∫ x, star (columnZ Z φ x) * f x := by
    rw [← inner_conj_symm, Rφ_pairing hm]
    have hi : Integrable (fun p : P => waveFn φ p * (star (f p.1) * e p.2)) :=
      hm.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp e))
    rw [Measure.volume_eq_prod, integral_prod _ hi, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [columnZ,fiberContract,Complex.star_def, ← integral_conj,
      ← integral_mul_const,map_mul,starRingEnd_self_apply,waveFn,e]
    apply integral_congr_ae
    filter_upwards [hyd1s_real hZ] with y hy
    rw [Complex.star_def] at hy
    rw [hy]
    ring
  rw [Q₀Z_apply,hc]
  apply Lp.ext
  filter_upwards [Rφ_ae (residualZ_mem Z hm) f, Rφ_ae hm f,
    Lp.coeFn_sub (Rφ φ f) ((∫ x, star (columnZ Z φ x) * f x) • e),
    Lp.coeFn_smul (∫ x, star (columnZ Z φ x) * f x) e, hyd1s_real hZ,
    memLp_fiber_ae (flipWave_mem hm)] with y hy hx hs ht he hy'
  refine hy.trans (Eq.trans ?_ hs.symm)
  simp only [Pi.sub_apply,hx,ht,Pi.smul_apply,smul_eq_mul]
  have hi : Integrable (fun x => star (φ x y) * f x) := integrable_star_mul hy' (Lp.memLp f)
  have hj := (integrable_star_mul (columnZ_mem Z hm) (Lp.memLp f)).mul_const (e y)
  rw [kernelFn,kernelFn,← integral_mul_const, ← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [residualZ,star_sub,star_mul',he,e]
  ring

theorem pairMass_inner (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    pairMass Z φ = ‖⟪Rφ φ (hyd1s Z),hyd1s Z⟫_ℂ‖ ^ 2 := by
  rw [pairMass,Rφ_pairing hm]
  congr 2
  rw [← pairJoin_mp.integral_comp pairJoin.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  have hr : ∀ᵐ p : P, star (hyd1s Z p.2) = hyd1s Z p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hyd1s_real (by exact_mod_cast hZ))
  filter_upwards [pairJoin_mp.quasiMeasurePreserving.ae (hyd1sPair_ae Z),hr] with p hp hy
  rw [hp]
  change star (hyd1s Z p.1 * hyd1s Z p.2) * φ p.1 p.2 =
    φ p.1 p.2 * (star (hyd1s Z p.1) * hyd1s Z p.2)
  rw [star_mul',hy]
  ring

theorem kernel_perp {Z : ℝ} {φ : Wave} (hm : MemLp (waveFn φ) 2)
    (hs : ∀ᵐ p : P, φ p.1 p.2 = φ p.2 p.1) {f : Orb} (hf : perpZ Z f) :
    Rφ φ f = Rφ (flipWave (residualZ Z φ)) f := by
  have he : Rφ φ = Rφ (flipWave φ) := Rφ_congr hm hs
  rw [he]
  apply Lp.ext
  filter_upwards [Rφ_ae (flipWave_mem hm) f,
    Rφ_ae (flipWave_mem (residualZ_mem Z hm)) f,memLp_fiber_ae hm] with y hy hy' hm'
  refine hy.trans (Eq.trans ?_ hy'.symm)
  have h : (∫ x, star (hyd1s Z x) * f x) = 0 := (orb_inner _ _).symm.trans hf
  have hi : Integrable (fun x => star (φ y x) * f x) := integrable_star_mul hm' (Lp.memLp f)
  have hj := (integrable_star_mul (Lp.memLp (hyd1s Z)) (Lp.memLp f)).const_mul (star (columnZ Z φ y))
  unfold kernelFn flipWave residualZ
  simp only [star_sub,star_mul',sub_mul,mul_assoc]
  rw [integral_sub hi hj,integral_const_mul,h,mul_zero,sub_zero]

theorem residualZ_bounds (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ) :
    waveMass (residualZ Z φ) ≤ 1 - pairMass Z φ ∧
    1 - pairMass Z φ ≤ 2 * waveMass (residualZ Z φ) := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have hm := rep_mem h.2.2.2
  have hq := Q₀Z_sq hz (Rφ φ (hyd1s Z))
  rw [← residualZ_kernel hz hm, ← inner_conj_symm, Complex.norm_conj] at hq
  have hs := Rφ_sq (residualZ_mem Z hm) (hyd1s Z)
  rw [hyd1s_norm_sq hz,mul_one] at hs
  have ha := residualZ_mass hz hm h.symm_ae
  rw [h.mass] at ha
  rw [pairMass_inner Z hZ hm]
  constructor <;> linarith only [ha,hs,hq,sq_nonneg ‖Rφ (residualZ Z φ) (hyd1s Z)‖]

theorem kernel_on_complement (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ)
    (f : Orb) (hf : perpZ Z f) :
    ‖Rφ φ f‖^2 ≤ waveMass (residualZ Z φ) * ‖f‖^2 ∧
    ‖Q₀Z Z (γ φ f)‖ ≤ waveMass (residualZ Z φ) * ‖f‖ := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have hm := rep_mem h.2.2.2
  let t := waveMass (residualZ Z φ)
  have ht : 0 ≤ t := integral_nonneg fun _ => by positivity
  have aux (v : Orb) (hv : perpZ Z v) : ‖Rφ φ v‖^2 ≤ t * ‖v‖^2 := by
    rw [kernel_perp hm h.symm_ae hv]
    exact (Rφ_sq (flipWave_mem (residualZ_mem Z hm)) v).trans_eq (by rw [flipWave_mass])
  refine ⟨aux f hf, ?_⟩
  let g := Q₀Z Z (γ φ f)
  have hg : ⟪g,γ φ f⟫_ℂ = ⟪g,g⟫_ℂ := by
    have hfix : Q₀Z Z g = g := by
      have hg' : ⟪hyd1s Z,g⟫_ℂ = 0 := Q₀Z_perp hz _
      rw [Q₀Z_apply,hg',zero_smul,sub_zero]
    exact (congrArg (fun v => ⟪v,γ φ f⟫_ℂ) hfix.symm).trans (Q₀Z_selfAdjoint _ _ _)
  have hb : ‖g‖^2 ≤ ‖Rφ φ g‖ * ‖Rφ φ f‖ := by
    have hle := norm_inner_le_norm (𝕜 := ℂ) (Rφ φ g) (Rφ φ f)
    rw [← γ_inner, hg, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle
  have hu : ‖Rφ φ g‖ * ‖Rφ φ f‖ ≤ ‖g‖ * (t * ‖f‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul (aux g (Q₀Z_perp hz _)) (aux f hf) (sq_nonneg _) (by positivity)).trans_eq
      (by ring)
  by_cases he : ‖g‖ = 0
  · change ‖g‖ ≤ t * ‖f‖
    rw [he]; positivity
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))).mp
    (by rw [← sq]; exact hb.trans hu)

theorem kernel_Q_bound (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ) (f : Orb) :
    ‖Q₀Z Z (Rφ φ (Q₀Z Z f))‖^2 ≤ (1 - pairMass Z φ) * ‖f‖^2 := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have ht : 0 ≤ waveMass (residualZ Z φ) := integral_nonneg fun _ => by positivity
  exact (pow_le_pow_left₀ (norm_nonneg _) (Q₀Z_le hz _) 2).trans
    ((kernel_on_complement Z hZ h _ (Q₀Z_perp hz f)).1.trans
      (mul_le_mul (residualZ_bounds Z hZ h).1
        (pow_le_pow_left₀ (norm_nonneg _) (Q₀Z_le hz f) 2) (sq_nonneg _)
        (ht.trans (residualZ_bounds Z hZ h).1)))

theorem he_residual_mass {u : H1} {φ : Wave} (h : CoreBound 2 u φ) :
    waveMass (residualZ 2 φ) = heProjectedOccupancy φ := by
  have hs := h.symm_ae
  have ht : ∀ᵐ p : P, ∀ᵐ x, φ p.1 x = φ x p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hs)
  have ha : ∀ᵐ p : P, hyd1s 2 p.2 = hydFn 2 p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hyd1s_ae (by norm_num : (0:ℝ) < 2))
  have he : ∀ᵐ p : P, residualZ 2 φ p.1 p.2 = heQ1s φ p.2 p.1 := by
    filter_upwards [hs,ht,ha] with p hp hq hg
    unfold residualZ columnZ fiberContract heQ1s heProj1s
    have he : hydFn 2 p.2 = he1sOrbital p.2 := by norm_num [hydFn,he1sOrbital]
    rw [hp,hg,he]
    congr 2
    apply integral_congr_ae
    filter_upwards [hq,hyd1s_ae (by norm_num : (0:ℝ) < 2)] with x hx hy
    change _ * φ p.1 x = _
    rw [hx,hy]
    norm_num [hydFn,he1sOrbital]
  change _ = waveMass (heQ1s φ)
  rw [← flipWave_mass (heQ1s φ)]
  exact integral_congr_ae (he.mono fun p hp => congrArg (fun z : ℂ => ‖z‖^2) hp)

theorem he_pairMass_bound {u : H1} {φ : Wave} (h : CoreBound 2 u φ) :
    1 - pairMass 2 φ ≤ 2 * heProjectedOccupancy φ := by
  have hb := (residualZ_bounds 2 (by decide) h).2
  rw [Nat.cast_ofNat,he_residual_mass h] at hb
  exact hb

theorem kernel_pairMass_bound (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ)
    (f : Orb) (hf : perpZ Z f) :
    ‖Rφ φ f‖^2 ≤ (1 - pairMass Z φ) * ‖f‖^2 ∧
    ‖Q₀Z Z (γ φ f)‖ ≤ (1 - pairMass Z φ) * ‖f‖ := by
  obtain ⟨hr,hg⟩ := kernel_on_complement Z hZ h f hf
  have ht := (residualZ_bounds Z hZ h).1
  exact ⟨hr.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)),
    hg.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))⟩

theorem he_kernel_on_complement {u : H1} {φ : Wave} (h : CoreBound 2 u φ) (f : Orb)
    (hf : perpZ 2 f) :
    ‖Rφ φ f‖^2 ≤ heProjectedOccupancy φ * ‖f‖^2 ∧
    ‖Q₀Z 2 (γ φ f)‖ ≤ heProjectedOccupancy φ * ‖f‖ := by
  simpa only [Nat.cast_ofNat, he_residual_mass h] using
    kernel_on_complement 2 (by decide) h f (by simpa only [Nat.cast_ofNat] using hf)

open Classical in
def Q_z (Z : ℕ) (φ : Wave) : Lp ℂ 2 (volume : Measure P) :=
  if h : MemLp (waveFn φ) 2 then (residualZ_mem Z h).toLp _ else 0

theorem Q_z_sq (Z : ℕ) {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    ‖Q_z Z φ‖^2 = waveMass (residualZ Z φ) := by
  rw [Q_z, dite_eq_left hm, norm_toLp_sq_complex]
  rfl

theorem he_Q_z_sq {u : H1} {φ : Wave} (h : CoreBound 2 u φ) :
    ‖Q_z 2 φ‖^2 = heProjectedOccupancy φ := by
  rw [Q_z_sq 2 (rep_mem h.2.2.2),Nat.cast_ofNat,he_residual_mass h]

end
end AtomicIonization.Unconditional
