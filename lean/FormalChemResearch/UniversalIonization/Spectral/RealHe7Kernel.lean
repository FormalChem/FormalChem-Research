module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Contract
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open HeSpatial
open OAI.Coulomb (fiberContract fiberContract_memLp fiberContract_norm_sq_le
  memLp_fiber_ae tensorPair_memLp integrable_star_mul norm_toLp_sq_complex)

abbrev waveFn (φ : Wave) : P → ℂ := fun p => φ p.1 p.2
def waveMass (φ : Wave) := ∫ p, ‖waveFn φ p‖ ^ 2

def coreWave (u : H1) : Wave := fun x y => HeSpatial.val u ![x,y]

theorem coreWave_rep (u : H1) : Represents u (coreWave u) := by
  filter_upwards with x
  exact congrArg (fun y => HeSpatial.val u y) (by funext i; fin_cases i <;> rfl :
    x = ![x 0,x 1])

theorem wave_rep_ae {u : H1} {φ : Wave} (h : Represents u φ) :
    waveFn (coreWave u) =ᵐ[volume] waveFn φ := by
  exact pairJoin_mp.quasiMeasurePreserving.ae h

theorem wave_mass_eq {u : H1} {φ : Wave} (h : Represents u φ) :
    waveMass φ = ‖HeSpatial.val u‖ ^ 2 := by
  rw [lp_norm_sq]
  simpa only [waveMass,waveFn,one_mul,mean,ρ] using (rep_mean h (fun _ => 1)).symm

theorem CoreBound.mass {Z : ℕ} {u : H1} {φ : Wave} (h : CoreBound Z u φ) :
    waveMass φ = 1 := (wave_mass_eq h.2.2.2).trans h.1

theorem CoreBound.symm_ae {Z : ℕ} {u : H1} {φ : Wave} (h : CoreBound Z u φ) :
    ∀ᵐ p : P, φ p.1 p.2 = φ p.2 p.1 := by
  have he := exchange_val u
  rw [h.2.1] at he
  filter_upwards [wave_rep_ae h.2.2.2, pairJoin_mp.quasiMeasurePreserving.ae he,
    pairFlip_mp.quasiMeasurePreserving.ae h.2.2.2] with p hp hx hy
  refine hp.symm.trans (hx.trans ?_)
  have eq : pairJoin p ∘ heSpinSwap = pairFlip p := by
    funext i
    fin_cases i <;> simp [heSpinSwap] <;> rfl
  rw [eq]
  exact hy

def kernelFn (φ : Wave) (f : Orb) (z : Space) : ℂ := ∫ x, star (φ x z) * f x

theorem kernelFn_conj (φ : Wave) (f : Orb) (z : Space) :
    kernelFn φ f z = conj (fiberContract (μ := volume) f (waveFn φ ∘ Prod.swap) z) := by
  simp only [kernelFn,fiberContract,Function.comp_apply,waveFn,Prod.swap_prod_mk,
    ← integral_conj, Complex.star_def,map_mul,starRingEnd_self_apply,mul_comm]

theorem kernelFn_mem {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    MemLp (kernelFn φ f) 2 := by
  have h := fiberContract_memLp (Lp.memLp f) (hφ.comp_measurePreserving Measure.measurePreserving_swap)
  exact (memLp_congr_ae (show star (fiberContract (μ := volume) f (waveFn φ ∘ Prod.swap)) =ᵐ[volume]
    kernelFn φ f from Eventually.of_forall fun z => (kernelFn_conj φ f z).symm)).mp h.star

theorem kernelFn_sq {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    (∫ z, ‖kernelFn φ f z‖ ^ 2) ≤ waveMass φ * ‖f‖ ^ 2 := by
  have h := fiberContract_norm_sq_le (Lp.memLp f) (hφ.comp_measurePreserving Measure.measurePreserving_swap)
  have he := (Measure.measurePreserving_swap (μ := (volume : Measure Space))
    (ν := (volume : Measure Space))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : P => ‖waveFn φ p‖ ^ 2)
  simp only [Function.comp_apply] at h
  rw [he, ← lp_norm_sq, mul_comm] at h
  simp_rw [kernelFn_conj,Complex.norm_conj]
  exact h

def kernelMap {φ : Wave} (hφ : MemLp (waveFn φ) 2) : Orb →L[ℂ] Orb := by
  let k (f : Orb) := (kernelFn_mem hφ f).toLp _
  let L : Orb →ₗ[ℂ] Orb :=
    { toFun := k
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(kernelFn_mem hφ (f+g)).coeFn_toLp,(kernelFn_mem hφ f).coeFn_toLp,
          (kernelFn_mem hφ g).coeFn_toLp,Lp.coeFn_add (k f) (k g),
          memLp_fiber_ae (hφ.comp_measurePreserving Measure.measurePreserving_swap)]
          with z hz hf hg hs hm
        refine hz.trans (Eq.trans ?_ hs.symm)
        change kernelFn φ (f+g) z = k f z + k g z
        change k f z = _ at hf
        change k g z = _ at hg
        change MemLp (fun x => φ x z) 2 at hm
        rw [hf,hg,kernelFn,kernelFn,kernelFn,← integral_add (integrable_star_mul hm (Lp.memLp f))
          (integrable_star_mul hm (Lp.memLp g))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx,Pi.add_apply,mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(kernelFn_mem hφ (c • f)).coeFn_toLp,(kernelFn_mem hφ f).coeFn_toLp,
          Lp.coeFn_smul c (k f)] with z hz hf hs
        refine hz.trans (Eq.trans ?_ hs.symm)
        change kernelFn φ (c • f) z = c * k f z
        change k f z = _ at hf
        rw [hf,kernelFn,kernelFn,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  refine L.mkContinuous (Real.sqrt (waveMass φ)) fun f => ?_
  have h : ‖L f‖ ^ 2 ≤ waveMass φ * ‖f‖ ^ 2 :=
    (norm_toLp_sq_complex (kernelFn_mem hφ f)).trans_le (kernelFn_sq hφ f)
  have hm : 0 ≤ waveMass φ := integral_nonneg fun _ => by positivity
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hm]; exact h) (by positivity)

open Classical in
def Rφ (φ : Wave) : Orb →L[ℂ] Orb :=
  if h : MemLp (waveFn φ) 2 then kernelMap h else 0

def γ (φ : Wave) : Orb →L[ℂ] Orb := (Rφ φ).adjoint.comp (Rφ φ)

theorem Rφ_ae {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    (Rφ φ f : Space → ℂ) =ᵐ[volume] kernelFn φ f := by
  rw [Rφ,dite_eq_left hφ]
  exact (kernelFn_mem hφ f).coeFn_toLp

theorem Rφ_sq {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    ‖Rφ φ f‖ ^ 2 ≤ waveMass φ * ‖f‖ ^ 2 := by
  rw [Rφ,dite_eq_left hφ]
  exact (norm_toLp_sq_complex (kernelFn_mem hφ f)).trans_le (kernelFn_sq hφ f)

theorem γ_inner (φ : Wave) (f g : Orb) : ⟪f,γ φ g⟫_ℂ = ⟪Rφ φ f,Rφ φ g⟫_ℂ :=
  (Rφ φ).adjoint_inner_right _ _

theorem Rφ_congr {φ ψ : Wave} (hφ : MemLp (waveFn φ) 2) (he : waveFn φ =ᵐ[volume] waveFn ψ) :
    Rφ φ = Rφ ψ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Rφ_ae hφ f,Rφ_ae ((memLp_congr_ae he).mp hφ) f, Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)] with y hy hz hm
  refine hy.trans (Eq.trans ?_ hz.symm)
  exact integral_congr_ae (hm.mono fun x hx => congrArg (fun t => star t * f x) hx)

theorem Rφ_pairing {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f g : Orb) :
    ⟪Rφ φ f,g⟫_ℂ = ∫ p : P, waveFn φ p * (star (f p.1) * g p.2) := by
  have hi : Integrable (fun p : P => waveFn φ p * (star (f p.1) * g p.2)) :=
    hφ.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp g))
  rw [orb_inner,Measure.volume_eq_prod,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [Rφ_ae hφ f] with y hy
  simp only [hy, kernelFn,Complex.star_def,← integral_conj,map_mul,starRingEnd_self_apply,
    waveFn,mul_assoc,← integral_mul_const]

theorem orb_conjugate (g : OrbH) :
    ∃ h : OrbH, ∀ᵐ x, v1 h x = conj (v1 g x) := by
  have hd (a) : IsWeakDerivative (spaceDirections a)
      (fun x => conj (v1 g x)) (fun x => conj (g.val (some a) x)) := by
    intro φ hφ hc
    have h := congrArg (conj : ℂ → ℂ) ((mem_weakGraph _ _).mp g.property a φ hφ hc)
    simp only [map_neg, ← integral_conj, map_mul, Complex.conj_ofReal] at h
    exact h
  exact ⟨graphOf spaceDirections (Lp.memLp (v1 g)).star
    (fun a => (Lp.memLp (g.val (some a))).star) hd, (Lp.memLp (v1 g)).star.coeFn_toLp⟩

theorem kernel_regular {u : H1} {φ : Wave} (hr : Represents u φ) (f : Orb) :
    ∃ g : OrbH, v1 g = Rφ φ f := by
  rw [← Rφ_congr (rep_mem (coreWave_rep u)) (wave_rep_ae hr)]
  obtain ⟨g,hg⟩ := contract_weak u f
  obtain ⟨k,hk⟩ := orb_conjugate g
  refine ⟨k,Lp.ext ?_⟩
  filter_upwards [hk,hg,Rφ_ae (rep_mem (coreWave_rep u)) f] with y hx hy hz
  rw [hx,hy,hz,kernelFn_conj]
  rfl

theorem kernel_adjoint_regular {u : H1} {φ : Wave} (hr : Represents u φ) (g : Orb) :
    ∃ h : OrbH, v1 h = (Rφ φ).adjoint g := by
  rw [← Rφ_congr (rep_mem (coreWave_rep u)) (wave_rep_ae hr)]
  have hd (a : Fin 3) : pairJoin (spaceDirections a,0) = direction 0 a := by
    apply pairJoin.symm.injective
    rw [pairJoin.symm_apply_apply]
    change _ = (direction (N := 2) 0 a 0, direction (N := 2) 0 a 1)
    simp [direction,spaceDirections]
  obtain ⟨h,hh,_⟩ := contract_block (d := sectorDirections 2) spaceDirections pairJoin
    pairJoin_mp (fun a => (0,a)) hd u (Lp.memLp g).star
  refine ⟨h, ?_⟩
  apply ext_inner_left ℂ
  intro f
  have hm := rep_mem (coreWave_rep u)
  have hi : Integrable (fun p : P => waveFn (coreWave u) p * (star (f p.1) * g p.2)) :=
    hm.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp g))
  rw [ContinuousLinearMap.adjoint_inner_right,Rφ_pairing hm,orb_inner,Measure.volume_eq_prod,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  change v1 h x = ∫ y, star (star (g y)) * coreWave u x y at hx
  rw [hx,← integral_const_mul]
  simp only [star_star,waveFn,mul_comm,mul_assoc]

theorem kernel_smoothing (Z : ℕ) (φ : Wave) (u : H1) (h : CoreBound Z u φ) (f : Orb) :
    (∃ g : OrbH, v1 g = Rφ φ f) ∧ (∃ k : OrbH, v1 k = γ φ f) :=
  ⟨kernel_regular h.2.2.2 f,kernel_adjoint_regular h.2.2.2 (Rφ φ f)⟩

end
end AtomicIonization.Unconditional
