module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSliceContract

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Occupation
open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ} {ι : Type}

abbrev Field (n : ℕ) := Spins n → Configuration n → ℂ

def rows (i : Fin (n+1)) (g : Field (n+1)) (p : Site × Sites n) :=
  joint g ((splitParticle i).symm p)

theorem rows_mem {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2) (i : Fin (n+1)) :
    MemLp (rows i g) 2 (siteMeasure.prod (sitesMeasure n)) :=
  (joint_memLp hg).comp_measurePreserving (splitParticle_mp i).symm

theorem sliceFn_mem {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2) (i : Fin (n+1))
    (e : TailL2 n) (σ : Fin 2) : MemLp (sliceFn i g e σ) 2 :=
  Measure.ae_count_iff.mp (OAI.Coulomb.memLp_fiber_ae
    (OAI.Coulomb.fiberContract_memLp (Lp.memLp e) (rows_mem hg i))) σ

private theorem row_eq (i : Fin (n+1)) (g : Field (n+1)) (σ : Fin 2) (x : Space)
    (y : Sites n) : rows i g ((σ,x),y) =
      joint (fun s y => fragment i g σ s (x,y)) y := by
  unfold rows joint fragment Function.comp
  congr 1
  · funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,insertSpin,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
  · funext j
    change _ = i.insertNth (α := fun _ => Space) x (fun k => (y k).2) j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]

theorem insertSpace_mp (i : Fin (n+1)) : MeasurePreserving (insertSpace i) :=
  (volume_preserving_piFinSuccAbove (fun _ => Space) i).symm

private theorem commute {f : Space × Configuration n → ℂ} (hf : MemLp f 2)
    {w : Configuration n → ℂ} (hw : MemLp w 2) {p : Space → ℝ}
    (hp : MemLp (fun x => (p x : ℂ)) 2) :
    (∫ x, partialIntegral w f x * (p x : ℂ)) =
      ∫ y, star (w y) * ∫ x, f (x,y) * (p x : ℂ) := by
  have he : (∫ x, star (p x : ℂ) * OAI.Coulomb.fiberContract (μ := volume) w f x) =
      ∫ y, star (w y) * OAI.Coulomb.fiberContract (μ := volume)
        (fun x => (p x : ℂ)) (f ∘ Prod.swap) y := by
    rw [← OAI.Coulomb.integral_tensorPair hp hw hf,
      ← OAI.Coulomb.integral_tensorPair hw hp (hf.comp_measurePreserving Measure.measurePreserving_swap),
      ← Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [mul_comm])
  simpa only [OAI.Coulomb.fiberContract,partialIntegral,Function.comp_apply,Prod.swap_prod_mk,
    ← starRingEnd_apply,Complex.conj_ofReal,mul_comm] using he

theorem sum_weak [Fintype ι] {f g : ι → Space → ℂ} {v : Space}
    (hf : ∀ i, MemLp (f i) 2) (hg : ∀ i, MemLp (g i) 2)
    (hd : ∀ i, IsWeakDerivative v (f i) (g i)) :
    IsWeakDerivative v (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) := by
  intro φ hφ hc
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (show Integrable (fun x => f i x *
      Complex.ofReal (lineDeriv ℝ φ x v)) from (hf i).integrable_mul (test_deriv_memLp hφ hc v))),
    integral_finsetSum _ (fun i _ => (show Integrable (fun x => g i x *
      (φ x : ℂ)) from (hg i).integrable_mul (test_memLp hφ hc))),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hd i φ hφ hc

variable {u : FormVector (n+1)}

theorem sliceFn_weak (hu : SobolevFermion u) (i : Fin (n+1)) (a : Fin 3)
    (e : TailL2 n) (σ : Fin 2) :
    IsWeakDerivative (spaceDirections a) (sliceFn i u.value e σ)
      (sliceFn i (fun s => u.gradient s i a) e σ) := by
  let w := tailComponent e
  let T := fun (g : Field (n+1)) s => partialIntegral (w s) (fragment i g σ s)
  have he (s) : MemLp (w s) 2 := Measure.ae_count_iff.mp (OAI.Coulomb.memLp_fiber_ae
    ((Lp.memLp e).comp_measurePreserving (splitSite_mp n).symm)) s
  have hm {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2) (s) :
      MemLp (fragment i g σ s) 2 := (hg _).comp_measurePreserving (insertSpace_mp i)
  have ht {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2) (s) :
      MemLp (T g s) 2 := OAI.Coulomb.fiberContract_memLp (he s) (hm hg s)
  have eq {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2) :
      (fun x => ∑ s, T g s x) =ᵐ[volume] sliceFn i g e σ := by
    have hx : ∀ᵐ x : Space, MemLp (fun y => rows i g ((σ,x),y)) 2 (sitesMeasure n) :=
      Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (OAI.Coulomb.memLp_fiber_ae
        (rows_mem hg i))) σ
    filter_upwards [hx] with x hx'
    have hr := site_integral (OAI.Coulomb.integrable_star_mul (Lp.memLp e) hx')
    simp_rw [row_eq] at hr
    unfold sliceFn
    change _ = ∫ y, star (e y) * rows i g ((σ,x),y) ∂sitesMeasure n
    simp_rw [row_eq]
    exact hr.symm
  have hg (s) := hu.2.1 s i a
  refine IsWeakDerivative.congr_ae (sum_weak (ht hu.1) (ht hg) fun s => ?_) (eq hu.1) (eq hg)
  have hd := (hu.2.2.1 (insertSpin i σ s) i a).pullback
    (insertSpace i) (insertSpace_mp i) (insertSpace_dir i a)
  intro φ hφ hc
  rw [commute (hm hu.1 s) (he s) (test_deriv_memLp hφ hc _),
    commute (hm hg s) (he s) (test_memLp hφ hc),← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [IsWeakDerivative.slice_left (hm hu.1 s) (hm hg s) hd] with y hy
  rw [hy φ hφ hc,mul_neg]

theorem graph_slice_weak (F : fermionGraph (n+1)) (i : Fin (n+1)) (a : Fin 3)
    (e : TailL2 n) (σ : Fin 2) :
    IsWeakDerivative (spaceDirections a) (sliceFn i (graphFormVector F).value e σ)
      (sliceFn i (fun s => (graphFormVector F).gradient s i a) e σ) :=
  sliceFn_weak (graphFormVector_sobolev F) i a e σ

def rowDensity (i : Fin (n+1)) (g : Field (n+1)) (σ : Fin 2) (x : Space) :=
  ∫ y, ‖rows i g ((σ,x),y)‖^2 ∂sitesMeasure n

theorem slice_parseval {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2)
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) (σ : Fin 2) :
    ∀ᵐ x, HasSum (fun m => ‖sliceFn i g (B m) σ x‖^2) (rowDensity i g σ x) := by
  have hx : ∀ᵐ x : Space, MemLp (fun y => rows i g ((σ,x),y)) 2 (sitesMeasure n) :=
    Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (OAI.Coulomb.memLp_fiber_ae
      (rows_mem hg i))) σ
  exact hx.mono fun _ h => parseval B h

theorem finite_density_mono (i : Fin (n+1)) (g : Field (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (σ : Fin 2) (x : Space) :
    Monotone (fun S : Finset ι => ∑ m ∈ S, ‖sliceFn i g (B m) σ x‖^2) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem gradient_parseval (F : fermionGraph (n+1)) (i : Fin (n+1)) (a : Fin 3)
    (B : HilbertBasis ι ℂ (TailL2 n)) (σ : Fin 2) :
    let g := fun s => (graphFormVector F).gradient s i a
    ∀ᵐ x, HasSum (fun m => ‖sliceFn i g (B m) σ x‖^2) (rowDensity i g σ x) :=
  slice_parseval (fun s => (graphFormVector_sobolev F).2.1 s i a) i B σ


theorem integral_parseval [Countable ι] {g : Field (n+1)} (hg : ∀ s, MemLp (g s) 2)
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i g (B m) σ x‖^2)
      (∑ s, ∫ x, ‖g s x‖^2) := by
  let f := fun (m : ι) (z : Site) => ‖sliceFn i g (B m) z.1 z.2‖^2
  have hm (m) : Integrable (f m) siteMeasure :=
    (OAI.Coulomb.fiberContract_memLp (Lp.memLp (B m)) (rows_mem hg i)).norm.integrable_sq
  have hr := (rows_mem hg i).norm.integrable_sq
  have hs := Angular.integral_nonneg_series (fun m => (hm m).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _) hr.integral_prod_left
    ((OAI.Coulomb.memLp_fiber_ae (rows_mem hg i)).mono fun _ hx => parseval B hx)
  rw [← integral_prod _ hr] at hs
  have h := ((splitParticle_mp i).symm.integral_comp' (fun z => ‖joint g z‖^2)).trans
    (site_integral (joint_memLp hg).norm.integrable_sq)
  change (∫ z, ‖rows i g z‖^2 ∂siteMeasure.prod (sitesMeasure n)) = ∑ s, ∫ x, ‖g s x‖^2 at h
  rw [h] at hs
  refine hs.congr_fun fun m => ?_
  rw [integral_prod _ (hm m),integral_count]

theorem gradient_series [Countable ι] (F : fermionGraph (n+1)) (i : Fin (n+1))
    (a : Fin 3) (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x,
      ‖sliceFn i (fun s => (graphFormVector F).gradient s i a) (B m) σ x‖^2)
      (∑ s, ∫ x, ‖(graphFormVector F).gradient s i a x‖^2) :=
  integral_parseval (fun s => (graphFormVector_sobolev F).2.1 s i a) i B

def localField (i : Fin (n+1)) (p q : Space → ℝ) (g f : Field (n+1)) : Field (n+1) :=
  fun s x => (p (x i) : ℂ) * g s x + (q (x i) : ℂ) * f s x

theorem slice_local {g f : Field (n+1)} (hg : ∀ s, MemLp (g s) 2)
    (hf : ∀ s, MemLp (f s) 2) (i : Fin (n+1)) (p q : Space → ℝ)
    (e : TailL2 n) (σ : Fin 2) :
    sliceFn i (localField i p q g f) e σ =ᵐ[volume]
      fun x => (p x : ℂ) * sliceFn i g e σ x + (q x : ℂ) * sliceFn i f e σ x := by
  have hx {v : Field (n+1)} (hv : ∀ s, MemLp (v s) 2) :
      ∀ᵐ x : Space, MemLp (fun y => rows i v ((σ,x),y)) 2 (sitesMeasure n) :=
    Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (OAI.Coulomb.memLp_fiber_ae
      (rows_mem hv i))) σ
  filter_upwards [hx hg,hx hf] with x h₁ h₂
  have eq (y : Sites n) : star (e y) * rows i (localField i p q g f) ((σ,x),y) =
      (p x : ℂ) * (star (e y) * rows i g ((σ,x),y)) +
      (q x : ℂ) * (star (e y) * rows i f ((σ,x),y)) := by
    have he : (splitParticle i).symm ((σ,x),y) i = (σ,x) := by
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
    simp only [rows,joint,localField,he]
    ring
  change (∫ y, star (e y) * rows i (localField i p q g f) ((σ,x),y) ∂sitesMeasure n) = _
  simp_rw [eq]
  rw [integral_add ((OAI.Coulomb.integrable_star_mul (Lp.memLp e) h₁).const_mul _)
    ((OAI.Coulomb.integrable_star_mul (Lp.memLp e) h₂).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

theorem bounded_factor {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) {p : X → ℝ} (hp : Measurable p)
    {C : ℝ} (hb : ∀ x, ‖p x‖ ≤ C) :
    MemLp (fun x => (p x : ℂ) * f x) 2 μ := by
  refine (hf.norm.const_mul C).mono'
    ((Complex.measurable_ofReal.comp hp).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem localized_series [Countable ι] {g f : Field (n+1)} (hg : ∀ s, MemLp (g s) 2)
    (hf : ∀ s, MemLp (f s) 2) (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {p q : Space → ℝ} (hp : Measurable p) (hq : Measurable q)
    {C D : ℝ} (h₁ : ∀ x, ‖p x‖ ≤ C) (h₂ : ∀ x, ‖q x‖ ≤ D) :
    HasSum (fun m => ∑ σ, ∫ x, ‖(p x : ℂ) * sliceFn i g (B m) σ x +
      (q x : ℂ) * sliceFn i f (B m) σ x‖^2)
      (∑ s, ∫ x, ‖localField i p q g f s x‖^2) := by
  have hm (s) : MemLp (localField i p q g f s) 2 :=
    (bounded_factor (hg s) (hp.comp (measurable_pi_apply i)) (fun x => h₁ (x i))).add
      (bounded_factor (hf s) (hq.comp (measurable_pi_apply i)) (fun x => h₂ (x i)))
  refine (integral_parseval hm i B).congr_fun fun m => Finset.sum_congr rfl fun σ _ => ?_
  apply integral_congr_ae
  filter_upwards [slice_local hg hf i p q (B m) σ] with x hx using congrArg (fun z : ℂ => ‖z‖^2) hx.symm

theorem localized_gradient_series [Countable ι] (F : fermionGraph (n+1)) (i : Fin (n+1))
    (a : Fin 3) (B : HilbertBasis ι ℂ (TailL2 n)) {p : Space → ℝ} {L : NNReal}
    (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    let g := fun s => (graphFormVector F).gradient s i a
    let f := (graphFormVector F).value
    let q := fun x => lineDeriv ℝ p x (spaceDirections a)
    HasSum (fun m => ∑ σ, ∫ x, ‖(p x : ℂ) * sliceFn i g (B m) σ x +
      (q x : ℂ) * sliceFn i f (B m) σ x‖^2)
      (∑ s, ∫ x, ‖localField i p q g f s x‖^2) := by
  have hs := graphFormVector_sobolev F
  exact localized_series (fun s => hs.2.1 s i a) hs.1 i B hp.continuous.measurable
    (measurable_lineDeriv hp.continuous)
    (fun x => (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2)
    (fun _ => norm_lineDeriv_le_of_lipschitz ℝ hp)

end
end AtomicIonization.Unconditional.Occupation
