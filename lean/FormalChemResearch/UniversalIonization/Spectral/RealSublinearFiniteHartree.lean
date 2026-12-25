module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearFrameSpectral

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory OAI.CoulombAtom RealHamiltonian
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι]

def spinKernel (u : ι → Orbital) (σ : ι → Fin 2) (w : ι → ℝ)
    (s : Fin 2) (p : Space × Space) :=
  ∑ i, if σ i = s then w i * (u i).f p.1 * (u i).f p.2 else 0

theorem exchange_sum (u : ι → Orbital) (hu : ∀ i, Regular (u i))
    (σ : ι → Fin 2) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j * (if σ i = σ j then exchange (u i) (u j) else 0) := by
  let h := fun i j (p : Space × Space) =>
    w i*w j * (if σ i = σ j then exchangeIntegrand (u i) (u j) p else 0)
  have hi (i j) : Integrable (h i j) := by
    by_cases he : σ i = σ j
    · simpa only [h,he,ite_true] using (exchange_integrable (hu i) (hu j)).const_mul (w i*w j)
    simp [h,he]
  have he (i j) : w i*w j * (if σ i = σ j then exchange (u i) (u j) else 0) =
      ∫ p, h i j p := by
    by_cases hs : σ i = σ j
    · simp only [h,hs,ite_true,integral_const_mul]; rfl
    simp [h,hs]
  simp_rw [he,← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine integral_nonneg fun p => ?_
  have eq : (∑ s, spinKernel u σ w s p ^ 2 / ‖p.1-p.2‖) = ∑ i, ∑ j, h i j p := by
    simp only [spinKernel,sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hs : σ i = σ j <;> simp [h,exchangeIntegrand,hs,Ne.symm]
      ring
    · intro s _ hs
      simp [Ne.symm hs]
    simp
  rw [← eq]
  exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)

def hartreeKernel (ρ : Space → ℝ) (p : Space × Space) :=
  ρ p.1 * ρ p.2 / ‖p.1-p.2‖

theorem direct_sum (u : ι → Orbital) (hu : ∀ i, Regular (u i)) (w : ι → ℝ) :
    Integrable (hartreeKernel (weightedDensity u w)) ∧
    coulomb (weightedDensity u w) (weightedDensity u w) =
      ∑ i, ∑ j, w i*w j * direct (u i) (u j) := by
  let h := fun i j (p : Space × Space) => w i*w j * directIntegrand (u i) (u j) p
  have hi (i j) : Integrable (h i j) := (direct_integrable (hu i) (hu j)).const_mul _
  have he : hartreeKernel (weightedDensity u w) = fun p => ∑ i, ∑ j, h i j p := by
    funext p
    simp only [hartreeKernel,weightedDensity,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold h directIntegrand
    ring
  change _ ∧ (∫ p, hartreeKernel (weightedDensity u w) p) = _
  rw [he]
  have ht i := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => ht i),?_⟩
  rw [integral_finsetSum _ (fun i _ => ht i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem Regular.attraction {u : Orbital} (hu : Regular u) :
    Integrable (fun x => u.f x ^ 2 / ‖x‖) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Space)
  apply ((volume_preserving_piUnique (fun _ : Fin 1 => Space)).integrable_comp_emb
    e.measurableEmbedding).mp
  simpa [single,Complex.norm_real,Real.norm_eq_abs,Function.comp_def,
    MeasurableEquiv.piUnique] using hu.single_sobolev.nuclear_integrable 0 0

theorem nuclear_sum (u : ι → Orbital) (hu : ∀ i, Regular (u i)) (w : ι → ℝ) :
    Integrable (fun x => weightedDensity u w x / ‖x‖) ∧
    (∫ x, weightedDensity u w x / ‖x‖) = ∑ i, w i * nuclear (u i) := by
  simp only [weightedDensity,Finset.sum_div,mul_div_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => (hu i).attraction.const_mul (w i)),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hu i).attraction.const_mul (w i))]
  simp only [integral_const_mul,nuclear]

theorem kinetic_sum (u : ι → Orbital) (hu : ∀ i, Regular (u i)) (w : ι → ℝ) :
    (∑ a, ∫ x, weightedGradient u w a x) = ∑ i, w i * kinetic (u i) := by
  simp only [kinetic,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i a => w i * ∫ x, (u i).df a x ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold weightedGradient
  rw [integral_finsetSum _ (fun i _ => ((hu i).dmem a).integrable_sq.const_mul (w i))]
  simp only [integral_const_mul]

def frameT (u : Fin 2 → ι → Orbital) := (∑ a, ∫ x, frameGradient u a x) / 2

theorem hartree_congr {f g : Space → ℝ} (he : f =ᵐ[volume] g) :
    hartreeKernel f =ᵐ[volume] hartreeKernel g := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p ha hb
  simp only [hartreeKernel,ha,hb]

theorem finite_hartree (Z N : ℕ) (u : Fin 2 → ι → Orbital)
    (hu : ∀ s i, Regular (u s i)) (hp : ∀ s, Contractive (u s))
    (hn : (∫ x, frameDensity u x) ≤ N) :
    Integrable (hartreeKernel (frameDensity u)) ∧
    Integrable (fun x => frameDensity u x / ‖x‖) ∧
    E Z N ≤ frameT u + coulomb (frameDensity u) (frameDensity u) / 2 -
      Z * (∫ x, frameDensity u x / ‖x‖) := by
  obtain ⟨κ,hκ,v,σ,w,hv,ho,hw,hd,hg,ht⟩ := spectral_frame u hu hp
  have he := fractional_variational Z N v σ hv ho w
    (fun i => ⟨(hw i).1.le,(hw i).2⟩) (ht.trans_le hn)
  have ha : (fun x => weightedDensity v w x / ‖x‖) =ᵐ[volume]
      (fun x => frameDensity u x / ‖x‖) := by
    filter_upwards [hd] with x hx using congrArg (· / ‖x‖) hx
  obtain ⟨hi,hJ⟩ := direct_sum v hv w
  obtain ⟨hi',hA⟩ := nuclear_sum v hv w
  have hT := kinetic_sum v hv w
  have hK := exchange_sum v hv σ w
  have htc : (∑ a, ∫ x, frameGradient u a x) = ∑ a, ∫ x, weightedGradient v w a x :=
    Finset.sum_congr rfl fun a _ => (integral_congr_ae (hg a)).symm
  refine ⟨hi.congr (hartree_congr hd),hi'.congr ha,?_⟩
  have hc : coulomb (weightedDensity v w) (weightedDensity v w) =
      coulomb (frameDensity u) (frameDensity u) := integral_congr_ae (hartree_congr hd)
  rw [frameT,htc,hT,← hc,hJ,← integral_congr_ae ha,hA]
  have hsum : (∑ i, w i * oneEnergy Z (v i)) =
      (∑ i, w i * kinetic (v i)) / 2 - Z * (∑ i, w i * nuclear (v i)) := by
    simp only [oneEnergy,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [fractionalEnergy,hsum,spinPair,mul_sub,Finset.sum_sub_distrib] at he
  linarith only [he,hK]

end
end AtomicIonization.Unconditional.Slater
