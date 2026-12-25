module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSliceGrad
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSlaterInt

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory Filter OAI.CoulombAtom Occupation
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type} {n : ℕ}

def mass (f : Space → ℝ) := ∫ x, f x ^ 2
def overlap (f g : Space → ℝ) := ∫ x, f x * g x

def Contractive [Fintype ι] (u : ι → Orbital) : Prop :=
  ∀ f : Space → ℝ, MemLp f 2 → ∑ i, overlap f (u i).f ^ 2 ≤ mass f

theorem Regular.mem {u : Orbital} (hu : Regular u) : MemLp u.f 2 := by
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using! hu.1.re

theorem Regular.dmem {u : Orbital} (hu : Regular u) (a) : MemLp (u.df a) 2 := by
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using! (hu.2.1 a).re

theorem mass_nonneg (f : Space → ℝ) : 0 ≤ mass f := integral_nonneg fun _ => sq_nonneg _

theorem mass_zero {f : Space → ℝ} (hf : MemLp f 2) (hz : mass f = 0) : f =ᵐ[volume] 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf.integrable_sq).mp hz
  filter_upwards [h] with x hx
  simpa using hx

theorem contraction_of_unit [Fintype ι] (u : ι → Orbital)
    (h : ∀ f : Space → ℝ, MemLp f 2 → mass f = 1 → ∑ i, overlap f (u i).f ^ 2 ≤ 1) :
    Contractive u := by
  intro f hf
  rcases (mass_nonneg f).eq_or_lt with hz | hp
  · have he (g : Space → ℝ) : overlap f g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [mass_zero hf hz.symm] with x hx
      simp [hx]
    simp [he,← hz]
  let c := (Real.sqrt (mass f))⁻¹
  have hc : c^2 * mass f = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hm : mass (fun x => c * f x) = 1 := by
    unfold mass
    simp_rw [mul_pow,integral_const_mul]
    exact hc
  have ht := h _ (hf.const_mul c) hm
  have he (g) : overlap (fun x => c*f x) g = c * overlap f g := by
    simp only [overlap,mul_assoc,integral_const_mul]
  simp only [he,mul_pow,← Finset.mul_sum] at ht
  apply le_of_mul_le_mul_left _ (show 0 < c^2 by unfold c; positivity)
  rwa [hc]

def scaleOrb (c : ℝ) (u : Orbital) : Orbital :=
  ⟨fun x => c*u.f x,fun a x => c*u.df a x⟩

theorem Regular.scale {u : Orbital} (h : Regular u) (c : ℝ) : Regular (scaleOrb c u) := by
  simp only [Regular,scaleOrb,Complex.ofReal_mul]
  refine ⟨h.1.const_mul _,fun a => (h.2.1 a).const_mul _,?_⟩
  intro a φ hφ hc
  simp only [mul_assoc,integral_const_mul,h.2.2 a φ hφ hc,mul_neg]

def localize (p : Space → ℝ) (u : Orbital) : Orbital where
  f x := p x * u.f x
  df a x := p x*u.df a x + lineDeriv ℝ p x (spaceDirections a) * u.f x

theorem Regular.localize {u : Orbital} (h : Regular u) {p : Space → ℝ} {L : ℝ≥0}
    (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    Regular (Slater.localize p u) := by
  have hb' (x) : ‖p x‖ ≤ 1 := (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2
  simp only [Regular,Slater.localize,Complex.ofReal_add,Complex.ofReal_mul]
  refine ⟨bounded_factor h.1 hp.continuous.measurable hb',fun a =>
    (bounded_factor (h.2.1 a) hp.continuous.measurable hb').add
      (bounded_factor h.1 (measurable_lineDeriv hp.continuous)
        (fun _ => norm_lineDeriv_le_of_lipschitz ℝ hp)),fun a => ?_⟩
  exact (h.2.2 a).mul_lipschitz h.1 (h.2.1 a) hp ⟨1,by simpa [Real.norm_eq_abs] using hb'⟩

theorem Contractive.localize [Fintype ι] {u : ι → Orbital} (hu : Contractive u)
    {p : Space → ℝ} (hp : Measurable p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    Contractive (fun i => Slater.localize p (u i)) := by
  intro f hf
  have hm (x) : ‖f x*p x‖ ≤ ‖f x‖ := by
    rw [norm_mul,Real.norm_of_nonneg (hb x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x).2
  have hg := hf.mono (hf.aestronglyMeasurable.mul hp.aestronglyMeasurable) (ae_of_all _ hm)
  have hle : mass (fun x => f x*p x) ≤ mass f := by
    refine integral_mono hg.integrable_sq hf.integrable_sq fun x => ?_
    exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs] using hm x)
  simpa only [overlap,Slater.localize,Pi.mul_apply,mul_assoc] using (hu _ hg).trans hle

def part (b : Bool) (z : ℂ) := if b then z.im else z.re

def splitOrb (f : Space → ℂ) (g : Fin 3 → Space → ℂ) (b : Bool) : Orbital :=
  ⟨fun x => part b (f x), fun a x => part b (g a x)⟩

theorem split_sum (z : ℂ) : (∑ b, (part b z)^2) = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [part,sq,add_comm]

theorem part_integral {f : Space → ℂ} (hf : Integrable f) (b : Bool) :
    (∫ x, part b (f x)) = part b (∫ x, f x) := by
  cases b
  · exact integral_re hf
  exact integral_im hf

theorem split_regular {f : Space → ℂ} {g : Fin 3 → Space → ℂ} (hf : MemLp f 2)
    (hg : ∀ a, MemLp (g a) 2) (h : ∀ a, IsWeakDerivative (spaceDirections a) f (g a))
    (b : Bool) : Regular (splitOrb f g b) := by
  have m {v : Space → ℂ} (hv : MemLp v 2) : MemLp (fun x => (part b (v x) : ℂ)) 2 := by
    cases b
    · exact hv.re.ofReal
    exact hv.im.ofReal
  refine ⟨m hf,fun a => m (hg a),?_⟩
  intro a φ hφ hc
  have he (v : Space → ℂ) (hv : MemLp v 2) (q : Space → ℝ)
      (hq : MemLp (fun x => (q x : ℂ)) 2) :
      (∫ x, (part b (v x) : ℂ) * q x) = (part b (∫ x, v x * (q x : ℂ)) : ℂ) := by
    have hi : Integrable (fun x => v x * (q x : ℂ)) := hv.integrable_mul hq
    rw [← part_integral hi,← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => by cases b <;> simp [part])
  simp only [splitOrb]
  rw [he f hf _ (test_deriv_memLp hφ hc _),he _ (hg a) _ (test_memLp hφ hc),← show spaceDirections a = EuclideanSpace.single a 1 from rfl,h a φ hφ hc]
  cases b <;> simp [part]

def frameOrb (i : Fin (n+1)) (u : FormVector (n+1)) (e : TailL2 n) (σ : Fin 2)
    (b : Bool) : Orbital :=
  scaleOrb (Real.sqrt ((n+1 : ℕ) : ℝ))
    (splitOrb (sliceFn i u.value e σ)
      (fun a => sliceFn i (fun s => u.gradient s i a) e σ) b)

theorem frame_regular {u : FormVector (n+1)} (hu : SobolevFermion u)
    (i : Fin (n+1)) (e : TailL2 n) (σ : Fin 2) (b : Bool) :
    Regular (frameOrb i u e σ b) :=
  (split_regular (sliceFn_mem hu.1 i e σ)
    (fun a => sliceFn_mem (fun s => hu.2.1 s i a) i e σ)
    (fun a => sliceFn_weak hu i a e σ) b).scale _

private theorem test_spin (σ : Fin 2) {f : Space → ℝ} (hf : MemLp f 2) :
    MemLp (fun z : Site => if z.1 = σ then (f z.2 : ℂ) else 0) 2 siteMeasure := by
  let g := fun z : Site => if z.1 = σ then (f z.2 : ℂ) else 0
  have hm : AEStronglyMeasurable g siteMeasure := by
    have h : AEStronglyMeasurable (fun z : Site => (f z.2 : ℂ)) siteMeasure :=
      hf.ofReal.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have ht := h.indicator (s := {z : Site | z.1 = σ})
      (measurableSet_eq_fun measurable_fst measurable_const)
    have eg : g = {z : Site | z.1 = σ}.indicator (fun z => (f z.2 : ℂ)) := by
      funext z
      simp [g,Set.indicator]
    rw [eg]
    exact ht
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  refine ⟨Measure.ae_count_iff.mpr fun s => ?_,integrable_count_iff.mpr Summable.of_finite⟩
  by_cases h : s = σ
  · simpa [g,h,Complex.norm_real,Real.norm_eq_abs] using hf.integrable_sq
  simp [g,h]

theorem spin_contractive {u : FormVector (n+1)} (hu : SobolevFermion u) (hm : formMass u = 1)
    (i : Fin (n+1)) {e : ι → TailL2 n} (he : _root_.Orthonormal ℂ e) (S : Finset ι) (σ : Fin 2) :
    Contractive (fun j : ↥S × Bool => frameOrb i u (e j.1) σ j.2) := by
  apply contraction_of_unit
  intro f hf hn
  let η := fun z : Site => if z.1 = σ then (f z.2 : ℂ) else 0
  have hη : MemLp η 2 siteMeasure := test_spin σ hf
  have ht : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1 := by
    rw [integral_prod _ hη.norm.integrable_sq,integral_count,Finset.sum_eq_single σ]
    · simpa [η,Complex.norm_real,Real.norm_eq_abs,mass] using hn
    · intro s _ hs
      simp [η,hs]
    simp
  let z := fun m => ∫ x, (f x : ℂ)*sliceFn i u.value (e m) σ x
  have eq (m) : (∫ x, star (η x) * slice i u (e m) x ∂siteMeasure) = z m := by
    rw [integral_prod _ (OAI.Coulomb.integrable_star_mul hη (slice_memLp hu i (e m))),
      integral_count,Finset.sum_eq_single σ]
    · simp only [η,ite_true,← starRingEnd_apply,Complex.conj_ofReal]
      rfl
    · intro s _ hs
      simp [η,hs]
    simp
  have h := finite_slice_pauli_sobolev hu i he S hη ht
  simp_rw [eq,hm] at h
  let c := Real.sqrt ((n+1 : ℕ) : ℝ)
  have hpart (m) (b) : overlap f (frameOrb i u (e m) σ b).f = c * part b (z m) := by
    have hi : Integrable (fun x => (f x : ℂ)*sliceFn i u.value (e m) σ x) :=
      hf.ofReal.integrable_mul (sliceFn_mem hu.1 i (e m) σ)
    unfold z overlap
    rw [← part_integral hi,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      cases b <;> simp [frameOrb,scaleOrb,splitOrb,part,c,mul_left_comm])
  rw [Fintype.sum_prod_type]
  simp only [hpart,mul_pow,← Finset.mul_sum,split_sum]
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun m => ‖z m‖^2)]
  unfold c
  rw [Real.sq_sqrt (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

theorem graph_spin_frame (F : fermionGraph (n+1)) (hm : formMass (graphFormVector F) = 1)
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) (S : Finset ι) (σ : Fin 2)
    {p : Space → ℝ} {L : ℝ≥0} (hp : LipschitzWith L p) (hb : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) :
    let u := fun j : ↥S × Bool => localize p (frameOrb i (graphFormVector F) (B j.1) σ j.2)
    (∀ j, Regular (u j)) ∧ Contractive u :=
  ⟨fun _ => (frame_regular (graphFormVector_sobolev F) _ _ _ _).localize hp hb,
    (spin_contractive (graphFormVector_sobolev F) hm i B.orthonormal S σ).localize
      hp.continuous.measurable hb⟩

end
end AtomicIonization.Unconditional.Slater
