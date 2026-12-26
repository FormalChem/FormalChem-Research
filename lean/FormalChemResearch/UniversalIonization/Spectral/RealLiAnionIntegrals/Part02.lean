module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionIntegrals.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Set Filter Universal
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1000000
namespace RealLiAnionIntegrals
open RealLiAnionCert
open SecondPeriod.SlaterTrials (triangular)
open HydrogenAngular (Sphere surface)
open scoped ENNReal Pointwise
private theorem mem_stabilizer (p : Perm) (h : spins ∘ p = spins) : p ∈ stabilizer := by
  have hu (i : Fin 4) (hi : spins i = 0) : p i = 0 ∨ p i = 2 := by
    have e : spins (p i) = 0 := (congrFun h i).trans hi
    exact (show ∀ j, spins j = 0 → j = 0 ∨ j = 2 by decide) _ e
  have hd (i : Fin 4) (hi : spins i = 1) : p i = 1 ∨ p i = 3 := by
    have e : spins (p i) = 1 := (congrFun h i).trans hi
    exact (show ∀ j, spins j = 1 → j = 1 ∨ j = 3 by decide) _ e
  have u : (p 0 = 0 ∧ p 2 = 2) ∨ (p 0 = 2 ∧ p 2 = 0) := by
    have := p.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h₀ := hu 0 rfl
    have h₂ := hu 2 rfl
    grind
  have d : (p 1 = 1 ∧ p 3 = 3) ∨ (p 1 = 3 ∧ p 3 = 1) := by
    have := p.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h₁ := hd 1 rfl
    have h₃ := hd 3 rfl
    grind
  simp only [stabilizer, Finset.mem_insert, Finset.mem_singleton]
  rcases u with ⟨h₀,h₂⟩|⟨h₀,h₂⟩ <;> rcases d with ⟨h₁,h₃⟩|⟨h₁,h₃⟩
  · exact Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption)
  · exact Or.inr (Or.inr (Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption)))
  · exact Or.inr (Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption))
  · exact Or.inr (Or.inr (Or.inr (by apply Equiv.ext; intro i; fin_cases i <;> assumption)))

def amplitude (C E : Blocks) (x : Configuration 4) :=
  pairProduct C E x - pairProduct C E (x ∘ downSwap)

private theorem seed_value (C E : Blocks) (s : Spins 4) (x : Configuration 4) :
    (seed C E).value s x =
      if s = spins then (pairProduct C E x : ℂ)/2 else 0 := by
  simp only [seed, scaleForm, (pairProduct_spatial C E).choose_spec.2]
  split <;> push_cast <;> ring

theorem trial_value (C E : Blocks) (x : Configuration 4) :
    (trial C E).value spins x = ↑(amplitude C E x) := by
  rw [trial, antisym_value, ← Finset.sum_subset (Finset.subset_univ stabilizer)]
  · have hs : Equiv.Perm.sign upSwap = -1 :=
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2)
    have ht : Equiv.Perm.sign downSwap = -1 :=
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)
    have hswap : pairProduct C E (x ∘ upSwap) = pairProduct C E (x ∘ downSwap) := by
      simp [pairProduct, upSwap, downSwap, Equiv.swap_apply_def]
      ring
    have hboth : pairProduct C E (x ∘ (upSwap * downSwap : Perm)) = pairProduct C E x := by
      simp [pairProduct, upSwap, downSwap, Equiv.swap_apply_def]
      ring
    have e₁ : spins ∘ upSwap = spins := by decide
    have e₂ : spins ∘ downSwap = spins := by decide
    have e₃ : spins ∘ (upSwap * downSwap : Perm) = spins := by decide
    rw [stabilizer, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [seed_value, e₁, e₂, e₃, ite_true, Equiv.Perm.sign_mul, hs, ht,
      Equiv.Perm.sign_one, hswap, hboth, amplitude]
    simp
    ring
  · intro p _ hp
    have h : spins ∘ p ≠ spins := fun he => hp (mem_stabilizer p he)
    simp [seed_value, h]

theorem trial_zero (C E : Blocks) (s : Spins 4) (h : (∑ i, (s i).val) ≠ 2)
    (x : Configuration 4) : (trial C E).value s x = 0 := by
  rw [trial, antisym_value]
  refine Finset.sum_eq_zero fun p _ => ?_
  have he : s ∘ p ≠ spins := by
    intro e
    apply h
    rw [← Equiv.sum_comp p (fun i => (s i).val)]
    change (∑ i, ((s ∘ p) i).val) = _
    rw [e]
    decide
  simp [seed_value, he]

def sector (F : FormVector 4) (s : Spins 4) : FormVector 4 where
  value t := (scaleForm (if t = s then 1 else 0) F).value t
  gradient t := (scaleForm (if t = s then 1 else 0) F).gradient t

private theorem sector_sobolev {F : FormVector 4} (hf : SobolevVector F) (s : Spins 4) :
    SobolevVector (sector F s) := by
  have h (t : Spins 4) := hf.scale (if t = s then 1 else 0)
  exact ⟨fun t => (h t).1 t, fun t => (h t).2.1 t, fun t => (h t).2.2 t⟩

private theorem sector_mass (F : FormVector 4) (s : Spins 4) :
    formMass (sector F s) = ∫ x, ‖F.value s x‖^2 := by
  rw [formMass, Finset.sum_eq_single s]
  · simp [sector,scaleForm]
  · intro t _ ht
    simp [sector,scaleForm,ht]
  · simp

private theorem sector_energy (F : FormVector 4) (s : Spins 4) (Z : ℝ) :
    formEnergy Z (sector F s) =
      1/2 * (∑ i, ∑ a, ∫ x, ‖F.gradient s i a x‖^2) -
      Z * (∑ i, ∫ x, ‖F.value s x‖^2 / ‖x i‖) +
      (∑ i, ∑ j, if i < j then ∫ x, ‖F.value s x‖^2 / ‖x i - x j‖ else 0) := by
  rw [formEnergy, Finset.sum_eq_single s, Finset.sum_eq_single s, Finset.sum_eq_single s]
  · simp [sector,scaleForm]
  all_goals first | (intro t _ ht; simp [sector,scaleForm,ht]) | simp

private theorem sector_sum (F : FormVector 4) (Z : ℝ) :
    formEnergy Z F = ∑ s, formEnergy Z (sector F s) := by
  rw [formEnergy]
  simp only [sector_energy, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

private theorem forms_equal {F G : FormVector 4} (hF : SobolevVector F) (hG : SobolevVector G)
    (hv : ∀ s x, F.value s x = G.value s x) (Z : ℝ) :
    formMass F = formMass G ∧ formEnergy Z F = formEnergy Z G := by
  have e : ∀ s, F.value s =ᵐ[volume] G.value s := fun s => Eventually.of_forall (hv s)
  refine ⟨by simp only [formMass, hv], formEnergy_congr_ae Z F G e ?_⟩
  intro s i a
  exact ((hF.2.2 s i a).congr_ae (e s) EventuallyEq.rfl).unique
    (hG.2.2 s i a) (hF.2.1 s i a) (hG.2.1 s i a)

theorem trial_vector (C E : Blocks) : SobolevVector (trial C E) :=
  ⟨(trial_sobolev C E).1, (trial_sobolev C E).2.1, (trial_sobolev C E).2.2.1⟩

private theorem sector_move (C E : Blocks) (p : Perm) (Z : ℝ) :
    formMass (sector (trial C E) (spins ∘ p)) = formMass (sector (trial C E) spins) ∧
    formEnergy Z (sector (trial C E) (spins ∘ p)) = formEnergy Z (sector (trial C E) spins) := by
  have h := sector_sobolev (trial_vector C E)
  have he (s : Spins 4) (x : Configuration 4) :
      (sector (trial C E) (spins ∘ p)).value s x =
      (scaleForm (Slater.parity p) (reindexForm p (sector (trial C E) spins))).value s x := by
    have eq : s ∘ p.symm = spins ↔ s = spins ∘ p := by
      constructor
      · intro e
        funext i
        simpa using congrFun e (p i)
      · rintro rfl
        funext i
        simp
    simp only [sector,scaleForm,reindexForm,Slater.parity,Complex.ofReal_intCast,eq]
    by_cases h' : s = spins ∘ p
    · subst s
      have e : (spins ∘ p) ∘ p.symm = spins := by funext i; simp
      have ex : (x ∘ p.symm) ∘ p = x := by funext i; simp
      simpa [e,ex,trial] using antisym_signed (seed C E) p spins (x ∘ p.symm)
    · simp [h']
  have e := forms_equal (h _) (((h spins).reindex p).scale (Slater.parity p)) he Z
  simpa only [formMass_scale, formEnergy_scale, formMass_reindex, formEnergy_reindex,
    Slater.parity, real_sign_sq, one_mul] using e

def sectors : Finset (Spins 4) :=
  {spins, spins ∘ Equiv.swap 0 1, spins ∘ Equiv.swap 0 3, spins ∘ Equiv.swap 2 1,
    spins ∘ Equiv.swap 2 3, spins ∘ (Equiv.swap 0 1 * Equiv.swap 2 3 : Perm)}

private theorem active_sector (s : Spins 4) (hs : (∑ i, (s i).val) = 2) : s ∈ sectors := by
  have e : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
  have h : ∀ a b c d : Fin 2, a.val + b.val + c.val + d.val = 2 →
      ![a,b,c,d] ∈ sectors := by decide
  rw [e]
  apply h
  simpa [Fin.sum_univ_succ, add_assoc] using hs

private theorem sector_count (f : Spins 4 → ℝ)
    (he : ∀ p : Perm, f (spins ∘ p) = f spins)
    (hz : ∀ s : Spins 4, (∑ i, (s i).val) ≠ 2 → f s = 0) :
    ∑ s, f s = 6 * f spins := by
  rw [← Finset.sum_subset (Finset.subset_univ sectors)
    (fun s _ hs => hz s fun h => hs (active_sector s h))]
  have h : ∀ s ∈ sectors, f s = f spins := by
    simp only [sectors, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> first | rfl | exact he _
  rw [Finset.sum_congr rfl h, Finset.sum_const, show sectors.card = 6 by decide]
  simp

theorem trial_sectors (C E : Blocks) (Z : ℝ) :
    formMass (trial C E) = 6 * formMass (sector (trial C E) spins) ∧
    formEnergy Z (trial C E) = 6 * formEnergy Z (sector (trial C E) spins) := by
  have hz (s : Spins 4) (hs : (∑ i, (s i).val) ≠ 2) :
      formMass (sector (trial C E) s) = 0 ∧ formEnergy Z (sector (trial C E) s) = 0 := by
    have h := sector_sobolev (trial_vector C E) s
    have e (t : Spins 4) (x : Configuration 4) : (sector (trial C E) s).value t x =
        (scaleForm 0 (sector (trial C E) s)).value t x := by
      by_cases ht : t = s
      · subst t
        simp [sector,scaleForm,trial_zero C E s hs]
      · simp [sector,scaleForm,ht]
    simpa [formMass_scale,formEnergy_scale] using forms_equal h (h.scale 0) e Z
  constructor
  · have e := sector_count (fun s => formMass (sector (trial C E) s))
      (fun p => (sector_move C E p Z).1) (fun s h => (hz s h).1)
    simpa only [sector_mass] using! e
  · rw [sector_sum]
    exact sector_count (fun s => formEnergy Z (sector (trial C E) s))
      (fun p => (sector_move C E p Z).2) (fun s h => (hz s h).2)

/-- Matrix element in a fixed spin sector, with the real inner product on complex fields. -/
def sectorBilinear (Z : ℝ) (F T : FormVector 4) (s : Spins 4) :=
  1/2 * (∑ i, ∑ a, ∫ x, ⟪F.gradient s i a x,T.gradient s i a x⟫_ℝ) -
    Z * (∑ i, ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i‖) +
    (∑ i, ∑ j, if i < j then ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i - x j‖ else 0)

private theorem polarization {f g t : Configuration 4 → ℂ} (w : Configuration 4 → ℝ)
    (hf : Integrable (fun x => ‖f x‖^2 / w x))
    (hg : Integrable (fun x => ‖g x‖^2 / w x))
    (ht : Integrable (fun x => ‖t x‖^2 / w x)) (he : ∀ᵐ x, t x = f x - g x) :
    (∫ x, ⟪f x,t x⟫_ℝ / w x) =
      ((∫ x, ‖t x‖^2 / w x) + (∫ x, ‖f x‖^2 / w x) - (∫ x, ‖g x‖^2 / w x)) / 2 := by
  rw [← integral_add ht hf, ← integral_sub (ht.fun_add hf) hg, ← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

private theorem polarization_grad {f g t : Configuration 4 → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) (ht : MemLp t 2) (he : ∀ᵐ x, t x = f x - g x) :
    (∫ x, ⟪f x,t x⟫_ℝ) =
      ((∫ x, ‖t x‖^2) + (∫ x, ‖f x‖^2) - (∫ x, ‖g x‖^2)) / 2 := by
  have h {u : Configuration 4 → ℂ} (hu : MemLp u 2) :
      Integrable (fun x => ‖u x‖^2 / (1:ℝ)) := by
    simp only [div_one]
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  simpa only [div_one] using polarization (fun _ => 1) (h hf) (h hg) (h ht) he

private theorem polar_sector {F G T : FormVector 4} (hf : SobolevVector F)
    (hg : SobolevVector G) (ht : SobolevVector T) (Z : ℝ) (s : Spins 4)
    (hv : ∀ x, T.value s x = F.value s x - G.value s x) :
    sectorBilinear Z F T s = (formEnergy Z (sector T s) + formEnergy Z (sector F s) -
      formEnergy Z (sector G s)) / 2 := by
  have hd (i : Fin 4) (a : Fin 3) :
      ∀ᵐ x, T.gradient s i a x = F.gradient s i a x - G.gradient s i a x := by
    let U := sumForm ![F,scaleForm (-1) G]
    have hu : SobolevVector U := by
      apply SobolevVector.sum
      intro j
      fin_cases j
      · exact hf
      · exact hg.scale _
    have h : T.value s =ᵐ[volume] U.value s := by
      refine Eventually.of_forall fun x => ?_
      simp [hv, U, sumForm, Fin.sum_univ_two, scaleForm, sub_eq_add_neg]
    have e := ((ht.2.2 s i a).congr_ae h EventuallyEq.rfl).unique
      (hu.2.2 s i a) (ht.2.1 s i a) (hu.2.1 s i a)
    simpa [U,sumForm,Fin.sum_univ_two,scaleForm,sub_eq_add_neg,EventuallyEq] using e
  have hk (i : Fin 4) (a : Fin 3) :=
    polarization_grad (hf.2.1 s i a) (hg.2.1 s i a) (ht.2.1 s i a) (hd i a)
  have hn (i : Fin 4) := polarization (fun x => ‖x i‖)
    (hf.nuclear_integrable s i) (hg.nuclear_integrable s i) (ht.nuclear_integrable s i)
    (Eventually.of_forall hv)
  have hp (i j : Fin 4) :
      (if i < j then ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i-x j‖ else 0) =
        ((if i < j then ∫ x, ‖T.value s x‖^2 / ‖x i-x j‖ else 0) +
         (if i < j then ∫ x, ‖F.value s x‖^2 / ‖x i-x j‖ else 0) -
         (if i < j then ∫ x, ‖G.value s x‖^2 / ‖x i-x j‖ else 0)) / 2 := by
    split
    · rename_i h
      exact polarization (fun x => ‖x i-x j‖)
        (hf.pair_integrable s i j h.ne) (hg.pair_integrable s i j h.ne)
        (ht.pair_integrable s i j h.ne) (Eventually.of_forall hv)
    · norm_num
  simp only [sectorBilinear, hk, hn, hp, sector_energy, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

def unexchanged (C E : Blocks) : FormVector 4 := (pairProduct_spatial C E).choose

theorem unexchanged_value (C E : Blocks) (s : Spins 4) (x : Configuration 4) :
    (unexchanged C E).value s x = ↑(pairProduct C E x) := (pairProduct_spatial C E).choose_spec.2 s x

private theorem trial_difference (C E : Blocks) (x : Configuration 4) :
    (trial C E).value spins x = (unexchanged C E).value spins x -
      (reindexForm downSwap (unexchanged C E)).value spins x := by
  simp only [trial_value, amplitude, reindexForm, unexchanged_value, Complex.ofReal_sub,
    downSwap, Equiv.symm_swap]

/-- The two equal-spin assignments within each pair of pairs account for the
factor two in addition to the six spin sectors. -/
theorem trial_energy_reduction (C E : Blocks) (Z : ℝ) :
    formEnergy Z (trial C E) =
      12 * sectorBilinear Z (unexchanged C E) (trial C E) spins := by
  have hf : SobolevVector (unexchanged C E) := (pairProduct_spatial C E).choose_spec.1
  have h := polar_sector hf (hf.reindex downSwap) (trial_vector C E) Z spins
    (trial_difference C E)
  have hs (s : Spins 4) : s ∘ downSwap.symm = spins ↔ s = spins := by
    have he : spins ∘ downSwap = spins := by decide
    constructor
    · intro e
      rw [← he]
      funext i
      simpa using congrFun e (downSwap i)
    · rintro rfl
      exact (show spins ∘ downSwap.symm = spins by decide)
  have eq : sector (reindexForm downSwap (unexchanged C E)) spins =
      reindexForm downSwap (sector (unexchanged C E) spins) := by
    unfold sector reindexForm scaleForm
    simp only [hs]
  rw [eq, formEnergy_reindex] at h
  rw [(trial_sectors C E Z).2, h]
  ring

theorem trial_mass_reduction (C E : Blocks) :
    formMass (trial C E) = 12 * ∫ x, pairProduct C E x * amplitude C E x := by
  have hf : SobolevVector (unexchanged C E) := (pairProduct_spatial C E).choose_spec.1
  have h := polarization_grad (hf.1 spins) ((hf.reindex downSwap).1 spins)
    ((trial_vector C E).1 spins) (Eventually.of_forall (trial_difference C E))
  have he : (∫ x, ‖(reindexForm downSwap (unexchanged C E)).value spins x‖^2) =
      ∫ x, ‖(unexchanged C E).value spins x‖^2 := by
    rw [← integral_reindex downSwap (fun x => ‖(unexchanged C E).value spins x‖^2)]
    simp only [reindexForm, unexchanged_value]
  rw [he, add_sub_cancel_right] at h
  have hi (x : Configuration 4) :
      ⟪(unexchanged C E).value spins x, (trial C E).value spins x⟫_ℝ =
      pairProduct C E x * amplitude C E x := by
    have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
    rw [unexchanged_value, trial_value, e, e (amplitude C E x), real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  simp_rw [hi] at h
  rw [(trial_sectors C E 3).1, sector_mass, h]
  ring

theorem unit_prod {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (k l : ℕ) :
    (∫ x, legendre k ⟪v,x⟫_ℝ * legendre l ⟪w,x⟫_ℝ ∂sphereLaw) =
      if k = l then 1 / (2*(k:ℝ)+1) * legendre k ⟪v,w⟫_ℝ else 0 := by
  split
  · subst l
    exact sphereLaw_legendre_reproducing k hv hw
  · rename_i h
    let e : Space := PiLp.single 2 2 1
    let U := (ℝ ∙ (e-v))ᗮ.reflection
    have hu : U e = v := Submodule.reflection_sub (by simp [e,hv])
    have hc : Continuous (fun x => legendre k ⟪v,x⟫_ℝ * legendre l ⟪w,x⟫_ℝ) :=
      ((legendrePoly k).continuous.comp (continuous_const.inner continuous_id)).mul
        ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))
    rw [← sphereLaw_isometry U,
      integral_map U.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    have he (x : Space) : ⟪v,U x⟫_ℝ = x 2 := by
      rw [← hu,U.inner_map_map]
      simp [e, EuclideanSpace.inner_single_left]
    have he' (x : Space) : ⟪w,U x⟫_ℝ = ⟪U.symm w,x⟫_ℝ := by
      rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
    simp_rw [he,he']
    exact sphereLaw_legendre_orthog_ne h (by simpa using hw)

def zonal (l : ℕ) (v x : Space) := legendre l ⟪v,hpsUnit x⟫_ℝ

theorem hpsUnit_ray (s : Sphere) {r : ℝ} (hr : 0 < r) : hpsUnit (r • s.val) = s.val := by
  rw [hpsUnit, norm_smul, HydrogenAngular.unit s, mul_one, Real.norm_of_nonneg hr.le,
    inv_smul_smul₀ hr.ne']

theorem zonal_meas (l : ℕ) (v : Space) : Measurable (zonal l v) := by
  unfold zonal legendre hpsUnit
  fun_prop

theorem zonal_bound (l : ℕ) {v : Space} (hv : ‖v‖ = 1) (x : Space) : |zonal l v x| ≤ 1 := by
  apply abs_legendre_le_one
  by_cases hx : x = 0
  · simp [hx,hpsUnit]
  simpa [hv,hpsUnit_norm hx] using abs_real_inner_le_norm v (hpsUnit x)

theorem zonal_overlap {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (k l n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => zonal k v x * zonal l w x * radialPrimitive n a ‖x‖) ∧
    (∫ x, zonal k v x * zonal l w x * radialPrimitive n a ‖x‖) =
      4 * Real.pi * (if k = l then 1 / (2*(k:ℝ)+1) * legendre k ⟪v,w⟫_ℝ else 0) *
        ((n+2).factorial / a^(n+3)) := by
  have hi : Integrable (fun x : Space => radialPrimitive n a ‖x‖) :=
    Integrable.of_integral_ne_zero ((space_moment n ha).trans_ne (by positivity))
  have hm := ((zonal_meas k v).mul (zonal_meas l w)).aestronglyMeasurable (μ := volume)
  change AEStronglyMeasurable (fun x => zonal k v x * zonal l w x) volume at hm
  have h := hi.bdd_mul (c := 1) hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (zonal_bound k hv x) (zonal_bound l hw x) (abs_nonneg _) zero_le_one).trans
      (by norm_num))
  refine ⟨h, ?_⟩
  rw [HydrogenAngular.polar_integral h, ← radial_moment (n+2) ha, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e (s : Sphere) : radialPrimitive n a ‖r • s.val‖ = radialPrimitive n a r := by
    rw [norm_smul, HydrogenAngular.unit, mul_one, Real.norm_of_nonneg hr.le]
  simp only [e,zonal,hpsUnit_ray _ hr,smul_eq_mul]
  rw [integral_mul_const, surface_integral (f := fun x => legendre k ⟪v,x⟫_ℝ *
    legendre l ⟪w,x⟫_ℝ) (by unfold legendre; fun_prop), unit_prod hv hw]
  unfold radialPrimitive
  rw [pow_add]
  ring

theorem rate_add (l m : Fin 3) (i : Index l) (j : Index m) :
    (rate (code l i + code m j) : ℝ) = zeta (code l i) + zeta (code m j) := by
  have h : ∀ (l m : Fin 3) (i : Index l) (j : Index m),
      (code l i + code m j) / 11 = code l i / 11 + code m j / 11 := by decide +kernel
  unfold rate zeta exp2
  rw [h]
  push_cast
  ring

theorem D_pos : 0 < (D : ℝ) := by exact_mod_cast (by decide : 0 < D)

private theorem moments_data : ∀ (l : Fin 3) (i j : Index l) (k : Fin 3),
    scale ∣ rawMom (code l i) (code l j) k.val := by decide +kernel

theorem scaled_moment (l : Fin 3) (i j : Index l) (k : Fin 3) :
    (mom (code l i) (code l j) k.val : ℝ) =
      (D : ℝ) * (↑(code l i % 11 + code l j % 11 + k.val).factorial /
        (zeta (code l i) + zeta (code l j))^(code l i % 11 + code l j % 11 + k.val + 1)) := by
  have hi := (basis_bounds l i).1
  have hj := (basis_bounds l j).1
  have h := (moment_exact (exp_dvd (code l i + code l j) (by omega))
    (code l i % 11 + code l j % 11 + k.val) 0 (by omega)).2
  change _ = _ * SecondPeriod.SlaterTrials.moment _ (rate (code l i + code l j)) at h
  have e := congrArg (fun q : ℚ => (q:ℝ)) h
  dsimp only [SecondPeriod.SlaterTrials.moment] at e
  push_cast at e
  rw [rate_add] at e
  change ((↑(rawMom (code l i) (code l j) k.val / scale) : ℤ) : ℝ) = _
  rw [Int.cast_natCast, Nat.cast_div (moments_data l i j k) scale_pos.ne',
    rawMom, Nat.cast_mul, e]
  have := scale_pos
  field_simp

private theorem overlap_data : ∀ (l : Fin 3) (i j : Index l),
    entry S l i j = mom (code l i) (code l j) 2 := by decide +kernel

theorem overlap_exact (l : Fin 3) (i j : Index l) :
    (entry S l i j : ℝ) / D =
      (↑(code l i % 11 + code l j % 11 + 2).factorial /
        (zeta (code l i) + zeta (code l j))^(code l i % 11 + code l j % 11 + 3)) := by
  rw [overlap_data, div_eq_iff D_pos.ne', mul_comm _ (D : ℝ)]
  exact scaled_moment l i j 2

/-- Independent check on the signed decoding and the division by eight in H. -/
private theorem one_data : ∀ (l : Fin 3) (i j : Index l),
    let u := code l i
    let v := code l j
    let m := (↑(v%11) : ℤ)
    let y := (↑(1 + 7*(v/11)) : ℤ)
    let z := (↑(l.val*(l.val+1)) : ℤ)
    8 * entry H l i j =
      4*(z-m*(m+1))*mom u v 0 + 4*((m+1)*y-6)*mom u v 1 - y*y*mom u v 2 := by
  decide +kernel

def pairMoment (u v k : ℕ) : ℝ :=
  ↑(u % 11 + v % 11 + k).factorial / (zeta u + zeta v)^(u % 11 + v % 11 + k + 1)

theorem one_exact (l : Fin 3) (i j : Index l) :
    let u := code l i
    let v := code l j
    let m := (↑(v%11) : ℝ)
    (entry H l i j : ℝ) / D =
      (((l.val:ℝ)*(l.val+1) - m*(m+1))*pairMoment u v 0 +
      (2*(m+1)*zeta v-6)*pairMoment u v 1 - zeta v^2*pairMoment u v 2)/2 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (one_data l i j)
  dsimp only at h ⊢
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.cast_one] at h
  have e (k : Fin 3) : (mom (code l i) (code l j) k.val : ℝ) =
      D * pairMoment (code l i) (code l j) k.val := scaled_moment l i j k
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  norm_num at e₀ e₁ e₂
  rw [e₀,e₁,e₂] at h
  rw [div_eq_iff D_pos.ne']
  unfold zeta
  linear_combination h / 8

def masks (L : ℕ) : List ℕ :=
  match L with
  | 0 => masks0
  | 1 => masks1
  | 2 => masks2
  | 3 => masks3
  | 4 => masks4
  | _ => []

def used (L u v : ℕ) : Prop :=
  (((masks L)[min u v]?.getD 0) >>> max u v) % 2 ≠ 0

private theorem table_valid (L : ℕ) (hL : L ≤ 4) : validTable L (masks L) = true := by
  have h := liCert.1
  simp only [validKernels,Bool.and_eq_true] at h
  interval_cases L
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem exact_cell (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33)
    (huv : u ≤ v) (h : used L u v) :
    supported L u v = true ∧ packedKernel L u v * scale = rawK L u v := by
  have ht := table_valid L hL
  unfold used at h
  rw [min_eq_left huv, max_eq_right huv] at h
  cases e : (masks L)[u]? with
  | none => simp [e] at h
  | some m =>
    simp only [e,Option.getD_some] at h
    have hn : m ≠ 0 := by intro he; simp [he] at h
    have he : (List.zipWith (validRow L) indices (masks L))[u]? = some (validRow L u m) :=
      List.getElem?_zipWith_eq_some.mpr ⟨u,m,by simp [indices,hu],e,rfl⟩
    have hr : validRow L u m = true := (List.all_eq_true.mp ht) _ (List.mem_of_getElem? he)
    simp only [validRow, Bool.or_eq_true, beq_iff_eq, hn, false_or] at hr
    have hc := List.all_eq_true.mp hr v (by simp [indices,hv])
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      not_lt.mpr huv, h, false_or] at hc
    exact hc.1

theorem packed_kernel_eq (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33)
    (h : used L u v) :
    radialKernelReal L u v = (packedKernel L (min u v) (max u v) : ℝ) / (D : ℝ) := by
  have hh := exact_cell L (min u v) (max u v) hL (by omega) (by omega) min_le_max
    (by simpa [used, min_eq_left (min_le_max : min u v ≤ max u v), max_eq_right (min_le_max : min u v ≤ max u v)] using h)
  have hsym : kernel L u v = kernel L (min u v) (max u v) := by
    rcases le_total u v with h'|h'
    · rw [min_eq_left h', max_eq_right h']
    · rw [min_eq_right h', max_eq_left h']
      simp only [kernel,supported, Bool.and_comm, add_comm]
  rw [radial_kernel_eq_cert L u v hL hu hv, hsym, div_eq_div_iff scale_pos.ne' D_pos.ne',
    kernel, ite_eq_left hh.1]
  have hy := hh.2.symm
  unfold rawK at hy
  exact_mod_cast hy

def radial (u : ℕ) (x : Space) : ℝ := radialPrimitive (u%11) (zeta u) ‖x‖

def factor (l : Fin 3) (j : Index l) (v y : Space) : ℝ :=
  zonal l.val v y * radial (code l j) y

theorem factor_product (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun y => factor l i v y * factor m j w y) ∧
    (∫ y, factor l i v y * factor m j w y) =
      4 * Real.pi * (if l = m then 1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ else 0) *
        pairMoment (code l i) (code m j) 2 := by
  unfold factor radial pairMoment
  simp only [mul_mul_mul_comm (zonal _ _ _) (radialPrimitive _ _ _) (zonal _ _ _),
    radialPrimitive_mul]
  simpa only [Fin.ext_iff] using zonal_overlap hv hw l.val m.val
    (code l i % 11 + code m j % 11) (add_pos (zeta_pos (code l i)) (zeta_pos (code m j)))

theorem basisPair_factor (l : Fin 3) (i j : Index l) (x y : Space) :
    basisPair l i j ![x,y] = radial (code l i) x * factor l j (hpsUnit x) y := by
  rw [basisPair_eq]
  simp only [radial, factor, zonal, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem factor_same (l : Fin 3) (i j : Index l) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ y, factor l i v y * factor l j w y) =
      4 * Real.pi * (1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ) *
        ((entry S l i j : ℝ) / D) := by
  rw [(factor_product l l i j hv hw).2, ite_eq_left rfl, overlap_exact]
  rfl

def merge (A B : Blocks) (l : Fin 3) (i j : Index l) : ℤ :=
  ∑ k : Index l, ∑ t : Index l, entry A l i k * entry S l k t * entry B l j t

def Merge (A B R : Blocks) : Prop :=
  ∀ (l : Fin 3) (i j : Index l), entry R l i j = merge A B l i j

def traceSum (A B : Blocks) : ℤ :=
  ∑ l : Fin 3, ∑ i : Index l, ∑ j : Index l,
    (2*(l.val:ℤ)+1) * entry A l i j * entry B l i j

def Eval {α : Type} [MeasureSpace α] (f : α → ℝ) (c : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = c

theorem Eval.const_mul {α : Type} [MeasureSpace α] {f : α → ℝ} {r : ℝ}
    (h : Eval f r) (c : ℝ) : Eval (fun x => c * f x) (c*r) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

theorem Eval.sum {α ι : Type} [MeasureSpace α] [Fintype ι] {f : ι → α → ℝ}
    {r : ι → ℝ} (h : ∀ i, Eval (f i) (r i)) : Eval (fun x => ∑ i, f i x) (∑ i, r i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    by rw [integral_finsetSum _ (fun i _ => (h i).1)]
       exact Finset.sum_congr rfl fun i _ => (h i).2⟩

theorem Eval.eq {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (he : ∀ x, f x = g x) (ht : r = t) : Eval g t := by
  rwa [← funext he, ← ht]

def pairFn (A : Blocks) (x y : Space) := geminal A ![x,y]

def coeff (A : Blocks) (l : Fin 3) (i j : Index l) (x : Space) :=
  (2*(l.val:ℝ)+1) * (entry A l i j : ℝ) * radial (code l i) x

theorem pairFn_expand (A : Blocks) (x y : Space) :
    pairFn A x y =
      ∑ l : Fin 3, ∑ i : Index l, ∑ j : Index l, coeff A l i j x * factor l j (hpsUnit x) y := by
  simp only [pairFn,geminal,basisPair_factor,coeff,mul_assoc]

private theorem half_convolution (A : Blocks) (l : Fin 3) (k : Index l)
    {x z : Space} (hx : x ≠ 0) (hz : z ≠ 0) :
    Eval (fun y => factor l k (hpsUnit x) y * pairFn A z y)
      (∑ j : Index l, ∑ t : Index l,
        coeff A l j t z * (4 * Real.pi * (1 / (2*(l.val:ℝ)+1) *
          legendre l.val ⟪hpsUnit x,hpsUnit z⟫_ℝ) * ((entry S l k t : ℝ) / D))) := by
  have hv := hpsUnit_norm hx
  have hw := hpsUnit_norm hz
  have aux (m : Fin 3) (j t : Index m) :=
    Eval.const_mul (factor_product l m k t hv hw) (coeff A m j t z)
  refine (Eval.sum fun m => Eval.sum fun j => Eval.sum fun t => aux m j t).eq
    (fun y => ?_) ?_
  · rw [pairFn_expand]
    simp only [Finset.mul_sum, mul_left_comm (factor _ _ _ _) (coeff _ _ _ _ _)]
  · rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      rw [ite_eq_left rfl, overlap_exact]
      rfl
    · intro m _ hne
      simp [Ne.symm hne]
    · simp

theorem contract_pair {A B R : Blocks} (h : Merge A B R) {x z : Space} (hx : x ≠ 0)
    (hz : z ≠ 0) :
    (∫ y, pairFn A x y * pairFn B z y) = 4 * Real.pi / D * pairFn R x z := by
  have e := Eval.sum fun l => Eval.sum fun i => Eval.sum fun k =>
    (half_convolution B l k hx hz).const_mul (coeff A l i k x)
  refine (e.eq (g := fun y => pairFn A x y * pairFn B z y) (fun y => ?_) ?_).2
  · rw [pairFn_expand A]
    simp only [Finset.sum_mul,mul_assoc]
  · rw [pairFn_expand R]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coeff
    rw [h l i j]
    simp only [merge, Int.cast_sum, Int.cast_mul, factor, zonal, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
    have hw : 0 < 2 * (l.val:ℝ)+1 := by positivity
    have hd := D_pos
    field_simp

theorem diagonal (A : Blocks) :
    (∫ x, pairFn A x x) = 4 * Real.pi / D * (traceSum A S : ℝ) := by
  have aux (l : Fin 3) (i j : Index l) :
      Eval (fun x => basisPair l i j ![x,x])
        (4 * Real.pi * ((entry S l i j : ℝ) / D)) := by
    have e := space_moment (code l i % 11 + code l j % 11)
      (add_pos (zeta_pos (code l i)) (zeta_pos (code l j)))
    have ha := zeta_pos (code l i)
    have hb := zeta_pos (code l j)
    have hi := Integrable.of_integral_ne_zero (e.trans_ne (by positivity))
    have he : (fun x => basisPair l i j ![x,x]) =ᵐ[volume]
        (fun x => radialPrimitive (code l i % 11 + code l j % 11)
          (zeta (code l i) + zeta (code l j)) ‖x‖) := by
      filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
      simp only [basisPair_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq, hpsUnit_norm hx, one_pow, legendre_eval_one, one_mul,
        radialPrimitive_mul]
    refine ⟨hi.congr he.symm, (integral_congr_ae he).trans ?_⟩
    rw [overlap_exact]
    exact e.trans (by ring)
  have h := Eval.sum fun l => Eval.sum fun i => Eval.sum fun j =>
    (aux l i j).const_mul ((2*(l.val:ℝ)+1) * (entry A l i j : ℝ))
  refine h.2.trans ?_
  simp only [traceSum,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,
    Int.cast_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Spatial.mem {n : ℕ} {f : Configuration n → ℝ} (h : Spatial f) : MemLp f 2 := by
  obtain ⟨F,hF,e⟩ := h
  have he := hF.1 (fun _ => 0)
  simp_rw [show F.value (fun _ => 0) = fun x => (f x : ℂ) by funext x; rw [e]] at he
  simpa [Function.comp_def] using! Complex.reCLM.comp_memLp' he

theorem split_two {f : Configuration 2 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ x : Space, ∫ y : Space, f ![x,y] := by
  have hp := (volume_preserving_finTwoArrow Space).symm
  rw [← hp.integral_comp' f]
  have hi := (hp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr h
  rw [Measure.volume_eq_prod] at hi ⊢
  exact integral_prod _ hi

theorem split_four {f : Configuration 4 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ q : Configuration 2, f ![p 0,q 0,p 1,q 1] := by
  let e : Perm := Equiv.swap 1 2
  have hp := (configurationReindex_preserving e).comp (configurationJoin_preserving 2 2)
  rw [← hp.integral_comp ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding) f]
  have hi := (hp.integrable_comp_emb ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding)).mpr h
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationReindex e (configurationJoin 2 2 (p,q)) =
    ![p 0,q 0,p 1,q 1] by funext i; fin_cases i <;> rfl)

theorem separate (f g : Space → ℝ) :
    (∫ x : Configuration 2, f (x 0) * g (x 1)) = (∫ x, f x) * ∫ y, g y :=
  ((volume_preserving_finTwoArrow Space).integral_comp' (fun p => f p.1 * g p.2)).trans
    (integral_prod_mul f g)

theorem pair_product_integral {A B R : Blocks} (h : Merge A B R) :
    (∫ x, geminal A x * geminal B x) =
      (4 * Real.pi / D)^2 * (traceSum R S : ℝ) := by
  have hi : Integrable (fun x => geminal A x * geminal B x) :=
    (geminal_spatial A).mem.integrable_mul (geminal_spatial B).mem
  rw [split_two hi, sq, mul_assoc, ← diagonal R, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  exact contract_pair h hx hx

def productTerm (A B : Blocks) (x : Configuration 4) :=
  pairFn A (x 0) (x 1) * pairFn B (x 2) (x 3)

theorem term_mem (A B : Blocks) : MemLp (productTerm A B) 2 :=
  ((geminal_spatial A).tensor (geminal_spatial B)).mem

end RealLiAnionIntegrals
end
end AtomicIonization.Unconditional
