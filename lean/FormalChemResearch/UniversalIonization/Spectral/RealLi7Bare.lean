module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGap
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Contract

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace LiBare
open OAI.Coulomb (fiberContract fiberContract_memLp fiberContract_norm_sq_le
  integral_tensorPair tensorPair_memLp integrable_star_mul norm_toLp_sq_complex inner_toLp_complex)

abbrev P := Space × Space
abbrev g := hydFn 3
def contract (f : P → ℂ) := fiberContract (μ := volume) g f
def mass {A : Type} [MeasureSpace A] (f : A → ℂ) : ℝ := ∫ a, ‖f a‖ ^ 2

private theorem self_pair {A : Type} [MeasureSpace A] {f : A → ℂ} (hf : MemLp f 2) :
    (∫ x, star (f x) * f x) = (mass f : ℂ) := by
  rw [← inner_toLp_complex hf hf, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    norm_toLp_sq_complex hf]
  rfl

private theorem subtract_sq {A : Type} [MeasureSpace A] {f v : A → ℂ} (hf : MemLp f 2)
    (hv : MemLp v 2) (h : (∫ x, star (v x) * f x) = (mass v : ℂ)) :
    mass (f - v) = mass f - mass v := by
  rw [← inner_toLp_complex hv hf] at h
  unfold mass at *
  rw [← norm_toLp_sq_complex (hf.sub hv), MemLp.toLp_sub hf hv, norm_sub_sq (𝕜 := ℂ),
    inner_re_symm, h, norm_toLp_sq_complex hf, norm_toLp_sq_complex hv]
  change (∫ x, ‖f x‖ ^ 2) - 2 * (∫ x, ‖v x‖ ^ 2) + (∫ x, ‖v x‖ ^ 2) = _
  ring

private theorem tensor_mass (u v : Space → ℂ) :
    mass (fun p : P => u p.1 * v p.2) = mass u * mass v := by
  simp only [mass, norm_mul, mul_pow]
  exact integral_prod_mul (fun x => ‖u x‖ ^ 2) (fun y => ‖v y‖ ^ 2)

private theorem mass_swap (f : P → ℂ) : mass (f ∘ Prod.swap) = mass f :=
  Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p => ‖f p‖ ^ 2)

/-- Contract the complementary part in the other variable. This retains
exactly the common tensor coefficient in the sum of the two occupations. -/
private theorem two_occupations {f : P → ℂ} (hf : MemLp f 2) :
    mass (contract f) + mass (contract (f ∘ Prod.swap)) ≤ mass f +
      ‖∫ p : P, star (g p.1 * g p.2) * f p‖ ^ 2 := by
  let a := contract f
  let b := contract (f ∘ Prod.swap)
  let c := ∫ x, star (g x) * a x
  let v := fun p : P => a p.1 * g p.2
  have hg : MemLp g 2 := hydFn_mem (by norm_num : (0:ℝ) < 3)
  have hm : mass g = 1 := hydFn_mass (by norm_num : (0:ℝ) < 3)
  have ha : MemLp a 2 := fiberContract_memLp hg hf
  have hs : MemLp (f ∘ Prod.swap) 2 := hf.comp_measurePreserving Measure.measurePreserving_swap
  have hb : MemLp b 2 := fiberContract_memLp hg hs
  have hv : MemLp v 2 := tensorPair_memLp ha hg
  have hvm : mass v = mass a := (tensor_mass a g).trans (by rw [hm, mul_one])
  have hsub : mass (f - v) = mass f - mass a := by
    rw [subtract_sq hf hv, hvm]
    rw [hvm]
    exact (integral_tensorPair ha hg hf).trans (self_pair ha)
  have hc : (∫ p : P, star (g p.1 * g p.2) * f p) = c := integral_tensorPair hg hg hf
  have hc' : (∫ y, star (g y) * b y) = c := by
    change (∫ y, star (g y) * fiberContract (μ := volume) g (f ∘ Prod.swap) y) = c
    rw [← integral_tensorPair hg hg hs, ← hc]
    symm
    rw [Measure.volume_eq_prod, ← integral_prod_swap (fun p : P => star (g p.1 * g p.2) * f p)]
    simp [mul_comm]
  have hcm : mass (c • g) = ‖c‖ ^ 2 := by
    simp only [mass, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]
    rw [show (∫ x, ‖g x‖ ^ 2) = 1 from hm, mul_one]
  have hsub' : mass (b - c • g) = mass b - ‖c‖ ^ 2 := by
    rw [subtract_sq hb (hg.const_smul c), hcm]
    rw [hcm]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, integral_const_mul, hc']
    exact (Complex.conj_mul' c).trans (Complex.ofReal_pow _ _).symm
  have hv' : contract ((f - v) ∘ Prod.swap) =ᵐ[volume] b - c • g := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hs] with y hy
    have hI : Integrable (fun x => star (g x) * f (x,y)) := integrable_star_mul hg hy
    have hJ := (integrable_star_mul hg ha).mul_const (g y)
    change (∫ x, star (g x) * (f (x,y) - a x * g y)) = b y - c * g y
    simp only [mul_sub, ← mul_assoc]
    rw [integral_sub hI hJ, integral_mul_const]
    rfl
  have ht : mass (contract ((f - v) ∘ Prod.swap)) ≤ mass g * mass ((f - v) ∘ Prod.swap) :=
    fiberContract_norm_sq_le hg ((hf.sub hv).comp_measurePreserving Measure.measurePreserving_swap)
  have he : mass (contract ((f - v) ∘ Prod.swap)) = mass (b - c • g) :=
    integral_congr_ae (hv'.mono fun y hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy)
  rw [he, hsub', hm, one_mul, mass_swap, hsub] at ht
  rw [hc]
  change mass a + mass b ≤ mass f + ‖c‖ ^ 2
  linarith



def ggFn (x : Configuration 2) : ℂ := g (x 0) * g (x 1)
theorem ggFn_mass : (∫ x, ‖ggFn x‖ ^ 2) = 1 := by
  simp only [ggFn, norm_mul, mul_pow]
  let f := fun x => ‖g x‖ ^ 2
  have h := (volume_preserving_finTwoArrow Space).integral_comp' (fun p => f p.1 * f p.2)
  exact (h.trans (integral_prod_mul f f)).trans (by
    unfold f
    rw [hydFn_mass (by norm_num : (0:ℝ) < 3), one_mul])

theorem ggFn_mem : MemLp ggFn 2 volume :=
  (memLp_two_iff_integrable_sq_norm (show Continuous ggFn by
    unfold ggFn g hydFn
    fun_prop).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (ggFn_mass.trans_ne one_ne_zero))

def ggValue := ggFn_mem.toLp ggFn
theorem ggValue_eq : ggValue = hyd1sPair 3 := by
  apply Lp.ext
  have hg := hyd1s_ae (by norm_num : (0:ℝ) < 3)
  have he := (volume_preserving_finTwoArrow Space).quasiMeasurePreserving
  filter_upwards [ggFn_mem.coeFn_toLp, hyd1sPair_ae 3,
    he.ae (Measure.quasiMeasurePreserving_fst.ae hg),
    he.ae (Measure.quasiMeasurePreserving_snd.ae hg)] with x hx hy h1 h2
  change hyd1s 3 (x 0) = _ at h1
  change hyd1s 3 (x 1) = _ at h2
  exact hx.trans (by rw [hy,h1,h2]; rfl)

theorem bare_pair_spin_ae (s : Spins 2) :
    (fun x => (heSingletSpin s • ggValue) x) =ᵐ[volume]
      fun x => heSingletSpin s * ggFn x := by
  filter_upwards [Lp.coeFn_smul (heSingletSpin s) ggValue,
    ggFn_mem.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (heSingletSpin s * ·) hy)

def ggSpin : fermionSpace 2 := by
  let F : SectorHilbert 2 := WithLp.toLp 2 fun s => heSingletSpin s • ggValue
  refine ⟨F, (mem_fermionSpace_ae F).mpr ?_⟩
  intro p s
  filter_upwards [(permuteConfiguration_preserving p).quasiMeasurePreserving.ae
    (bare_pair_spin_ae (s ∘ p)), bare_pair_spin_ae s] with x hx hy
  rw [permuteConfiguration_apply] at hx
  change (heSingletSpin (s ∘ p) • ggValue) (x ∘ p) =
    _ * (heSingletSpin s • ggValue) x
  rw [hx, hy]
  rcases he_two_perms p with rfl | rfl
  · simp
  rw [heSingletSpin_swap]
  simp [heSpinSwap, ggFn, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), mul_comm]

theorem ggSpin_component (s : Spins 2) :
    ggSpin.val s = heSingletSpin s • ggValue := rfl

def coeff (F : fermionSpace 2) (s : Spins 2) : ℂ := ⟪ggValue, F.val s⟫_ℂ

theorem coeff_integral (F : fermionSpace 2) (s : Spins 2) :
    coeff F s = ∫ x, star (ggFn x) * F.val s x := by
  unfold coeff ggValue
  simpa only [Lp.toLp_coeFn] using
    OAI.Coulomb.inner_toLp_complex ggFn_mem (Lp.memLp (F.val s))

theorem coeff_swap (F : fermionSpace 2) (s : Spins 2) :
    coeff F (s ∘ heSpinSwap) = -coeff F s := by
  rw [coeff_integral, coeff_integral, ← integral_neg,
    ← (permuteConfiguration_preserving heSpinSwap).integral_comp
      (permuteConfiguration heSpinSwap).toHomeomorph.measurableEmbedding
      (fun x => star (ggFn x) * F.val (s ∘ heSpinSwap) x)]
  apply integral_congr_ae
  filter_upwards [(mem_fermionSpace_ae F.val).mp F.property heSpinSwap s] with x hx
  simp only [permuteConfiguration_apply, hx]
  simp [ggFn, heSpinSwap, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), mul_comm]

private theorem spin_line (f : Spins 2 → ℂ)
    (h : ∀ s, f (s ∘ heSpinSwap) = -f s) :
    ∃ c : ℂ, ∀ s, f s = heSingletSpin s * c := by
  have e (a b) : f (heSpin b a) = -f (heSpin a b) := by
    rw [← heSpin_swap, h]
  have z (a) : f (heSpin a a) = 0 := neg_eq_self.mp (e a a).symm
  refine ⟨(Real.sqrt 2 : ℂ) * f (heSpin 0 1), fun s => ?_⟩
  rw [heSpin_cases s]
  generalize s 0 = a
  generalize s 1 = b
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  fin_cases a <;> fin_cases b <;>
    norm_num [heSingletSpin, z, e 0 1, show ∀ i j, heSpin i j 0 = i by intros; rfl,
      show ∀ i j, heSpin i j 1 = j by intros; rfl, hn]

theorem coeff_eq (F : fermionSpace 2) (s : Spins 2) :
    coeff F s = heSingletSpin s * ⟪ggSpin, F⟫_ℂ := by
  obtain ⟨c, hc⟩ := spin_line _ (coeff_swap F)
  have h : ⟪ggSpin, F⟫_ℂ = c := by
    change ⟪ggSpin.val, F.val⟫_ℂ = c
    rw [PiLp.inner_apply]
    simp only [ggSpin_component, inner_smul_left]
    change ∑ t, conj (heSingletSpin t) * coeff F t = c
    simp only [hc, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Finset.sum_mul,
      ← Complex.ofReal_sum, heSingletSpin_mass, Complex.ofReal_one, one_mul]
  rw [h, hc]

theorem coeff_mass (F : fermionSpace 2) :
    ∑ s, ‖coeff F s‖ ^ 2 = ‖⟪ggSpin, F⟫_ℂ‖ ^ 2 := by
  simp only [coeff_eq, norm_mul, mul_pow, ← Finset.sum_mul, heSingletSpin_mass, one_mul]
theorem triplet_overlap {F : fermionGraph 2} (hF : F ∈ heTripletSpace) :
    ⟪ggSpin, fermionGraphValue 2 F⟫_ℂ = 0 := by
  have h (s : Spins 2) : coeff (fermionGraphValue 2 F) s = 0 := by
    have e := coeff_swap (fermionGraphValue 2 F) s
    change coeff (fermionGraphValue 2 (heSpinExchange F)) s = _ at e
    rw [(mem_heTripletSpace F).mp hF] at e
    exact neg_eq_self.mp e.symm
  have he := coeff_mass (fermionGraphValue 2 F)
  simpa [h] using he.symm

def particle (u : FormVector 2) (s : Spins 2) (i : Fin 2) : ℝ :=
  (1/2 : ℝ) * (∑ a, ∫ x, ‖u.gradient s i a x‖ ^ 2) -
    3 * ∫ x, ‖u.value s x‖ ^ 2 / ‖x i‖

private theorem integrate_gap {u : FormVector 2} (G : fermionGraph 2) (h : u = graphFormVector G)
    (s : Spins 2) (i : Fin 2) (e : P ≃L[ℝ] Configuration 2) (he : MeasurePreserving e (volume.prod volume) volume)
    (hi : ∀ z, e z i = z.2) (hd : ∀ a, e (0, spaceDirections a) = direction i a) :
    -(9/8 : ℝ) * mass (u.value s) ≤ particle u s i +
      27/8 * mass (contract (u.value s ∘ e)) := by
  have hu := h.symm ▸ graphFormVector_sobolev G
  let f := u.value s ∘ e
  let m := fun y : Space => ∫ x : Space, ‖f (y,x)‖ ^ 2
  let k := fun (a : Fin 3) (y : Space) => ∫ x : Space, ‖u.gradient s i a (e (y,x))‖ ^ 2
  let n := fun y : Space => ∫ x : Space, ‖f (y,x)‖ ^ 2 / ‖x‖
  have hf : MemLp f 2 (volume.prod volume) := (hu.1 s).comp_measurePreserving he
  have hm : Integrable m := hf.norm.integrable_sq.integral_prod_left
  have hK (a) : Integrable (fun p : P => ‖u.gradient s i a (e p)‖ ^ 2)
      (volume.prod volume) := ((hu.2.1 s i a).comp_measurePreserving he).norm.integrable_sq
  have hk (a) : Integrable (k a) := (hK a).integral_prod_left
  have hN : Integrable (fun p : P => ‖f p‖ ^ 2 / ‖p.2‖) (volume.prod volume) := by
    simpa only [f, Function.comp_def, hi] using he.integrable_comp_of_integrable
      (nuclear_integrable i (hu.1 s) (hu.2.1 s i) (hu.2.2.1 s i))
  have hn : Integrable n := hN.integral_prod_left
  have hc : Integrable (fun y => ‖contract f y‖ ^ 2) :=
    (fiberContract_memLp (hydFn_mem (by norm_num : (0:ℝ) < 3)) hf).norm.integrable_sq
  have hks := integrable_finsetSum Finset.univ (fun a _ => hk a)
  have hs : ∀ᵐ y : Space, -(9/8 : ℝ) * m y ≤
      (1/2 : ℝ) * (∑ a, k a y) - 3 * n y + 27/8 * ‖contract f y‖ ^ 2 := by
    let e' := (ContinuousLinearEquiv.prodComm ℝ Space Space).trans e
    have he' : MeasurePreserving e' := he.comp Measure.measurePreserving_swap
    filter_upwards [slice_block (d := sectorDirections 2) spaceDirections e' he'
      (fun a => (i,a)) hd (G.val s)] with y hy
    obtain ⟨w,hw,hg⟩ := hy
    have hv : ∀ᵐ x, v1 w x = f (y,x) := by
      unfold f
      rw [h]
      exact hw
    have hm' : ‖v1 w‖^2 = m y := by
      rw [lp_norm_sq]
      exact integral_congr_ae (hv.mono fun _ hx => by simp only [hx])
    have hn' : nuc1 (v1 w) = n y :=
      integral_congr_ae (hv.mono fun _ hx => by simp only [hx])
    have hk' (a) : ‖w.val (some a)‖^2 = k a y := by
      rw [lp_norm_sq]
      unfold k
      rw [h]
      exact integral_congr_ae ((hg a).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
    have hx : ⟪hyd1s 3,v1 w⟫_ℂ = contract f y := by
      rw [orb_inner]
      apply integral_congr_ae
      filter_upwards [hyd1s_ae (by norm_num : (0:ℝ) < 3),hv] with x h1 h2
      rw [h1,h2]
    have H := orb_gap_three w
    simp only [hm',h1Z,hn',gradSq,hk',hx] at H
    linarith only [H]
  have H := integral_mono_ae (hm.const_mul (-(9/8 : ℝ)))
    (((hks.const_mul (1/2 : ℝ)).sub (hn.const_mul 3)).add (hc.const_mul (27/8 : ℝ))) hs
  have hm' : (∫ y, m y) = mass (u.value s) := by
    exact (integral_prod _ hf.norm.integrable_sq).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.value s x‖ ^ 2))
  have hk' (a) : (∫ y, k a y) = ∫ x, ‖u.gradient s i a x‖ ^ 2 :=
    (integral_prod _ (hK a)).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.gradient s i a x‖ ^ 2))
  have hn' : (∫ y, n y) = ∫ x, ‖u.value s x‖ ^ 2 / ‖x i‖ := by
    refine (integral_prod _ hN).symm.trans ?_
    simpa only [hi, f, Function.comp_apply] using he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => ‖u.value s x‖ ^ 2 / ‖x i‖)
  rw [integral_add' ((hks.const_mul (1/2 : ℝ)).sub (hn.const_mul 3)) (hc.const_mul (27/8 : ℝ)),
    integral_sub' (hks.const_mul (1/2 : ℝ)) (hn.const_mul 3)] at H
  simp only [integral_const_mul, integral_finsetSum _ (fun a _ => hk a), hm', hk', hn'] at H
  exact H


def overlap (f : Configuration 2 → ℂ) := ∫ x, star (ggFn x) * f x

private theorem graph_sector {u : FormVector 2} (G : fermionGraph 2) (h : u = graphFormVector G)
    (s : Spins 2) :
    -(45/8 : ℝ) * mass (u.value s) - 27/8 * ‖overlap (u.value s)‖ ^ 2 ≤
      ∑ i, particle u s i := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ Space).symm
  let e' := (ContinuousLinearEquiv.prodComm ℝ Space Space).trans e
  have he : MeasurePreserving e := (volume_preserving_finTwoArrow Space).symm
  have he' : MeasurePreserving e' := he.comp Measure.measurePreserving_swap
  have hd (a) : e (0, spaceDirections a) = direction 1 a := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change _ = (direction (N := 2) 1 a 0, direction (N := 2) 1 a 1)
    simp [spaceDirections, direction]
  have hd' (a) : e' (0, spaceDirections a) = direction 0 a := by
    change e (spaceDirections a, 0) = _
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change _ = (direction (N := 2) 0 a 0, direction (N := 2) 0 a 1)
    simp [spaceDirections, direction]
  have h₁ := integrate_gap G h s 1 e he (fun _ => rfl) hd
  have h₀ := integrate_gap G h s 0 e' he' (fun _ => rfl) hd'
  have hu := h.symm ▸ graphFormVector_sobolev G
  have H := two_occupations ((hu.1 s).comp_measurePreserving he)
  have hm : mass (u.value s ∘ e) = mass (u.value s) :=
    he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.value s x‖ ^ 2)
  have hc : (∫ p : P, star (g p.1 * g p.2) * (u.value s ∘ e) p) = overlap (u.value s) :=
    he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => star (ggFn x) * u.value s x)
  rw [hm, hc] at H
  change mass (contract (u.value s ∘ e)) + mass (contract (u.value s ∘ e')) ≤ _ at H
  rw [Fin.sum_univ_two]
  linarith

def Bound (u : FormVector 2) : Prop :=
  -(45/8 : ℝ) * formMass u - 27/8 * (∑ s, ‖overlap (u.value s)‖ ^ 2) ≤ formEnergy 3 u

private theorem graph {u : FormVector 2} (G : fermionGraph 2) (h : u = graphFormVector G) : Bound u := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun s _ => graph_sector G h s
  simp only [particle, mass, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  unfold Bound
  rw [formEnergy_parts]
  apply H.trans
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact integral_nonneg fun _ => by positivity
  exact le_rfl

end LiBare

open LiBare
theorem li_pair_separator (G : fermionGraph 2) :
    -(45/8 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 -
      27/8 * ‖⟪ggSpin, fermionGraphValue 2 G⟫_ℂ‖ ^ 2 ≤
      formEnergy 3 (graphFormVector G) := by
  have h := LiBare.graph G (u := graphFormVector G) rfl
  unfold LiBare.Bound LiBare.overlap at h
  rw [← coeff_mass]
  simp only [coeff_integral]
  rw [show formMass (graphFormVector G) = ‖fermionGraphValue 2 G‖ ^ 2 by
    simp only [formMass, graphFormVector_value_eq, graph_mass_integral]] at h
  exact h

theorem li_triplet_floor {G : fermionGraph 2} (h : G ∈ heTripletSpace) :
    -(45/8 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 3 (graphFormVector G) := by
  simpa only [triplet_overlap h, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] using li_pair_separator G

end
end AtomicIonization.Unconditional
