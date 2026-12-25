module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Shell
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7DistanceIntegral

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

open HeShell
open AtomicIonization.SecondPeriod.SlaterTrials

namespace HeShell

def twoFn (x : Space) : ℂ :=
  ((Real.sqrt (1/Real.pi) * (1-‖x‖) * Real.exp (-‖x‖) : ℝ) : ℂ)

private theorem sm (j : ℕ) : Integrable (fun x : Space => ‖x‖^j * Real.exp (-2*‖x‖)) :=
  Integrable.of_integral_ne_zero ((space_moment j (by norm_num : (0:ℝ) < 2)).trans_ne (by positivity))

theorem twoFn_sq (x : Space) : ‖twoFn x‖^2 =
    1/Real.pi * (1-‖x‖)^2 * Real.exp (-2*‖x‖) := by
  rw [twoFn,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    sq (Real.exp _),← Real.exp_add]
  ring_nf

theorem twoFn_mass : (∫ x, ‖twoFn x‖^2) = 1 := by
  have hp (x : Space) : ‖twoFn x‖^2 = (1/Real.pi) *
      (‖x‖^0*Real.exp (-2*‖x‖) - 2*(‖x‖^1*Real.exp (-2*‖x‖)) + ‖x‖^2*Real.exp (-2*‖x‖)) := by
    rw [twoFn_sq]
    ring
  simp_rw [hp]
  rw [integral_const_mul,integral_add ((sm 0).sub' ((sm 1).const_mul 2)) (sm 2),
    integral_sub (sm 0) ((sm 1).const_mul 2),integral_const_mul]
  simp_rw [space_moment _ (by norm_num : (0:ℝ) < 2)]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem twoFn_mem : MemLp twoFn 2 :=
  (memLp_two_iff_integrable_sq_norm (show Continuous twoFn by unfold twoFn; fun_prop).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (twoFn_mass.trans_ne one_ne_zero))

def twoS : Orb := twoFn_mem.toLp _
theorem twoS_ae : (twoS : Space → ℂ) =ᵐ[volume] twoFn := twoFn_mem.coeFn_toLp

open HydrogenAngular

theorem s_wave (x : Space) : wave sLab x = wave sLab 0 := by
  have h : (solid sLab).IsHomogeneous 0 := (solid_spec sLab).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  unfold wave
  rw [h]
  simp [HydrogenAngular.value]

theorem twoS_phase : ∃ z : ℂ, ‖z‖^2 = 1 ∧ basisOrb 2 (sIdx 2 (by decide)) = z • twoS := by
  let z := -(Real.sqrt (2^3) : ℂ) * HydrogenRadial.scale 2 0 * 3 * wave sLab 0 /
    (Real.sqrt (1/Real.pi) : ℂ)
  have hz : scaledHydrogenOrbital 2 2 sLab =ᵐ[volume] fun x => z * twoFn x := by
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have hp : (Real.sqrt (1/Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hr (r : ℝ) : hydrogenRadial 2 sLab.1 (2*r) =
        HydrogenRadial.scale 2 0 * (2*r * (3*r-3) * Real.exp (-r)) := by
      norm_num [hydrogenRadial,sLab,HydrogenRadial.raw,HydrogenRadial.poly,HydrogenRadial.rate]
      ring_nf
      simp
    unfold scaledHydrogenOrbital hydrogenOrbital HydrogenAngular.orbital
    dsimp only
    rw [s_wave,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hr,twoFn,Complex.real_smul]
    unfold z
    push_cast
    field_simp
    ring
  have he : basisOrb 2 (sIdx 2 (by decide)) = z • twoS := by
    apply Lp.ext
    refine (basis_ae _).trans (hz.trans ?_)
    filter_upwards [twoS_ae,Lp.coeFn_smul z twoS] with x ha hb
    rw [hb,Pi.smul_apply,smul_eq_mul,ha]
  refine ⟨z,?_,he⟩
  have h := basis_norm (sIdx 2 (by decide))
  rwa [he,norm_smul,mul_pow,twoS,OAI.Coulomb.norm_toLp_sq_complex,twoFn_mass,mul_one] at h

end HeShell

def arr (b : Bool) : PairL := put b e0 twoS

namespace HeShell
open DistanceIntegral

theorem arr_ae (b : Bool) :
    ∀ᵐ p : P, arr b (axes b p) = he1sOrbital p.1 * twoFn p.2 := by
  filter_upwards [(axes_mp b).quasiMeasurePreserving.ae (tens_ae b e0 twoS),
    Measure.quasiMeasurePreserving_fst.ae he1sOrbital_mem.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae twoS_ae] with p h he hs
  refine h.trans ?_
  rw [ContinuousLinearEquiv.symm_apply_apply,hs]
  exact congrArg (· * twoFn p.2) he

theorem sep_axes (b : Bool) (p : P) : sep (axes b p) = ‖p.1-p.2‖ := by
  cases b
  · exact norm_sub_rev _ _
  · rfl

def term (i j : ℕ) (a b : ℚ) (p : P) : ℝ :=
  radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖

private theorem term_int (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (term i j a b) :=
  integrable_space_distance i j (by exact_mod_cast ha) (by exact_mod_cast hb)

private theorem term_val (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p, term i j a b p) = (4*Real.pi)^2 * (entry i j a b : ℝ) :=
  exact_entry _ _ ha hb

theorem arr_direct (b : Bool) : distMom 1 (arr b) = 1007/324 := by
  have h4 : (0:ℚ) < 4 := by decide
  have h2 : (0:ℚ) < 2 := by decide
  rw [distMom,← (axes_mp b).integral_comp (axes b).toHomeomorph.measurableEmbedding]
  calc
    _ = ∫ p, (8/Real.pi^2) * (term 0 0 4 2 p - 2 * term 0 1 4 2 p + term 0 2 4 2 p) := by
      apply integral_congr_ae
      filter_upwards [arr_ae b] with p hp
      rw [hp,sep_axes,norm_mul,mul_pow,twoFn_sq]
      have he : ‖he1sOrbital p.1‖^2 = 8/Real.pi * Real.exp (-4*‖p.1‖) := by
        have hh := hydFn_sq (by norm_num : (0:ℝ) < 2) p.1
        norm_num [hydFn,he1sOrbital] at hh ⊢
        exact hh
      rw [he]
      norm_num [term,radialPrimitive]
      ring
    _ = _ := by
      have hi i := term_int 0 i h4 h2
      rw [integral_const_mul,integral_add ((hi 0).sub' ((hi 1).const_mul 2)) (hi 2),
        integral_sub (hi 0) ((hi 1).const_mul 2),integral_const_mul]
      simp_rw [term_val _ _ h4 h2]
      have h : 128 * ((entry 0 0 4 2:ℝ) - 2 * entry 0 1 4 2 + entry 0 2 4 2) = 1007/324 := by
        have h' := congrArg (Rat.cast : ℚ → ℝ) direct_2s
        push_cast at h'
        exact h'
      rw [← h]
      field_simp
      ring

private theorem product_entry (p : P) :
    (‖p.1-p.2‖ : ℂ) * star (he1sOrbital p.1 * twoFn p.2) *
        (he1sOrbital p.2 * twoFn p.1) =
      ((8/Real.pi^2 * (term 0 0 3 3 p - term 1 0 3 3 p -
        term 0 1 3 3 p + term 1 1 3 3 p) : ℝ) : ℂ) := by
  have ht (x : Space) :
      (Real.sqrt (8/Real.pi) * Real.exp (-2*‖x‖)) *
      (Real.sqrt (1/Real.pi) * (1-‖x‖) * Real.exp (-‖x‖)) =
      (Real.sqrt (8/Real.pi) * Real.sqrt (1/Real.pi)) * (1-‖x‖) * Real.exp (-3*‖x‖) := by
    rw [show -3*‖x‖ = -2*‖x‖ + -‖x‖ by ring, Real.exp_add]
    ring
  simp only [he1sOrbital,twoFn,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  let f := fun x : Space => Real.sqrt (8/Real.pi) * Real.exp (-2*‖x‖)
  let g := fun x : Space => Real.sqrt (1/Real.pi) * (1-‖x‖) * Real.exp (-‖x‖)
  rw [show ‖p.1-p.2‖ * (f p.1*g p.2) * (f p.2*g p.1) =
        ‖p.1-p.2‖ * ((f p.1*g p.1)*(f p.2*g p.2)) by ring]
  unfold f g
  rw [ht,ht]
  have hs : (Real.sqrt (8/Real.pi) * Real.sqrt (1/Real.pi))^2 = 8/Real.pi^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [← hs]
  generalize Real.sqrt (8/Real.pi) * Real.sqrt (1/Real.pi) = c
  norm_num [term,radialPrimitive]
  ring

theorem arr_exchange : distPair (arr true) (arr false) = -(448/19683 : ℂ) := by
  have h3 : (0:ℚ) < 3 := by decide
  rw [distPair,← (axes_mp true).integral_comp (axes true).toHomeomorph.measurableEmbedding]
  calc
    _ = ∫ p, ((8/Real.pi^2 * (term 0 0 3 3 p - term 1 0 3 3 p -
        term 0 1 3 3 p + term 1 1 3 3 p) : ℝ) : ℂ) := by
      apply integral_congr_ae
      have hm : MeasurePreserving (Prod.swap : P → P) := Measure.measurePreserving_swap
      filter_upwards [arr_ae true,hm.quasiMeasurePreserving.ae (arr_ae false)] with p hp hq
      have he : arr false (axes true p) = he1sOrbital p.2 * twoFn p.1 := hq
      rw [hp,he,sep_axes]
      exact product_entry p
    _ = _ := by
      have hi i j := term_int i j h3 h3
      rw [integral_complex_ofReal,integral_const_mul,
        integral_add (((hi 0 0).sub' (hi 1 0)).sub' (hi 0 1)) (hi 1 1),
        integral_sub ((hi 0 0).sub' (hi 1 0)) (hi 0 1),integral_sub (hi 0 0) (hi 1 0)]
      simp_rw [term_val _ _ h3 h3]
      have h : 128 * ((entry 0 0 3 3:ℝ) - entry 1 0 3 3 - entry 0 1 3 3 +
          entry 1 1 3 3) = -(448/19683) := by
        have h' := congrArg (Rat.cast : ℚ → ℝ) exchange_2s
        push_cast at h'
        exact h'
      rw [show -(448/19683:ℂ) = Complex.ofReal (-(448/19683:ℝ)) by norm_num,← h]
      apply congrArg Complex.ofReal
      field_simp
      ring

end HeShell

theorem distance_entries : distMom 1 (arr true) = 1007/324 ∧
    distPair (arr true) (arr false) = -(448/19683 : ℂ) :=
  ⟨arr_direct true,arr_exchange⟩

end
end AtomicIonization.Unconditional
