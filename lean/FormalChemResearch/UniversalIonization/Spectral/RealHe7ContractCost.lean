module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Channels
public import FormalChemResearch.UniversalIonization.Spectral.RealHeTempleMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

def Good (φ : Wave) : Prop := IsHeGroundSpatialSinglet φ ∧
  heProjectedOccupancy φ < 19/400 ∧ heCrossProjectedR2 φ < 41/500 ∧ heOneElectronR2 φ < 13/10

theorem contraction_lower (φ : Wave) (f : Orb) (r : OrbH) (hr : v1 r = Rφ φ f) :
    9/10 * Cnorm 2 φ f ≤ h1Z 2 r - E 2 2 * ‖v1 r‖^2 := by
  have hp := Q₀Z_sq (by norm_num : (0:ℝ) < 2) (v1 r)
  rw [hyd1s_two] at hp
  rw [Cnorm, ← hr, Nat.cast_ofNat]
  linarith only [hp, orb_gap r, sq_nonneg ‖Q₀Z 2 (v1 r)‖,
    mul_le_mul_of_nonneg_right real_he_22_upper (sq_nonneg ‖v1 r‖), sq_nonneg ‖v1 r‖]

private theorem cost_young (a b : Orb) :
    2 * (⟪a,b⟫_ℂ).re ≤ 9/10 * ‖b‖^2 + 10/9 * ‖a‖^2 := by
  have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a b)
  nlinarith only [h, sq_nonneg (10 * ‖a‖ - 9 * ‖b‖)]

theorem contract_cost (φ : Wave) (_h : Good φ) (f r : OrbH) (g : Orb)
    (hr : v1 r = Rφ φ (v1 f)) :
    2 * (Cpair 2 φ g (v1 f)).re ≤ h1Z 2 r - E 2 2 * ‖v1 r‖^2 + 10/9 * Cnorm 2 φ g := by
  have h := contraction_lower φ _ r hr
  rw [Cnorm] at h
  rw [Cpair, Complex.add_re, Complex.div_ofNat_re, Cnorm]
  linarith only [h, cost_young (Rφ φ g) (Rφ φ (v1 f)),
    cost_young (Q₀Z (2:ℕ) (Rφ φ g)) (Q₀Z (2:ℕ) (Rφ φ (v1 f)))]

namespace HeWeight

open OAI.Coulomb (fiberContract fiberContract_memLp tensorPair_memLp integral_tensorPair
  inner_toLp_complex norm_toLp_sq_complex)

def weighted (w : Space → ℝ) (φ : Wave) : Wave := fun x z => (w x : ℂ) * φ x z

theorem weighted_sq (w : Space → ℝ) (φ : Wave) (p : P) :
    ‖waveFn (weighted w φ) p‖^2 = w p.1 ^ 2 * ‖waveFn φ p‖^2 := by
  simp only [waveFn,weighted,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem weighted_column (w : Space → ℝ) (φ : Wave) (x : Space) :
    columnZ 2 (weighted w φ) x = (w x : ℂ) * columnZ 2 φ x := by
  simp only [columnZ,fiberContract,waveFn,weighted,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem weighted_residual (w : Space → ℝ) (φ : Wave) :
    residualZ 2 (weighted w φ) = weighted w (residualZ 2 φ) := by
  funext x y
  rw [residualZ,weighted_column]
  simp [weighted,residualZ,mul_assoc,mul_sub]

theorem residual_pythagoras {φ : Wave} (hf : MemLp (waveFn φ) 2) :
    waveMass (residualZ 2 φ) = waveMass φ - ∫ x, ‖columnZ 2 φ x‖^2 := by
  let a := columnZ 2 φ
  let v := fun p : P => a p.1 * hyd1s 2 p.2
  have ha : MemLp a 2 := columnZ_mem 2 hf
  have hv : MemLp v 2 := tensorPair_memLp ha (Lp.memLp _)
  have he : ⟪hv.toLp v,hf.toLp (waveFn φ)⟫_ℂ = ↑(∫ x, ‖a x‖^2) := by
    rw [inner_toLp_complex]
    refine (integral_tensorPair ha (Lp.memLp (hyd1s 2)) hf).trans ?_
    change (∫ x, star (a x) * a x) = _
    rw [← inner_toLp_complex ha ha,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,norm_toLp_sq_complex ha]
  have hm : (∫ p, ‖v p‖^2) = ∫ x, ‖a x‖^2 := by
    simp only [v,norm_mul,mul_pow]
    rw [Measure.volume_eq_prod,integral_prod_mul (fun x => ‖a x‖^2) (fun x => ‖hyd1s 2 x‖^2),
      ← lp_norm_sq,hyd1s_norm_sq (by norm_num),mul_one]
  change (∫ p, ‖(waveFn φ-v) p‖^2) = (∫ p, ‖waveFn φ p‖^2) - (∫ x, ‖a x‖^2)
  rw [← norm_toLp_sq_complex (hf.sub hv), MemLp.toLp_sub hf hv, norm_sub_sq (𝕜 := ℂ),
    inner_re_symm,he,norm_toLp_sq_complex hf,norm_toLp_sq_complex hv,hm]
  change (∫ p, ‖waveFn φ p‖^2) - 2 * (∫ x, ‖a x‖^2) + (∫ x, ‖a x‖^2) = _
  ring

theorem residual_ae {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    ∀ᵐ p : P, residualZ 2 φ p.1 p.2 = heQ1s φ p.2 p.1 := by
  have hs := (he_ground_spatial_iff.mp h).1
  have he : ∀ᵐ x, hyd1s 2 x = he1sOrbital x := by
    rw [hyd1s_two]
    exact he1sOrbital_mem.coeFn_toLp
  have ha : ∀ᵐ p : P, hyd1s 2 p.2 = he1sOrbital p.2 :=
    Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [ha] with p hp
  unfold residualZ columnZ fiberContract heQ1s heProj1s
  rw [hp,hs p.1 p.2]
  congr 2
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  exact congrArg (_ * ·) (hs _ _)

theorem residual_radius {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    heOneElectronR2 (residualZ 2 φ) = heCrossProjectedR2 φ := by
  exact integral_congr_ae ((residual_ae h).mono fun _ hp => by simp only [hp])

theorem radial_mem {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    MemLp (waveFn (weighted norm φ)) 2 :=
  weight_mem h.mem (show Continuous (fun p : P => ‖p.1‖) by fun_prop) h.radius_integrable

theorem residual_wt {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    wtPair (residualZ 2 φ) := by
  have hm := residualZ_mem 2 (radial_mem h)
  rw [weighted_residual] at hm
  have hi := hm.norm.integrable_sq
  simp only [weighted_sq] at hi
  exact hi

theorem column_radius {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    (∫ x, ‖x‖^2 * ‖columnZ 2 φ x‖^2) = m₀ φ := by
  have he := residual_pythagoras (radial_mem h)
  rw [weighted_residual] at he
  simp only [waveMass,weighted_sq,weighted_column,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at he
  rw [m₀,← residual_radius h]
  change heOneElectronR2 (residualZ 2 φ) = heOneElectronR2 φ -
    (∫ x, ‖x‖^2 * ‖columnZ 2 φ x‖^2) at he
  linarith only [he]

end HeWeight

end
end AtomicIonization.Unconditional
