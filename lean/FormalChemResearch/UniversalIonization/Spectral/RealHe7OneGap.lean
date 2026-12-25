module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7One
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenGap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

namespace OrbGap
open HydrogenAngular

def ground : Label := ⟨0, 0⟩

private theorem ground_wave (x : Space) : wave ground x = wave ground 0 := by
  have h : (solid ground).IsHomogeneous 0 := (solid_spec ground).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  unfold wave
  rw [h]
  simp [HydrogenAngular.value]

/-- The angular basis construction does not fix a complex phase. -/
theorem ground_phase {Z : ℝ} (hZ : 0 < Z) :
    ∃ z : ℂ, ‖z‖ ^ 2 = 1 ∧ scaledHydrogenOrbital Z 1 ground =ᵐ[volume]
      fun x => z * hydFn Z x := by
  let z := (Real.sqrt (Z ^ 3) : ℂ) * HydrogenRadial.scale 1 0 * wave ground 0 /
    (Real.sqrt (Z ^ 3 / Real.pi) : ℂ)
  have hz : scaledHydrogenOrbital Z 1 ground =ᵐ[volume] fun x => z * hydFn Z x := by
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have hp : (Real.sqrt (Z ^ 3 / Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold scaledHydrogenOrbital hydrogenOrbital HydrogenAngular.orbital
    dsimp only
    rw [ground_wave]
    have hr (r : ℝ) : hydrogenRadial 1 ground.1 r =
        HydrogenRadial.scale 1 0 * (r * Real.exp (-r)) := by
      norm_num [hydrogenRadial, ground, HydrogenRadial.raw, HydrogenRadial.poly,
        HydrogenRadial.rate]
    rw [hr, norm_smul, Real.norm_of_nonneg hZ.le,
      hydFn, neg_mul, Complex.real_smul]
    unfold z
    push_cast
    have hz0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
    field_simp
  refine ⟨z, ?_, hz⟩
  have h := scaledHydrogenOrbital_mass hZ
    (show ground.1 < 1 by decide)
  rw [← h]
  symm
  calc
    _ = ∫ x, ‖z‖ ^ 2 * ‖hydFn Z x‖ ^ 2 :=
      integral_congr_ae (hz.mono fun x hx => by simp only [hx, norm_mul, mul_pow])
    _ = _ := by rw [integral_const_mul, hydFn_mass hZ, mul_one]

theorem one_gap {Z : ℝ} (hZ : 0 < Z) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(Z^2/8) * (∫ x, ‖f x‖ ^ 2) ≤ hydrogenQuadratic Z f +
      3*Z^2/8 * ‖∫ x, star (hydFn Z x) * f x‖ ^ 2 := by
  have h := hydrogen_projected_gap_scaled hZ 1 hf hc
  have hb : below 1 = {ground} := by
    have hi : ground ∈ below 1 := (mem_below ground 1).mpr (by decide)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (below 1).card = 1 by rw [card_below]; norm_num)
    rw [ha] at hi ⊢
    rw [Finset.mem_singleton.mp hi]
  obtain ⟨z, hz, he⟩ := ground_phase hZ
  have hi : (∫ x, conj (scaledHydrogenOrbital Z 1 ground x) * f x) =
      star z * ∫ x, star (hydFn Z x) * f x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx, mul_assoc]
  rw [Finset.Icc_self, Finset.sum_singleton, hb, Finset.sum_singleton, hi, norm_mul,
    mul_pow, norm_star, hz, one_mul] at h
  norm_num [hydrogenEnergy] at h ⊢
  linarith


end OrbGap

theorem orb_deriv_ae {f : OrbH} {g : Space → ℂ} (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) (i : Fin 3) :
    (f.val (some i) : Space → ℂ) =ᵐ[volume] fun x => lineDeriv ℝ g x (spaceDirections i) := by
  have hd : IsWeakDerivative (spaceDirections i) g (fun x => fderiv ℝ g x (spaceDirections i)) :=
    fun _ h k => smooth_weak_gradient hs hc h k _
  exact ((((mem_weakGraph _ _).mp f.property i).congr_ae hv (EventuallyEq.refl _ _)).unique
    hd (Lp.memLp _) ((smooth_derivative_continuous hs _).memLp_of_hasCompactSupport
      (compact_derivative hc _))).trans
    (Eventually.of_forall fun x => (hs.differentiable (by simp) x).lineDeriv_eq_fderiv.symm)

theorem orb_grad_smooth {f : OrbH} {g : Space → ℂ} (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hv : (v1 f : Space → ℂ) =ᵐ[volume] g) :
    gradSq f = ∑ i, ∫ x, ‖lineDeriv ℝ g x (spaceDirections i)‖ ^ 2 := by
  unfold gradSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp_norm_sq]
  exact integral_congr_ae ((orb_deriv_ae hs hc hv i).mono fun x hx => by simp only [hx])

theorem orb_inner (f g : Orb) : ⟪f,g⟫_ℂ = ∫ x, star (f x) * g x := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem orb_gap_Z {Z : ℝ} (hZ : 0 < Z) (f : OrbH) :
    -(Z^2/8) * ‖v1 f‖^2 ≤ h1Z Z f + 3*Z^2/8 * ‖⟪hyd1s Z,v1 f⟫_ℂ‖^2 := by
  obtain ⟨u,hu,h⟩ := orb_smooth_dense f
  have hv : Tendsto (fun n => v1 (u n)) atTop (𝓝 (v1 f)) :=
    ((weakGraphValue spaceDirections).continuous.tendsto _).comp hu
  have ha := (tendsto_const_nhds (x := hyd1s Z)).inner (𝕜 := ℂ) hv
  refine le_of_tendsto_of_tendsto ((hv.norm.pow 2).const_mul (-(Z^2/8)))
    (((continuous_h1Z Z).tendsto f |>.comp hu).add ((ha.norm.pow 2).const_mul (3*Z^2/8)))
    (Eventually.of_forall fun n => ?_)
  obtain ⟨g,hs,hc,he⟩ := h n
  have hm : ‖v1 (u n)‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [lp_norm_sq]
    exact integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hn : nuc1 (v1 (u n)) = ∫ x, ‖g x‖ ^ 2 / ‖x‖ :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hi : ⟪hyd1s Z, v1 (u n)⟫_ℂ = ∫ x, star (hydFn Z x) * g x := by
    rw [orb_inner]
    apply integral_congr_ae
    filter_upwards [he, hyd1s_ae hZ] with x hx hy
    rw [hx,hy]
  change -(Z^2/8) * ‖v1 (u n)‖^2 ≤ h1Z Z (u n) + 3*Z^2/8 * ‖⟪hyd1s Z,v1 (u n)⟫_ℂ‖^2
  rw [hm,hi,h1Z,hn,orb_grad_smooth hs hc he,div_eq_inv_mul _ (2:ℝ)]
  simpa only [one_div, hydrogenQuadratic] using OrbGap.one_gap hZ hs hc

theorem orb_gap (f : OrbH) :
    -(1/2 : ℝ) * ‖v1 f‖^2 ≤ h1Z 2 f + 3/2 * ‖⟪e0,v1 f⟫_ℂ‖^2 := by
  have h := orb_gap_Z (by norm_num : (0:ℝ) < 2) f
  rw [hyd1s_two] at h
  norm_num at h ⊢
  exact h

theorem orb_gap_three (f : OrbH) :
    -(9/8 : ℝ) * ‖v1 f‖^2 ≤ h1Z 3 f + 27/8 * ‖⟪hyd1s 3,v1 f⟫_ℂ‖^2 := by
  have h := orb_gap_Z (by norm_num : (0:ℝ) < 3) f
  norm_num at h ⊢
  exact h

theorem orb_grad_zero {f : OrbH} (h : gradSq f = 0) : f = 0 := by
  obtain ⟨hi,hb⟩ := linear_hardy_bound (ContinuousLinearMap.id ℝ Space) spaceDirections
    (fun _ => rfl) (Lp.memLp (v1 f)) (fun i => Lp.memLp (f.val (some i)))
    ((mem_weakGraph _ _).mp f.property)
  simp only [← lp_norm_sq, ContinuousLinearMap.id_apply] at hi hb
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => by positivity)) hi).mp
    (le_antisymm (hb.trans_eq h) (integral_nonneg fun _ => by positivity))
  apply weakGraphValue_injective spaceDirections
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hz, Measure.ae_ne (volume : Measure Space) 0,
    Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx hn h0
  change ‖v1 f x‖ ^ 2 / (4 * ‖x‖ ^ 2) = 0 at hx
  rw [h0]
  change v1 f x = 0
  simpa [div_eq_zero_iff, hn] using hx

theorem orb_gap_nat (Z : ℕ) (hZ : 1 ≤ Z) (f : OrbH) :
    -((Z:ℝ)^2/8) * ‖v1 f‖^2 ≤ h1Z Z f +
      3*(Z:ℝ)^2/8 * ‖⟪hyd1s Z,v1 f⟫_ℂ‖^2 :=
  orb_gap_Z (by exact_mod_cast hZ) f

end
end AtomicIonization.Unconditional
