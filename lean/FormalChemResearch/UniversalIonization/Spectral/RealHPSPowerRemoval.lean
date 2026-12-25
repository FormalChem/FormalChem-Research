module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSPowerMultiplier

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff

noncomputable section
variable {N : ℕ}

set_option maxHeartbeats 1000000
attribute [-simp] graphComponent_apply
attribute [local irreducible] graphComponent graphFormVector FermionMultiplier.apply
  coulombFormOperator fermionGraph weakGraph fermionGraphValue energy formEnergy

private theorem weight_sum_integral (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    {f : Configuration N → ℝ} (hf : Integrable f) :
    (∫ x, (hpsTotalMultiplier N k hε).value x * f x) =
      ∑ i : Fin N, ∫ x, hpsWeight k ε (x i) * f x := by
  obtain ⟨C,hC⟩ := hpsWeight_bounded k hε
  simp only [hpsTotal_value, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => weighted_integrable hf
    (((hpsRoot_smooth k hε).continuous.pow 2).comp (continuous_apply i)) (fun x => hC (x i))

private theorem pairing_diff (k : ℕ) {ε : ℝ} (hε : 0 < ε) (u : fermionGraph N)
    (σ : Spins N) (i : Fin N) (a : Fin 3) :
    let P := hpsTotalMultiplier N k hε
    let p := hpsMultiplier k hε i
    let v := graphComponent σ (some (i,a)) u
    (⟪graphComponent σ (some (i,a)) (P.apply u), v⟫_ℂ).re -
      (∫ x, P.value x * ‖v x‖ ^ 2) =
    (⟪(p.apply (p.apply (u.val σ))).val (some (i,a)), v⟫_ℂ).re -
      ∫ x, hpsWeight k ε (x i) * ‖v x‖ ^ 2 := by
  intro P p v
  let A := graphComponent σ (some (i,a)) (P.apply u)
  let B := (p.apply (p.apply (u.val σ))).val (some (i,a))
  let w (x : Configuration N) := P.value x - hpsWeight k ε (x i)
  have he : ((A - B : Lp ℂ 2 (volume : Measure (Configuration N))) : Configuration N → ℂ)
      =ᵐ[volume] fun x => (w x : ℂ) * v x := by
    filter_upwards [Lp.coeFn_sub A B, P.apply_gradient u σ i a,
      p.apply_gradient (p.apply (u.val σ)) (i,a), p.apply_gradient (u.val σ) (i,a),
      p.apply_value (u.val σ)] with x h hA hB hg hv
    rw [h, Pi.sub_apply]
    dsimp only [A,B,v,w]
    rw [hA, hB, hg, hv, graphComponent_apply, graphComponent_apply,
      show lineDeriv ℝ P.value x (direction i a) =
        2 * p.value x * lineDeriv ℝ p.value x (direction i a) from
        hpsTotal_derivative k hε x i a]
    change _ = ((P.value x - p.value x ^ 2 : ℝ) : ℂ) * _
    simp only [sectorDirections, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  have hv : Integrable (fun x => ‖v x‖ ^ 2) := (Lp.memLp _).norm.integrable_sq
  obtain ⟨C,hC⟩ := P.bound
  obtain ⟨D,hD⟩ := hpsWeight_bounded k hε
  have h₁ := weighted_integrable hv P.regular.continuous (C := C)
    (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have h₂ : Integrable (fun x => hpsWeight k ε (x i) * ‖v x‖ ^ 2) :=
    weighted_integrable hv (((hpsRoot_smooth k hε).continuous.pow 2).comp (continuous_apply i))
      (fun x => hD (x i))
  have hh := l2_real_weight_pairing w v (A-B) he
  simp only [w, sub_mul, inner_sub_left, Complex.sub_re, integral_sub h₁ h₂] at hh
  dsimp only [A,B] at hh
  linarith only [hh]

private theorem kinetic_diff (k : ℕ) {ε : ℝ} (hε : 0 < ε) (u : fermionGraph N) :
    let P := hpsTotalMultiplier N k hε
    1/2 * (graphKineticPair (P.apply u) u - weightedKinetic u P.value) =
      ∑ i, ((∑ σ, hpsKinetic (hpsMultiplier k hε i) i (u.val σ)) -
        1/2 * weightedGradient u (fun x => hpsWeight k ε (x i)) i) := by
  intro P
  rw [graphKineticPair, Finset.sum_comm, weightedKinetic, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedGradient, hpsKinetic, ← Finset.mul_sum, ← mul_sub,
    ← Finset.sum_sub_distrib, graphComponent_apply]
  have h := pairing_diff k hε u
  simp only [graphComponent_apply] at h
  simp only [P, h]

private theorem core_lower {n : ℕ} {Z e : ℝ} (hZ : 0 ≤ Z) (he : e ≤ energy Z n)
    (u : fermionGraph (n+1)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (i : Fin (n+1)) :
    let w := fun x : Configuration (n+1) => hpsWeight k ε (x i)
    e * weightedMass u w ≤ weightedCoreDensity Z u i w := by
  intro w
  obtain ⟨C,hC⟩ := hpsWeight_bounded k hε
  refine (mul_le_mul_of_nonneg_right he (weightedMass_nonneg u (w := w)
    (fun x => sq_nonneg _))).trans ?_
  exact weighted_core_coordinate u hZ i (hpsWeight k ε)
    ((hpsRoot_smooth k hε).continuous.pow 2) (fun y => sq_nonneg _) hC

private theorem coordinate_lower {n : ℕ} {Z e : ℝ} (hZ : 0 ≤ Z) (he : e ≤ energy Z n)
    (F : fermionGraph (n+1)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (i : Fin (n+1)) :
    let w := fun x : Configuration (n+1) => hpsWeight k ε (x i)
    let u := cutState F k
    weightedPairs u i w - Z * weightedNuclear u i w -
      7521/3200 * weightedMass u (fun x => hpsReg (49/20) ε (x i)) ≤
    weightedFullDensity Z u w + ((∑ σ, hpsKinetic (hpsMultiplier k hε i) i (u.val σ)) -
      1/2 * weightedGradient u w i) - e * weightedMass u w := by
  intro w u
  obtain ⟨C,hC⟩ := hpsWeight_bounded k hε
  rw [weightedFullDensity_delete Z u i w
    (((hpsRoot_smooth k hε).continuous.pow 2).comp (continuous_apply i)) (fun x => hC (x i))]
  have hk := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hpsKinetic_hardy F k hε σ i
  rw [← Finset.mul_sum] at hk
  change -(7521/3200) * weightedMass u (fun x => hpsReg (49/20) ε (x i)) ≤ _ at hk
  have hc : e * weightedMass u w ≤ weightedCoreDensity Z u i w := core_lower hZ he u k hε i
  linarith only [hk,hc]

theorem hps_regularized_removal {n : ℕ} {Z e : ℝ} {F : fermionGraph (n+1)}
    (hZ : 0 ≤ Z) (hF : WeakEigen Z e F) (he : e ≤ energy Z n)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let w := fun (i : Fin (n+1)) (x : Configuration (n+1)) => hpsWeight k ε (x i)
    let u := cutState F k
    (∑ i, weightedPairs u i (w i)) ≤ Z * (∑ i, weightedNuclear u i (w i)) +
      7521/3200 * (∑ i, weightedMass u (fun x => hpsReg (49/20) ε (x i))) +
      commutatorError k (hpsTotalMultiplier (n+1) k hε) F := by
  intro w u
  let P := hpsTotalMultiplier (n+1) k hε
  have hm : weightedMass u P.value = ∑ i, weightedMass u (w i) := by
    unfold weightedMass
    simp only [P, w, weight_sum_integral k hε (graph_sq_integrable u _)]
    exact Finset.sum_comm
  have hd : weightedFullDensity Z u P.value = ∑ i, weightedFullDensity Z u (w i) := by
    unfold weightedFullDensity
    simp only [P, w, weight_sum_integral k hε
      ((graphFormVector_sobolev u).quantumEnergyDensity_integrable Z _)]
    exact Finset.sum_comm
  have hr := weighted_commutator hF k P
  rw [FermionMultiplier.form_weighted_packed, hm, hd, kinetic_diff] at hr
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    coordinate_lower hZ he F k hε i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hl hr
  dsimp only [w,u,P] at *
  linarith only [hl,hr]

private theorem hpsWeight_tendsto {k : ℕ} (i : Fin N) {f : Configuration N → ℝ}
    (hf : Integrable f) (hs : ∀ᵐ x, x ∉ hpsBox N k → f x = 0) :
    Tendsto (fun ε => ∫ x, hpsWeight k ε (x i) * f x) (𝓝[>] 0)
      (𝓝 (∫ x, ‖x i‖ ^ (89/20 : ℝ) * f x)) := by
  apply (hpsReg_tendsto (p := 89/20) (by norm_num) i hf hs).congr'
  refine Eventually.of_forall fun ε => integral_congr_ae ?_
  filter_upwards [hs] with x hx
  by_cases h : x ∈ hpsBox N k
  · rw [hpsWeight_eq k ε ((mem_hpsBox k x).mp h i)]
  · simp [hx h]

def hpsFlux (k : ℕ) (i : Fin N) (a : Fin 3) (ε : ℝ) (x : Configuration N) : ℝ :=
  let χ := (truncationMultiplier N k).value
  let dc := lineDeriv ℝ χ x (direction i a)
  (∑ j, hpsReg (89/20) ε (x j)) * dc ^ 2 +
    χ x * (89/20 * hpsReg (49/20) ε (x i) * x i a) * dc

def hpsCutError (F : fermionGraph N) (k : ℕ) : ℝ :=
  1/2 * ∑ σ, ∑ i, ∑ a, ∫ x, hpsFlux k i a 0 x * ‖graphComponent σ none F x‖ ^ 2

theorem hpsFlux_continuous (k : ℕ) (i : Fin N) (a : Fin 3) :
    Continuous (fun z : ℝ × Configuration N => hpsFlux k i a z.1 z.2) := by
  have hχ := (truncationMultiplier N k).regular.continuous.comp
    (continuous_snd (X := ℝ))
  have hd := ((truncationMultiplier N k).toSmoothMultiplier.derivative_continuous (i,a)).comp
    (continuous_snd (X := ℝ))
  have hw (p : ℝ) (hp : 0 ≤ p) (j : Fin N) :
      Continuous (fun z : ℝ × Configuration N => hpsReg p z.1 (z.2 j)) :=
    (hpsReg_continuous hp).comp (f := fun z : ℝ × Configuration N => (z.1,z.2 j)) (by fun_prop)
  have hx : Continuous (fun z : ℝ × Configuration N => z.2 i a) := by fun_prop
  exact ((continuous_finsetSum _ fun j _ => hw (89/20) (by norm_num) j).mul (hd.pow 2)).add
    ((hχ.mul ((continuous_const.mul (hw (49/20) (by norm_num) i)).mul hx)).mul hd)

private theorem outside_zero (k : ℕ) (i : Fin N) (a : Fin 3) (x : Configuration N)
    (h : x ∉ hpsBox N k) :
    lineDeriv ℝ (truncationMultiplier N k).value x (direction i a) = 0 := by
  rw [mem_hpsBox] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact truncation_gradient_zero k x j i a hj

theorem hpsFlux_support (k : ℕ) (i : Fin N) (a : Fin 3) (ε : ℝ) (x : Configuration N)
    (hx : hpsFlux k i a ε x ≠ 0) :
    truncationRadius k < ‖x‖ ∧ ‖x‖ ≤ 2 * truncationRadius k := by
  constructor
  · by_contra! h
    exact hx (by simp [hpsFlux, truncation_derivative_zero k x i a ((norm_le_pi_norm x i).trans h)])
  · by_contra! h
    have hh : x ∉ hpsBox N k := by simpa [hpsBox] using h
    exact hx (by simp [hpsFlux, outside_zero k i a x hh])

private theorem hps_commutator_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (i : Fin N) (a : Fin 3) (x : Configuration N) :
    commutatorWeight k (hpsTotalMultiplier N k hε) i a x = hpsFlux k i a ε x := by
  by_cases h : x ∈ hpsBox N k
  · have hx := (mem_hpsBox k x).mp h
    simp only [commutatorWeight, hpsTotal_value, hpsWeight_eq k ε (hx _),
      hpsTotal_derivative_eq k hε x i a (hx i), hpsFlux]
  · simp [commutatorWeight, outside_zero k i a x h, hpsFlux]

private theorem hpsFlux_tendsto (F : fermionGraph N) (k : ℕ) (σ : Spins N)
    (i : Fin N) (a : Fin 3) :
    Tendsto (fun ε => ∫ x, hpsFlux k i a ε x * ‖graphComponent σ none F x‖ ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x, hpsFlux k i a 0 x * ‖graphComponent σ none F x‖ ^ 2)) :=
  hps_dominated (k := k) (graph_sq_integrable _ _) _ (hpsFlux_continuous k i a)
    (Eventually.of_forall fun x hx ε => by simp [hpsFlux, outside_zero k i a x hx])

private theorem pair_tendsto (F : fermionGraph N) (k : ℕ) :
    Tendsto (fun ε => ∑ i, weightedPairs (cutState F k) i (fun x => hpsWeight k ε (x i)))
      (𝓝[>] 0) (𝓝 (hpsPairAt (89/20) (cutState F k))) := by
  rw [hpsPairAt_sum (by norm_num : (0:ℝ) ≤ 89/20)]
  unfold weightedPairs
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ =>
    tendsto_finsetSum _ fun j _ => hpsWeight_tendsto (k := k) i
      (hps_pair_density_integrable _ _ _ _) ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])

private theorem nuclear_tendsto (F : fermionGraph N) (k : ℕ) :
    Tendsto (fun ε => ∑ i, weightedNuclear (cutState F k) i (fun x => hpsWeight k ε (x i)))
      (𝓝[>] 0) (𝓝 (hpsMomentAt (69/20) (cutState F k))) := by
  rw [hpsMomentAt_sum (by norm_num : (0:ℝ) ≤ 69/20)]
  unfold weightedNuclear weightedMass
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ => ?_
  have h := hpsWeight_tendsto (k := k) i (graph_nuclear_integrable (cutState F k) σ i)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])
  convert h using 2
  apply integral_congr_ae
  filter_upwards [configuration_ae_nonsingular N] with x hx
  rw [show (69/20 : ℝ) = 89/20 - 1 by norm_num, Real.rpow_sub_one (norm_ne_zero_iff.mpr (hx.1 i))]
  ring

private theorem correction_tendsto (F : fermionGraph N) (k : ℕ) :
    Tendsto (fun ε => ∑ i : Fin N, weightedMass (cutState F k)
      (fun x => hpsReg (49/20) ε (x i))) (𝓝[>] 0) (𝓝 (hpsMomentAt (49/20) (cutState F k))) := by
  rw [hpsMomentAt_sum (by norm_num : (0:ℝ) ≤ 49/20)]
  unfold weightedMass
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun σ _ =>
    hpsReg_tendsto (k := k) (by norm_num) i (graph_sq_integrable _ _)
      ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])

/-- Fixed-radius removal. No normalization is imposed on F or on the cut vector. -/
theorem hps_power_removal_variational {Z e : ℝ} {F : fermionGraph N} (hZ : 0 ≤ Z)
    (hF : WeakEigen Z e F) (he : e ≤ energy Z (N-1)) (k : ℕ) :
    let u := cutState F k
    hpsPairAt (89/20) u ≤ Z * hpsMomentAt (69/20) u +
      7521/3200 * hpsMomentAt (49/20) u + hpsCutError F k := by
  cases N with
  | zero =>
    simp [hpsPairAt, hpsMomentAt, weightedMass, hpsPair, hpsMoment, hpsCutError]
  | succ n =>
    have hc : Tendsto (fun ε => 1/2 * ∑ σ, ∑ i, ∑ a,
        ∫ x, hpsFlux k i a ε x * ‖graphComponent σ none F x‖ ^ 2)
        (𝓝[>] 0) (𝓝 (hpsCutError F k)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun i _ =>
        tendsto_finsetSum _ fun a _ => hpsFlux_tendsto F k σ i a)
    refine le_of_tendsto_of_tendsto (pair_tendsto F k)
      (((nuclear_tendsto F k).const_mul Z).add ((correction_tendsto F k).const_mul
        (7521/3200)) |>.add hc) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hr := hps_regularized_removal hZ hF he k (show 0 < ε from hε)
    simpa only [commutatorError, hps_commutator_eq] using hr

theorem hps_power_removal {Z : ℕ} {e : ℝ} {F : fermionGraph N}
    (hF : WeakEigen Z e F) (he : e ≤ RealHamiltonian.E Z (N-1)) (k : ℕ) :
    let u := cutState F k
    hpsPairAt (89/20) u ≤ Z * hpsMomentAt (69/20) u +
      7521/3200 * hpsMomentAt (49/20) u + hpsCutError F k := by
  rw [RealHamiltonian.E_eq_variational] at he
  exact hps_power_removal_variational (Nat.cast_nonneg Z) hF he k

end
end AtomicIonization.Unconditional
