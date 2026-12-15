import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.PairGeometry
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.DiffuseSeed
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.BindingNuclearSum

namespace W4Ionization.RealHamiltonian

open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology

attribute [local irreducible] fermionGraph fermionGraphValue graphComponent

private noncomputable def cap {N : ℕ} (n : ℕ) (i j : Fin N) (x : Configuration N) : ℝ :=
  min 2 ((bindingApprox n (x i) + bindingApprox n (x j)) / ‖x i - x j‖)

private theorem cap_nonneg {N : ℕ} (n : ℕ) (i j : Fin N) (x : Configuration N) :
    0 ≤ cap n i j x :=
  le_min (by norm_num) (div_nonneg (add_nonneg (bindingApprox_pos ..).le
    (bindingApprox_pos ..).le) (norm_nonneg _))

private theorem cap_integrable {N : ℕ} (n : ℕ) (i j : Fin N) {f : Configuration N → ℂ}
    (hf : MemLp f 2) : Integrable (fun x => cap n i j x * ‖f x‖ ^ 2) := by
  apply hf.norm.integrable_sq.bdd_mul (c := 2)
  · apply Measurable.aestronglyMeasurable
    exact measurable_const.min ((((bindingApprox_continuous n).comp (continuous_apply i)).measurable.add
      (((bindingApprox_continuous n).comp (continuous_apply j)).measurable)).div
      (((continuous_apply i).sub (continuous_apply j)).norm.measurable))
  · exact .of_forall fun x => (Real.norm_of_nonneg (cap_nonneg n i j x)).le.trans (min_le_left ..)

private theorem limit_integrable {N : ℕ} (i j : Fin N) {f : Configuration N → ℂ}
    (hf : MemLp f 2) : Integrable (fun x => pairWeight (x i) (x j) * ‖f x‖ ^ 2) := by
  apply hf.norm.integrable_sq.bdd_mul (c := 2)
  · apply Measurable.aestronglyMeasurable
    exact measurable_const.min ((((continuous_apply i).norm.add (continuous_apply j).norm).measurable).div
      (((continuous_apply i).sub (continuous_apply j)).norm.measurable))
  · refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ pairWeight (x i) (x j) from le_min (by norm_num)
      (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))]
    exact min_le_left ..

private theorem cap_integral_tendsto {N : ℕ} (i j : Fin N) {f : Configuration N → ℂ}
    (hf : MemLp f 2) : Tendsto (fun n => ∫ x, cap n i j x * ‖f x‖ ^ 2) atTop
      (𝓝 (∫ x, pairWeight (x i) (x j) * ‖f x‖ ^ 2)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => 2 * ‖f x‖ ^ 2)
  · exact fun n => (cap_integrable n i j hf).aestronglyMeasurable
  · exact hf.norm.integrable_sq.const_mul _
  · intro n
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (cap_nonneg ..) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)
  · refine .of_forall fun x => ?_
    exact ((tendsto_const_nhds (x := (2 : ℝ))).min (((bindingApprox_tendsto (x i)).add
      (bindingApprox_tendsto (x j))).div_const ‖x i - x j‖)).mul tendsto_const_nhds

private theorem cap_le_pair {N : ℕ} (n : ℕ) (i j : Fin N) {f : Configuration N → ℂ}
    (hf : MemLp f 2) (hp : Integrable (fun x => ‖f x‖ ^ 2 / ‖x i-x j‖)) :
    (∫ x, cap n i j x * ‖f x‖ ^ 2) ≤
      (∫ x, bindingApprox n (x i) * (‖f x‖ ^ 2 / ‖x i-x j‖)) +
      (∫ x, bindingApprox n (x j) * (‖f x‖ ^ 2 / ‖x j-x i‖)) := by
  have hrev (x : Configuration N) : ‖x j - x i‖ = ‖x i - x j‖ := norm_sub_rev ..
  simp_rw [hrev]
  rw [← integral_add (bindingApprox_integrable n i hp) (bindingApprox_integrable n j hp)]
  apply integral_mono (cap_integrable n i j hf)
    ((bindingApprox_integrable n i hp).add (bindingApprox_integrable n j hp))
  intro x
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg ‖f x‖)).trans_eq
    (by dsimp only [Pi.add_apply]; ring)

private noncomputable def weightSum {N : ℕ} (F : fermionGraph N)
    (w : Fin N → Fin N → Configuration N → ℝ) : ℝ :=
  ∑ s, ∑ i, ∑ j, if i ≠ j then ∫ x, w i j x * ‖graphComponent s none F x‖ ^ 2 else 0

private theorem cap_sum_le {N : ℕ} (F : fermionGraph N) (n : ℕ) :
    weightSum F (cap n) ≤ 2 * bindingPairSum F n := by
  classical
  let A (s : Spins N) (i j : Fin N) :=
    if i ≠ j then ∫ x, bindingApprox n (x i) * (‖graphComponent s none F x‖ ^ 2 / ‖x i-x j‖) else 0
  let B (s : Spins N) (i j : Fin N) :=
    if i ≠ j then ∫ x, cap n i j x * ‖graphComponent s none F x‖ ^ 2 else 0
  have h (s : Spins N) (i j : Fin N) : B s i j ≤ A s i j + A s j i := by
    by_cases hij : i ≠ j
    · simpa only [B, A, ite_eq_left hij, ite_eq_left hij.symm] using
        cap_le_pair n i j (Lp.memLp _) (graph_pair_integrable F s i j hij)
    · have e := not_ne_iff.mp hij
      subst j
      simp [A,B]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun s _ => sum_pair_bound (A s) (B s) (h s))
  rw [← Finset.mul_sum] at hh
  apply hh.trans_eq
  congr 1
  unfold bindingPairSum weightedPairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [A]
  split_ifs <;> simp

private theorem weightSum_le {N : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) (F : fermionGraph (N+1))
    (hn : ‖fermionGraphValue (N+1) F‖ ^ 2 = 1)
    (hF : formEnergy Z (graphFormVector F) = energy Z (N+1)) :
    weightSum F (fun i j x => pairWeight (x i) (x j)) ≤ 2 * Z * ((N+1 : ℕ) : ℝ) := by
  have hlim : Tendsto (fun n => weightSum F (cap n)) atTop
      (𝓝 (weightSum F (fun i j x => pairWeight (x i) (x j)))) := by
    unfold weightSum
    refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => ?_
    by_cases hij : i ≠ j
    · simpa only [ite_eq_left hij] using cap_integral_tendsto i j (Lp.memLp (graphComponent s none F))
    · simp only [ite_eq_right hij, tendsto_const_nhds]
  have hright := (bindingNuclearSum_tendsto F).const_mul (2*Z)
  rw [hn, mul_one] at hright
  apply le_of_tendsto_of_tendsto hlim hright
  refine .of_forall fun n => ?_
  have h := quantum_ground_binding_regularized hZ F hn hF
    (quantum_energy_antitone hZ (Nat.le_succ N))
    (R := (n:ℝ)+1) (ε := ((n:ℝ)+1)⁻¹) (by positivity) (by positivity)
  change bindingPairSum F n ≤ Z * bindingNuclearSum F n at h
  exact (cap_sum_le F n).trans (by linarith only [h])

private theorem ae_strict_weight {N : ℕ} (hN : 3 ≤ N) :
    ∀ᵐ x : Configuration N,
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then (1 : ℝ) else 0) <
        ∑ i, ∑ j, if i ≠ j then pairWeight (x i) (x j) else 0 := by
  have hd : ∀ᵐ x : Configuration N, Function.Injective x := by
    have h : ∀ i j : Fin N, ∀ᵐ x : Configuration N, i ≠ j → x i ≠ x j := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · exact (configuration_pair_ne i j hij).mono fun _ hx _ => hx
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
    exact fun i j he => by_contra fun hne => hx i j hne he
  filter_upwards [hd, ae_all_iff.mpr (configuration_nuclear_ne (N := N))] with x hx hz
  obtain ⟨a,b,hab,hs⟩ := exists_pairWeight_gt_one hN x hx hz
  have lower (i j : Fin N) : (if i ≠ j then (1 : ℝ) else 0) ≤
      (if i ≠ j then pairWeight (x i) (x j) else 0) := by
    split_ifs with h
    · exact pairWeight_ge_one (hx.ne h)
    · rfl
  apply Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum (fun j _ => lower i j))
  refine ⟨a, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => lower a j) ?_⟩
  exact ⟨b, Finset.mem_univ _, by simpa only [ite_eq_left hab] using hs⟩

set_option maxHeartbeats 600000 in
private theorem weightSum_strict {N : ℕ} (hN : 3 ≤ N+1) (F : fermionGraph (N+1))
    (hn : ‖fermionGraphValue (N+1) F‖ ^ 2 = 1) :
    ((N+1 : ℕ) : ℝ) * N < weightSum F (fun i j x => pairWeight (x i) (x j)) := by
  classical
  let T := Configuration (N+1)
  let w (x : T) := ∑ i, ∑ j, if i ≠ j then pairWeight (x i) (x j) else 0
  let c := ((N+1 : ℕ) : ℝ) * N
  have hstrict : ∀ᵐ x : T, c < w x := by
    simpa only [c, w, sum_excluding_const, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using ae_strict_weight hN
  let ρ (s : Spins (N+1)) (x : T) := ‖graphComponent s none F x‖ ^ 2
  have hρ s : Integrable (ρ s) := (Lp.memLp (graphComponent s none F)).norm.integrable_sq
  have hi s (i j : Fin (N+1)) : Integrable (fun x : T =>
      if i ≠ j then pairWeight (x i) (x j) * ρ s x else 0) := by
    split_ifs
    · exact limit_integrable i j (Lp.memLp _)
    · exact integrable_const_iff.mpr (Or.inl rfl)
  have hwfun s : (fun x : T => w x * ρ s x) = fun x => ∑ i, ∑ j,
      if i ≠ j then pairWeight (x i) (x j) * ρ s x else 0 := by
    funext x
    simp only [w, Finset.sum_mul, ite_mul, zero_mul]
  have hwi s : Integrable (fun x => w x * ρ s x) := hwfun s ▸
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi s i j))
  have he : weightSum F (fun i j x => pairWeight (x i) (x j)) = ∑ s, ∫ x, w x * ρ s x := by
    unfold weightSum
    apply Finset.sum_congr rfl
    intro s _
    rw [hwfun s, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi s i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi s i j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · simp only [ite_eq_left hij]
      rfl
    · simp only [ite_eq_right hij, integral_zero]
  have mass : (∑ s, ∫ x, ρ s x) = 1 := (graph_mass_integral F).trans hn
  have order s : (fun x => c * ρ s x) ≤ᵐ[volume] (fun x => w x * ρ s x) :=
    hstrict.mono fun x h => mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
  have some_mass : ∃ s, (∫ x, ρ s x) ≠ 0 := by
    by_contra! h
    simp [h] at mass
  obtain ⟨s, hs⟩ := some_mass
  have hlt : (∫ x, c * ρ s x) < ∫ x, w x * ρ s x := by
    apply lt_of_le_of_ne (integral_mono_ae ((hρ s).const_mul c) (hwi s) (order s))
    intro h
    have eq := (integral_eq_iff_of_ae_le ((hρ s).const_mul c) (hwi s) (order s)).mp h
    apply hs
    calc
      _ = ∫ _x : T, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [eq, hstrict] with x hx hw
        exact (mul_eq_mul_right_iff.mp hx).resolve_left hw.ne
      _ = _ := integral_zero _ _
  rw [he]
  have hsum := Finset.sum_lt_sum (s := Finset.univ)
    (fun t _ => integral_mono_ae ((hρ t).const_mul c) (hwi t) (order t))
    ⟨s, Finset.mem_univ s, hlt⟩
  simpa only [integral_const_mul, ← Finset.mul_sum, mass, mul_one, c] using hsum

theorem ground_particle_lt {N : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) (hN : 3 ≤ N+1)
    (F : fermionGraph (N+1)) (hn : ‖fermionGraphValue (N+1) F‖ ^ 2 = 1)
    (hF : formEnergy Z (graphFormVector F) = energy Z (N+1)) :
    ((N+1 : ℕ) : ℝ) < 2*Z+1 := by
  have h := (weightSum_strict hN F hn).trans_le (weightSum_le hZ F hn hF)
  push_cast at h ⊢
  nlinarith only [h, Nat.cast_nonneg (α := ℝ) N]

end W4Ionization.RealHamiltonian
