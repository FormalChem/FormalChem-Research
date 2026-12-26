module

public import Batteries.Tactic.OpenPrivate
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36RawPoissonBridge
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJOperatorNumericCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJPeriodicUniquenessBridge
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJSineBarrier
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard0
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard2
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard3
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard4
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard5
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard6

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness
open LJMod36Spectral (Node finiteNodes)
open LJMod36PoissonDeriv (aStar ℓ)
open LJEwaldConstants (CposVal CnegVal a_star_pos a_star_ge_98_100)
open LJMod36Operators LJMod36RawPoissonBridge LJPeriodicUniquenessBridge LJBoxCerts
open LJSineBarrier hiding radius
open scoped Topology

namespace FinalUnconditionalTheorem

attribute [local irreducible] JR_exact JH_exact f_LJ fhat_LJ Solves

open LJMod36AtomicCert

theorem ell_pos : 0 < ℓ := LJEwaldConstants.ell_pos

section Slacks

variable {H : OperatorData} {z : Blocks}

theorem origin_slacks (h : Certified H z)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i))
    {s : ℝ} (hs : s ∈ Ioc 0 (1/25)) :
    0 < JR_exact CposVal CnegVal z s ∧ 0 ≤ JH_exact CposVal CnegVal z s := by
  have hj := correction_hermite_nodes h 0
  rw [show radius (fNode 0) = 1 by
    change ((1 : ℤ) : ℝ) = 1
    norm_num] at hj
  obtain ⟨hr, hh⟩ := correction_curvature h (le_refl 0)
  constructor
  · apply origin_primal_strict_pos (F := JR_fin H) hs (add_sub_cancel _ _).symm
      (CurvatureBound.restrict hr Icc_subset_Ici_self) hj.1.1 hj.1.2
    have hM : 0 ≤ tail_curv_err 0 := by
      linarith [(abs_nonneg _).trans (hr.bound 0 (mem_Ici.mpr le_rfl))]
    have hd : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    exact (mul_le_of_le_one_right hM hd).trans_lt (shard0_origin_primal H ha hb s hs)
  · have hzero : JH_exact CposVal CnegVal z 0 = 0 := by
      simpa [shellParameter, (lj_raw_zero_gap_equilibrium h.solves).1] using lj_raw_dual_slack z 0
    exact origin_slope_transfer_nonneg_right (F := JH_fin H) (δ := 1/25) (α := 44)
      (by norm_num) (fun _ _ => (add_sub_cancel _ _).symm) hzero hj.2.2
      (CurvatureBound.restrict hh Icc_subset_Ici_self)
      ((JH_exact_continuous _ _ (finiteRef H)).mono Icc_subset_Ici_self)
      (fun t ht => ⟨(JH_differentiable _ _ (finiteRef H) ht.1).hasDerivAt,
        shard0_origin_dual_slope H ha hb t ht⟩)
      (by linarith [lj_mod36_curvature_envelopes_certified.1]) s ⟨hs.1.le, hs.2⟩

theorem finite_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i))
    {s : ℝ} (hs : s ∈ Icc (1/25) (29/2)) :
    ∃ i : Fin 10, s ≠ finiteNodes i →
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
      tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s := by
  rcases le_total s 2 with h | h
  · exact shard1_half_cells H ha hb s ⟨hs.1, h⟩
  rcases le_total s 4 with h' | h'
  · exact shard2_half_cells H ha hb s ⟨h, h'⟩
  rcases le_total s 7 with h | h
  · exact shard3_half_cells H ha hb s ⟨h', h⟩
  rcases le_total s 9 with h' | h'
  · exact shard4_half_cells H ha hb s ⟨h, h'⟩
  rcases le_total s 12 with h | h
  · exact shard5_half_cells H ha hb s ⟨h', h⟩
  exact shard6_half_cells H ha hb s ⟨h, hs.2⟩

theorem cell_pos {J F R : ℝ → ℝ} {m s M : ℝ}
    (he : J s = F s + R s) (hc : CurvatureBound R (Ici (min m s)) M)
    (hj : R m = 0 ∧ deriv R m = 0) (hne : s ≠ m) (hf : M * (s-m)^2 < F s) :
    0 < J s := by
  have hu : CurvatureBound R (uIcc m s) M := CurvatureBound.restrict hc Icc_subset_Ici_self
  simpa only [add_sub_cancel] using
    deleted_jet_strict_pos (J := J) (F := F) (v := s - m)
      (by simpa only [add_sub_cancel] using he) (by simpa only [add_sub_cancel] using hu)
      hj.1 hj.2 (sub_ne_zero.mpr hne) (by simpa only [add_sub_cancel] using hf)

theorem finite_slacks (h : Certified H z)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i))
    {s : ℝ} (hs : s ∈ Icc (1/25) (29/2)) (hne : ∀ n : Node, s ≠ radius n) :
    0 < JR_exact CposVal CnegVal z s ∧ 0 < JH_exact CposVal CnegVal z s := by
  obtain ⟨i, hi⟩ := finite_cells H ha hb hs
  have hm : radius (fNode i) = finiteNodes i := by simp [radius, fNode]
  have hn := hne (fNode i)
  have hj := correction_hermite_nodes h i
  have hp := radius_pos (fNode i)
  rw [hm] at hn hj hp
  have hc := correction_curvature h (le_min hp.le ((by norm_num : (0:ℝ) ≤ 1/25).trans hs.1))
  exact ⟨cell_pos (F := JR_fin H) (add_sub_cancel _ _).symm hc.1 hj.1 hn (hi hn).1,
    cell_pos (F := JH_fin H) (add_sub_cancel _ _).symm hc.2 hj.2 hn (hi hn).2⟩

theorem tail_slacks (h : Certified H z) {s : ℝ} (hs : 29/2 ≤ s)
    (hne : ∀ n : Node, s ≠ radius n) :
    0 < JR_exact CposVal CnegVal z s ∧ 0 < JH_exact CposVal CnegVal z s := by
  have transfer (m : ℕ) (hm : 0 < m) (hr : (m : ℤ) % 36 ∈ mod36Residues)
      {S : Set ℝ} {B M : ℝ} (hp : B * (s - m)^2 ≤ sineProduct s)
      (hu : uIcc (m : ℝ) s ⊆ S) (hb : M < C_abs * B)
      (hc : CurvatureBound (remainderR CposVal CnegVal z) S M ∧
        CurvatureBound (remainderH CposVal CnegVal z) S M) :
      0 < JR_exact CposVal CnegVal z s ∧ 0 < JH_exact CposVal CnegVal z s := by
    let n : Node := ⟨m, by exact_mod_cast hm, hr⟩
    have hn := hne n
    have hj := remainder_hermite_nodes h.solves n
    rw [show radius n = m by simp [radius, n]] at hn hj
    have hC : 0 < C_abs := by norm_num [C_abs]
    exact ⟨unbounded_tail_strict_pos hC (add_sub_cancel _ _).symm (CurvatureBound.restrict hc.1 hu)
        hj.1.1 hj.1.2 hn hp hb,
      unbounded_tail_strict_pos hC (add_sub_cancel _ _).symm (CurvatureBound.restrict hc.2 hu)
        hj.2.1 hj.2.2 hn hp hb⟩
  rcases lt_or_ge s 23 with ht | ht
  · obtain ⟨m, _, hr, hm, _, hp, _, hu⟩ := sineProduct_middle_lower ⟨hs, ht⟩
    have hm' : (0 : ℝ) < m := by linarith
    exact transfer m (by exact_mod_cast hm') hr hp (hu.trans Icc_subset_Ici_self)
      strict_tail_margins.1 (first_remainder_curvature h)
  · obtain ⟨m, hm, hr, hp, _, hu, _⟩ := sineProduct_far_lower ht
    exact transfer m (by omega) hr hp hu strict_tail_margins.2 (last_remainder_curvature h)

/-- At nodes both slacks vanish. Off the nodes the primal inequality is strict. -/
theorem slacks (h : Certified H z)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i))
    {s : ℝ} (hs : 0 < s) :
    0 ≤ JR_exact CposVal CnegVal z s ∧ 0 ≤ JH_exact CposVal CnegVal z s ∧
      ((∀ n : Node, s ≠ radius n) → 0 < JR_exact CposVal CnegVal z s) := by
  by_cases hn : ∃ n : Node, s = radius n
  · obtain ⟨n, rfl⟩ := hn
    exact ⟨(exact_primal_hermite_nodes h.solves n).1.ge,
      (exact_dual_hermite_nodes h.solves n).1.ge, fun he => (he n rfl).elim⟩
  push Not at hn
  suffices 0 < JR_exact CposVal CnegVal z s ∧ 0 ≤ JH_exact CposVal CnegVal z s from
    ⟨this.1.le, this.2, fun _ => this.1⟩
  rcases le_total s (1/25) with hor | hor
  · exact origin_slacks h ha hb ⟨hs, hor⟩
  have hp := (le_total s (29/2)).elim
    (fun hf => finite_slacks h ha hb ⟨hor, hf⟩ hn) (fun ht => tail_slacks h ht hn)
  exact ⟨hp.1, hp.2.le⟩

end Slacks

theorem shell_pos {u : Point2} (hu : u ≠ 0) : 0 < shellParameter u :=
  mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hu) _)

/-- A single solution supplies both the Fourier inequalities and the equilibrium value. -/
theorem lj2d_unconditional_strict_certificate :
    ∃ z : Blocks,
      Solves CposVal CnegVal z ∧
      Integrable (fhat_LJ CposVal CnegVal z) ∧
      (∀ ξ : Point2, 0 ≤ fhat_LJ CposVal CnegVal z ξ) ∧
      (∀ u : Point2, f_LJ CposVal CnegVal z u =
        ∫ ξ : Point2, fhat_LJ CposVal CnegVal z ξ * Real.cos (2 * Real.pi * inner ℝ u ξ)) ∧
      (∀ x : Point2, x ≠ 0 → f_LJ CposVal CnegVal z (ℓ⁻¹ • x) ≤ ljPotential ‖x‖) ∧
      (∀ x : Point2, x ≠ 0 → (∀ n : Node, ‖x‖ ^ 2 ≠ (n.val : ℝ) * aStar ^ 2) →
        f_LJ CposVal CnegVal z (ℓ⁻¹ • x) < ljPotential ‖x‖) ∧
      (-(1 / 2 : ℝ) * f_LJ CposVal CnegVal z 0 = e_tri Z_A2_6 Z_A2_12) := by
  obtain ⟨z, h, _⟩ := schur_solution LJOperatorNumericCert.operatorCertHypotheses
  obtain ⟨hzero, hgap⟩ := lj_raw_zero_gap_equilibrium h.solves
  have hs := @slacks _ z h LJOperatorNumericCert.a1Box_mem LJOperatorNumericCert.a2Box_mem
  have hw (s : ℝ) : 0 < shellWeight s := Real.exp_pos _
  have hr (x : Point2) (hx : x ≠ 0) :
      f_LJ CposVal CnegVal z (ℓ⁻¹ • x) ≤ ljPotential ‖x‖ ∧
      ((∀ n : Node, ‖x‖ ^ 2 ≠ (n.val : ℝ) * aStar ^ 2) →
        f_LJ CposVal CnegVal z (ℓ⁻¹ • x) < ljPotential ‖x‖) := by
    have hu := smul_ne_zero (inv_ne_zero ell_pos.ne') hx
    obtain ⟨hm, _, hstrict⟩ := hs (shell_pos hu)
    have he := lj_raw_primal_slack z hu
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ell_pos).le, ← mul_assoc,
      mul_inv_cancel₀ ell_pos.ne', one_mul] at he
    rw [he] at hm hstrict
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (hw _)), fun hn => ?_⟩
    apply sub_pos.mp
    refine pos_of_mul_pos_right (hstrict ?_) (hw _).le
    intro n hen
    rw [shellParameter_rescaled (a := aStar) (ℓ := ℓ) a_star_pos rfl] at hen
    exact hn n ((div_eq_iff (pow_ne_zero 2 (show 0 < aStar from a_star_pos).ne')).mp hen)
  refine ⟨z, h.solves, fhat_LJ_integrable _ _ _, ?_, f_LJ_cosine_inversion _ _ _,
    fun x hx => (hr x hx).1, fun x hx => (hr x hx).2, hgap⟩
  intro ξ
  by_cases hξ : ξ = 0
  · exact hξ.symm ▸ hzero.ge
  have hh := (hs (shell_pos hξ)).2.1
  rw [lj_raw_dual_slack] at hh
  exact nonneg_of_mul_nonneg_right hh (hw _)

theorem rescale_minorant {g : Point2 → ℝ}
    (h : ∀ x ≠ 0, g (ℓ⁻¹ • x) ≤ ljPotential ‖x‖) :
    ∀ u ≠ 0, g u ≤ ljPotential (ℓ * ‖u‖) := by
  intro u hu
  simpa only [inv_smul_smul₀ ell_pos.ne', norm_smul, Real.norm_of_nonneg ell_pos.le] using
    h (ℓ • u) (smul_ne_zero ell_pos.ne' hu)

/-- The universal finite lower bound is attained in the limit by triangular clusters. -/
theorem lj2d_unconditional_exact_crystallization :
    (∀ {N : ℕ} (X : Fin N → Point2), 1 ≤ N → Function.Injective X →
      e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X / (N : ℝ)) ∧
    Tendsto
      (fun N : ℕ => sInf {e : ℝ | ∃ X : Fin N → Point2, Function.Injective X ∧
        e = ljEnergy X / (N : ℝ)})
      atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) := by
  obtain ⟨z, _, hint, hpos, hinv, hm, _, hgap⟩ := lj2d_unconditional_strict_certificate
  have lower {N : ℕ} (X : Fin N → Point2) (hN : 1 ≤ N) (hX : Function.Injective X) :
      e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X / N := by
    rw [← hgap]
    exact bochner_lj_lower_bound_rescaled hN X (fun _ _ hij => hX.ne hij)
      ℓ ell_pos _ _ hint hpos hinv (rescale_minorant hm)
  let energies (N : ℕ) := {e : ℝ | ∃ X : Fin N → Point2, Function.Injective X ∧
    e = ljEnergy X / (N : ℝ)}
  have bounds (N : ℕ) (hN : 1 ≤ N) :
      e_tri Z_A2_6 Z_A2_12 ≤ sInf (energies N) ∧
      sInf (energies N) ≤ ljEnergy (a2Cluster aStar N) / N := by
    have hl : e_tri Z_A2_6 Z_A2_12 ∈ lowerBounds (energies N) := by
      rintro _ ⟨X, hX, rfl⟩
      exact lower X hN hX
    have hb : BddBelow (energies N) := ⟨_, hl⟩
    have hx : Function.Injective (a2Cluster aStar N) :=
      fun i j he => not_ne_iff.mp fun hne => a2Cluster_collisionFree a_star_pos N i j hne he
    have hu : ljEnergy (a2Cluster aStar N) / N ∈ energies N := ⟨_, hx, rfl⟩
    have hn : (energies N).Nonempty := ⟨_, hu⟩
    exact ⟨le_csInf hn hl, csInf_le hb hu⟩
  refine ⟨@lower, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds a2Cluster_energy_tendsto ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN using (bounds N hN).1
  · filter_upwards [eventually_ge_atTop 1] with N hN using (bounds N hN).2

/-- Equality of the periodic energy forces every pair onto a permitted shell. -/
theorem lj2d_unconditional_periodic_global_uniqueness {M : ℕ} (C : PeriodicConfiguration M)
    (hE : C.energy = e_tri Z_A2_6 Z_A2_12) :
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set aStar := by
  have hM : 0 < M := by
    by_contra! h
    have h0 : M = 0 := by omega
    subst M
    have he : C.energy = 0 := by simp [PeriodicConfiguration.energy, motifEnergy]
    linarith [e_tri_lt_neg_thirteen_fourths]
  obtain ⟨z, _, hint, hpos, hinv, hm, hs, hgap⟩ := lj2d_unconditional_strict_certificate
  refine lj2d_periodic_uniqueness_of_strict_certificate ℓ rfl _ _ hint hpos hinv hgap
    (rescale_minorant hm) ?_ a_star_ge_98_100 hM C hE
  intro u hu he
  have hex : ∃ n : Node, ‖ℓ • u‖ ^ 2 = (n.val : ℝ) * aStar ^ 2 := by
    by_contra! hoff
    have hlt := hs (ℓ • u) (smul_ne_zero ell_pos.ne' hu) hoff
    rw [inv_smul_smul₀ ell_pos.ne', norm_smul, Real.norm_of_nonneg ell_pos.le] at hlt
    exact hlt.ne he
  obtain ⟨n, hn⟩ := hex
  have hr := shellParameter_rescaled (a := aStar) (ℓ := ℓ) a_star_pos rfl (ℓ • u)
  rw [inv_smul_smul₀ ell_pos.ne', hn, mul_div_cancel_right₀ _
    (pow_ne_zero 2 (show 0 < aStar from a_star_pos).ne')] at hr
  have hnpos := n.property.1
  refine ⟨n.val.toNat, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hnpos.le]
    exact n.property.2
  · rw [hr, ← Int.cast_natCast, Int.toNat_of_nonneg hnpos.le]

end FinalUnconditionalTheorem

end
