module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Pauli

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



theorem pairMass_val (Z : ℕ) {φ : Wave} {u : H1} (hr : Represents u φ) :
    pairMass Z φ = ‖⟪hyd1sPair Z,HeSpatial.val u⟫_ℂ‖^2 := by
  rw [pairMass,L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [hr] with p hp
  simp only [hp,RCLike.inner_apply,Complex.star_def,mul_comm]

theorem eta_overlap (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ)
    {η : TriH} (hr : remOrth Z u η) :
    ‖v3 (occ Z 2 η)‖^2 ≤ (1 - pairMass Z φ) * ‖v3 η‖^2 := by
  let g := doubleOrb Z η
  let k := HeSpatial.val u
  let e := hyd1sPair Z
  let w := e - ⟪k,e⟫_ℂ • k
  have he : ‖e‖^2 = 1 := hyd1sPair_norm_sq Z hZ
  have hk : ‖k‖^2 = 1 := h.1
  have hm : ‖w‖^2 = 1 - pairMass Z φ := by
    have ht : pairMass Z φ = ‖⟪k,e⟫_ℂ‖^2 := by
      rw [pairMass_val Z h.2.2.2,← inner_conj_symm,Complex.norm_conj]
    rw [ht,norm_sub_sq (𝕜 := ℂ),he,inner_re_symm,inner_smul_left,
      Complex.conj_mul',← Complex.ofReal_pow,norm_smul,mul_pow,hk]
    change 1 - 2 * ‖⟪k,e⟫_ℂ‖^2 + ‖⟪k,e⟫_ℂ‖^2 * 1 = _
    ring
  have hw : ⟪w,B_g g η⟫_ℂ = ⟪g,g⟫_ℂ := by
    have h0 : ⟪k,B_g g η⟫_ℂ = 0 := B_g_orth hr (doubleOrb_perp Z hr.1)
    rw [inner_sub_left,inner_smul_left,h0,mul_zero,sub_zero,B_g_inner,
      ← ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) w (B_g g η)) 2
  rw [hw,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow] at hs
  rw [doubleOrb_mass Z hZ hr.1,← hm]
  change 2 * ‖g‖^2 ≤ _
  by_cases hz : g = 0
  · simp [hz]; positivity
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))).mp
  nlinarith only [hs,mul_le_mul_of_nonneg_left (B_g_bound η g hr.1) (sq_nonneg ‖w‖)]

theorem occ_two_complement (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hr : alt η) :
    ‖v3 (η - occ Z 2 η)‖^2 = ‖v3 η‖^2 - ‖v3 (occ Z 2 η)‖^2 := by
  have h := occ_sum Z hr
  have he : η - occ Z 2 η = occ Z 0 η + occ Z 1 η := sub_eq_of_eq_add h.symm
  have hs (x y) : ⟪v3 (occN Z x),v3 y⟫_ℂ = ⟪v3 x,v3 (occN Z y)⟫_ℂ := by
    simp only [occN_apply,v3_add,inner_add_left,inner_add_right,P₃_inner]
  have ho := hs (occ Z 0 η) (occ Z 1 η)
  rw [occN_zero Z hZ hr,occN_one Z hZ hr,v3_zero,inner_zero_left] at ho
  rw [he,v3_add,norm_add_sq (𝕜 := ℂ),← ho,map_zero,(occ_mass_split Z hZ hr).1]
  ring

theorem eta_overlap_exact (Z : ℕ) (hZ : 1 ≤ Z) {u : H1} {φ : Wave} (h : CoreBound Z u φ)
    {η : TriH} (hr : remOrth Z u η) :
    pairMass Z φ * ‖v3 (occ Z 2 η)‖^2 ≤
      (1 - pairMass Z φ) * ‖v3 (η - occ Z 2 η)‖^2 := by
  rw [occ_two_complement Z hZ hr.1]
  linarith only [eta_overlap Z hZ h hr]

theorem eta_overlap_two {u : H1} {φ : Wave} (h : CoreBound 2 u φ)
    (ht : heProjectedOccupancy φ < 19 / 400) {η : TriH} (hr : remOrth 2 u η) :
    ‖v3 (occ 2 2 η)‖^2 ≤ 19 / 200 * ‖v3 η‖^2 :=
  (eta_overlap 2 (by decide) h hr).trans
    (mul_le_mul_of_nonneg_right (by linarith only [he_pairMass_bound h,ht]) (sq_nonneg _))

theorem eta_overlap_three {u : H1} {φ : Wave} (h : CoreBound 3 u φ)
    {η : TriH} (hr : remOrth 3 u η) :
    ‖v3 (occ 3 2 η)‖^2 ≤ (1 - pairMass 3 φ) * ‖v3 η‖^2 :=
  eta_overlap 3 (by decide) h hr

end
end AtomicIonization.Unconditional
