module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ChannelSquare
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Reflection
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Isotropy
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Variance

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

/-! ## Homogeneity of the channel costs

Every channel cost is a quadratic functional of the orbital, so scaling the
orbital by `c : ℂ` multiplies it by `‖c‖²`.  This lets the estimate be proved
for unit vectors and transferred to arbitrary ones. -/

theorem wt_smul (c : ℂ) {v : Orb} (h : wt v) : wt (c • v) := by
  refine (memLp_congr_ae ?_).mp (h.const_smul c)
  filter_upwards [Lp.coeFn_smul c v] with x hx
  have hx2 : (c • v : Orb) x = c * v x := by simpa using hx
  show c • ((↑‖x‖ : ℂ) • v x) = (↑‖x‖ : ℂ) • (c • v) x
  rw [hx2]
  simp only [smul_eq_mul]
  ring

theorem rSq_smul (c : ℂ) (v : Orb) : rSq (c • v) = ‖c‖^2 * rSq v := by
  rw [rSq, rSq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v] with x hx
  rw [hx, Pi.smul_apply, norm_smul, mul_pow]
  ring

theorem oddSq_smul (c : ℂ) (v : Orb) : oddSq (c • v) = ‖c‖^2 * oddSq v := by
  rw [oddSq, oddSq, ← integral_const_mul]
  have hp : MeasurePreserving (fun x : Space => -x) := Measure.measurePreserving_neg volume
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v, hp.quasiMeasurePreserving.ae (Lp.coeFn_smul c v)]
    with x hx hx'
  have hx2 : (c • v : Orb) x = c * v x := by simpa using hx
  have hx3 : (c • v : Orb) (-x) = c * v (-x) := by simpa using hx'
  rw [hx2, hx3, ← mul_sub, mul_div_assoc, norm_mul, mul_pow]

theorem channelMom_smul (j : ℕ) (φ : Wave) (c : ℂ) (v : Orb) :
    channelMom j φ (c • v) = ‖c‖^2 * channelMom j φ v := by
  have hL : (Lχ φ (c • v) : TriL) = c • Lχ φ v := map_smul _ _ _
  have hJ : (Jχ φ (c • v) : TriL) = c • Jχ φ v := map_smul _ _ _
  unfold channelMom
  rw [hL, hJ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (Lχ φ v), Lp.coeFn_smul c (Jχ φ v)] with x hx hx'
  rw [hx, hx', Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, mul_pow, mul_pow]
  ring

theorem Cnorm_smul (Z : ℕ) (φ : Wave) (c : ℂ) (v : Orb) :
    Cnorm Z φ (c • v) = ‖c‖^2 * Cnorm Z φ v := by
  have h1 : Rφ φ (c • v) = c • Rφ φ v := map_smul _ _ _
  have h2 : Q₀Z Z (c • Rφ φ v) = c • Q₀Z Z (Rφ φ v) := map_smul _ _ _
  unfold Cnorm
  rw [h1, h2, norm_smul, norm_smul, mul_pow, mul_pow]
  ring

theorem Ucost_smul (j Z : ℕ) (φ : Wave) (c : ℂ) (v : Orb) :
    Ucost j Z φ (c • v) = ‖c‖^2 * Ucost j Z φ v := by
  unfold Ucost
  rw [channelMom_smul, channelMom_smul, Cnorm_smul]
  ring

/-- The reflected channel estimate at unit mass.  The reflected centre term is
bounded by `center_reflection`, whose square-root factor is controlled by
`centered_variance`; the dipole channel contributes the odd part. -/
theorem channel_estimate_unit (φ : Wave) (h : Good φ) (v : Orb) (hv : wt v)
    (hp : perpZ 2 v) (hn : ‖v‖^2 = 1) :
    Ucost 2 2 φ v ≤ 2 * Tφ 2 φ * (rSq v + 5/3 * ‖v‖^2) + 2/3 * m₀ φ * oddSq v := by
  have hT : 1 ≤ Tφ 2 φ := by
    have hm : 0 ≤ waveMass (residualZ 2 φ) := integral_nonneg fun _ => sq_nonneg _
    unfold Tφ
    linarith
  have hd := distance_expansion φ h v hv hn
  have hdip := channel_dipole φ h v hv
  have hcen := center_reflection φ h v hp hv hn
  have hvar : heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16 ≤ 1577/400 :=
    radial_variance_le φ h
  have hocc : heProjectedOccupancy φ < 19/400 := h.2.1
  have hcr : heCrossProjectedR2 φ < 41/500 := h.2.2.1
  have hm13 : heOneElectronR2 φ < 13/10 := h.2.2.2
  have hs1 : Real.sqrt (3/2 * heProjectedOccupancy φ) ≤ 267/1000 := by
    have hle : (3/2 * heProjectedOccupancy φ) ≤ 57/800 := by linarith only [hocc]
    have h2 : Real.sqrt (57/800 : ℝ) ≤ 267/1000 := by
      calc Real.sqrt (57/800 : ℝ) ≤ Real.sqrt ((267/1000)^2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 267/1000 := Real.sqrt_sq (by norm_num)
    exact (Real.sqrt_le_sqrt hle).trans h2
  have hs2 : Real.sqrt (27/32 : ℝ) ≤ 919/1000 := by
    calc Real.sqrt (27/32 : ℝ) ≤ Real.sqrt ((919/1000)^2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 919/1000 := Real.sqrt_sq (by norm_num)
  have hs3 : Real.sqrt (3/2 * (heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16)) ≤
      2432/1000 := by
    have hle : (3/2 * (heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16)) ≤ 4731/800 := by
      linarith only [hvar]
    have h2 : Real.sqrt (4731/800 : ℝ) ≤ 2432/1000 := by
      calc Real.sqrt (4731/800 : ℝ) ≤ Real.sqrt ((2432/1000)^2) :=
            Real.sqrt_le_sqrt (by norm_num)
        _ = 2432/1000 := Real.sqrt_sq (by norm_num)
    exact (Real.sqrt_le_sqrt hle).trans h2
  have hprod : Real.sqrt (3/2 * heProjectedOccupancy φ) *
      (Real.sqrt (27/32) + Real.sqrt (3/2 * (heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16)))
      ≤ 9/10 := by
    have hsum : Real.sqrt (27/32) +
        Real.sqrt (3/2 * (heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16)) ≤
        919/1000 + 2432/1000 := add_le_add hs2 hs3
    calc Real.sqrt (3/2 * heProjectedOccupancy φ) *
          (Real.sqrt (27/32) +
            Real.sqrt (3/2 * (heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16)))
        ≤ 267/1000 * (919/1000 + 2432/1000) :=
          mul_le_mul hs1 hsum (by positivity) (by norm_num)
      _ ≤ 9/10 := by norm_num
  have hmθ : Mθ φ + 3 * heCrossProjectedR2 φ ≤ 1587/1000 := by
    unfold Mθ
    linarith only [hcr, hm13]
  have hcen' : centerTerm 2 φ v ≤ 3/4 * Tφ 2 φ + 9/10 := by
    refine hcen.trans ?_
    linarith only [hprod]
  have hdip' : 2 * dipC 2 φ v ≤ 2/3 * m₀ φ * oddSq v + 3 * heCrossProjectedR2 φ := by
    rw [hn] at hdip
    nlinarith only [hdip]
  have hmain : Mθ φ + 3/4 * Tφ 2 φ + 9/10 + 3 * heCrossProjectedR2 φ ≤
      2 * Tφ 2 φ * (5/3) * ‖v‖^2 := by
    rw [hn, mul_one]
    nlinarith only [hmθ, hT]
  rw [hd, show 2 * Tφ 2 φ * (rSq v + 5/3 * ‖v‖^2) =
    2 * Tφ 2 φ * rSq v + 2 * Tφ 2 φ * (5/3) * ‖v‖^2 by ring]
  linarith only [hdip', hcen', hmain]

/-- The reflected channel estimate for arbitrary mass. -/
theorem channel_estimate (φ : Wave) (h : Good φ) (v : Orb) (hv : wt v) (hp : perpZ 2 v) :
    Ucost 2 2 φ v ≤ 2 * Tφ 2 φ * (rSq v + 5/3 * ‖v‖^2) + 2/3 * m₀ φ * oddSq v := by
  by_cases hz : v = 0
  · subst hz
    have h1 : Ucost 2 2 φ (0 : Orb) = 0 := by
      simp [Ucost, channelMom, Cnorm]
    have h2 : rSq (0 : Orb) = 0 := by simp [rSq]
    have h3 : oddSq (0 : Orb) = 0 := by simp [oddSq]
    have h4 : ‖(0 : Orb)‖^2 = 0 := by simp
    rw [h1, h2, h3, h4]
    norm_num
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hz
    set c : ℂ := (((‖v‖ : ℝ)) : ℂ)⁻¹ with hcdef
    have hcnorm : ‖c‖ = (‖v‖)⁻¹ := by
      rw [hcdef, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvpos]
    set u : Orb := c • v with hudef
    have hu1 : ‖u‖^2 = 1 := by
      rw [hudef, norm_smul, hcnorm]
      field_simp
    have huwt : wt u := wt_smul c hv
    have huperp : perpZ 2 u := by
      rw [hudef, perpZ, inner_smul_right, show ⟪hyd1s 2, v⟫_ℂ = 0 from hp, mul_zero]
    have hun := channel_estimate_unit φ h u huwt huperp hu1
    have hsv : v = (((‖v‖ : ℝ)) : ℂ) • u := by
      rw [hudef, hcdef, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvpos.ne'),
        one_smul]
    have hcu : ‖(((‖v‖ : ℝ)) : ℂ)‖^2 = ‖v‖^2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvpos]
    have hR' : rSq v = ‖v‖^2 * rSq u := by
      conv_lhs => rw [hsv]
      rw [rSq_smul, hcu]
    have hO' : oddSq v = ‖v‖^2 * oddSq u := by
      conv_lhs => rw [hsv]
      rw [oddSq_smul, hcu]
    have hV' : Ucost 2 2 φ v = ‖v‖^2 * Ucost 2 2 φ u := by
      conv_lhs => rw [hsv]
      rw [Ucost_smul, hcu]
    have hn0 : 0 ≤ ‖v‖^2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hun hn0
    rw [hV', hR', hO']
    refine hmul.trans (le_of_eq ?_)
    rw [hu1, mul_one]
    ring

end
end AtomicIonization.Unconditional
