import Mathlib

namespace W4Ionization.Obstructions

noncomputable section

open MeasureTheory Filter
open scoped Topology

/-- Physical mass cancels on normalizing the density before computing Q. -/
theorem normalizedCoulombDilation (N s L rep nuc : ℝ) (hN : 0 < N) (hL : 0 < L)
    (hn : 0 < nuc) :
    (N^2 * L^(s-1) * rep) / (N * (N * L^(s-1) * nuc)) = rep/nuc := by
  have hp := Real.rpow_pos_of_pos hL (s-1)
  field_simp

abbrev Position := EuclideanSpace ℝ (Fin 3)

def dilatedDensity (N L : ℝ) (g : Position → ℝ) (x : Position) : ℝ :=
  (N / L^3) * g (L⁻¹ • x)

private theorem transportDensity (N L : ℝ) (hL : 0 < L) (g f : Position → ℝ) :
    (∫ x, dilatedDensity N L g x * f x) = N * ∫ x, g x * f (L • x) := by
  let F := fun x : Position => g x * f (L • x)
  calc
    _ = (N / L^3) * ∫ x, F (L⁻¹ • x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp [F, dilatedDensity, smul_smul, hL.ne', mul_assoc]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume F hL.le]
      simp [F, smul_eq_mul, ← mul_assoc, hL.ne']

def coulombMoment (s : ℝ) (g : Position → ℝ) : ℝ :=
  ∫ x, g x * ∫ y, g y * (‖x‖^s / ‖x-y‖)

def nuclearMoment (s : ℝ) (g : Position → ℝ) : ℝ :=
  ∫ x, g x * ‖x‖^(s-1)

theorem coulombMomentDilation (N s L : ℝ) (hL : 0 < L) (g : Position → ℝ) :
    coulombMoment s (dilatedDensity N L g) = N^2 * L^(s-1) * coulombMoment s g := by
  have hk (x y : Position) : ‖L • x‖^s / ‖L • x-L • y‖ =
      L^(s-1) * (‖x‖^s/‖x-y‖) := by
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hL,
      Real.mul_rpow hL.le (norm_nonneg _), Real.rpow_sub_one hL.ne']
    ring
  unfold coulombMoment
  rw [transportDensity N L hL]
  simp_rw [transportDensity N L hL, hk]
  simp_rw [show ∀ (b c : ℝ), b * (L^(s-1) * c) = L^(s-1) * (b*c) by intros; ring,
    integral_const_mul]
  simp_rw [show ∀ (b c : ℝ), b * (N * (L^(s-1) * c)) = (N * L^(s-1)) * (b*c)
    by intros; ring, integral_const_mul]
  ring

theorem nuclearMomentDilation (N s L : ℝ) (hL : 0 < L) (g : Position → ℝ) :
    nuclearMoment s (dilatedDensity N L g) = N * L^(s-1) * nuclearMoment s g := by
  unfold nuclearMoment
  rw [transportDensity N L hL]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, Real.mul_rpow hL.le (norm_nonneg _)]
  simp_rw [show ∀ (b c : ℝ), b * (L^(s-1) * c) = L^(s-1) * (b*c) by intros; ring,
    integral_const_mul]
  ring

theorem coulombRatioInvariant (N s L : ℝ) (hN : 0 < N) (hL : 0 < L) (g : Position → ℝ)
    (hg : 0 < nuclearMoment s g) :
    coulombMoment s (dilatedDensity N L g) / (N * nuclearMoment s (dilatedDensity N L g)) =
      coulombMoment s g / nuclearMoment s g := by
  rw [coulombMomentDilation N s L hL, nuclearMomentDilation N s L hL]
  exact normalizedCoulombDilation N s L _ _ hN hL hg

theorem kineticIntegralDilation (g : Position → ℝ) (hg : ∀ x, 0 ≤ g x)
    {N L : ℝ} (hN : 0 < N) (hL : 0 < L) :
    (∫ x, dilatedDensity N L g x ^ (5/3 : ℝ)) =
      (N ^ (5/3 : ℝ) / L^2) * ∫ x, g x ^ (5/3 : ℝ) := by
  simp only [dilatedDensity, Real.mul_rpow (show 0 ≤ N / L^3 by positivity) (hg _)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => g x ^ (5/3 : ℝ)) hL.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.div_rpow hN.le (by positivity), ← Real.rpow_natCast L 3,
      ← Real.rpow_mul hL.le]
  norm_num
  field_simp

theorem kineticDilationLimit (N moment : ℝ) :
    Tendsto (fun L : ℝ => (N^(5/3:ℝ) / L^2) * moment) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := N^(5/3:ℝ))).div_atTop
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))).mul_const moment

theorem kineticBudgetByDilation (g : Position → ℝ) (hg : ∀ x, 0 ≤ g x)
    {N C : ℝ} (hN : 0 < N) (hC : 0 < C) :
    ∃ L > 0, (∫ x, dilatedDensity N L g x ^ (5/3 : ℝ)) ≤ C * N^(7/3:ℝ) := by
  have h := (kineticDilationLimit N (∫ x, g x ^ (5/3 : ℝ))).eventually_lt_const
    (show 0 < C * N^(7/3:ℝ) by positivity)
  obtain ⟨L, hpos, hlt⟩ := ((eventually_gt_atTop (0:ℝ)).and h).exists
  exact ⟨L, hpos, (kineticIntegralDilation g hg hN hpos).trans_le hlt.le⟩

private def wave (r : ℝ) := Real.sin (Real.log r / 4)
private def companion (r : ℝ) := Real.cos (Real.log r / 4)

def radialTrial (s r : ℝ) := r ^ (-(s+1)/2) * wave r

/-- Radial divergence form, including the Jacobian r² of three-dimensional volume. -/
def radialFlux (s r : ℝ) := r^2 * deriv (radialTrial s) r

private theorem waveD {r : ℝ} (hr : 0 < r) :
    HasDerivAt wave (companion r / (4*r)) r := by
  unfold wave companion
  convert ((Real.hasDerivAt_log hr.ne').div_const 4).sin using 1
  ring

private theorem companionD {r : ℝ} (hr : 0 < r) :
    HasDerivAt companion (-wave r / (4*r)) r := by
  unfold wave companion
  convert ((Real.hasDerivAt_log hr.ne').div_const 4).cos using 1
  ring

private theorem radialFlux_eq (s r : ℝ) (hr : 0 < r) :
    radialFlux s r = r ^ (-(s+1)/2 + 1) *
      ((-(s+1)/2) * wave r + companion r / 4) := by
  let a := -(s+1)/2
  have h := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')).mul (waveD hr)
  unfold radialFlux radialTrial
  rw [(show deriv (fun x : ℝ => x^a * wave x) r = _ from h.deriv), Real.rpow_sub_one hr.ne', Real.rpow_add_one hr.ne']
  dsimp [a]
  field_simp

private theorem fluxDerivative (s r : ℝ) (hr : 0 < r) :
    let a := -(s+1)/2
    deriv (radialFlux s) r = r ^ a *
      (((a+1)*a-1/16)*wave r + ((2*a+1)/4)*companion r) := by
  dsimp only
  let a := -(s+1)/2
  have he : radialFlux s =ᶠ[𝓝 r] fun x => x ^ (a+1) * (a*wave x + companion x/4) :=
    (eventually_gt_nhds hr).mono fun x hx => radialFlux_eq s x hx
  have h := (Real.hasDerivAt_rpow_const (p := a+1) (Or.inl hr.ne')).mul
    (((waveD hr).const_mul a).add ((companionD hr).div_const 4))
  rw [he.deriv_eq, (show deriv (fun x : ℝ => x^(a+1)*(a*wave x + companion x/4)) r = _ from h.deriv), add_sub_cancel_right, Real.rpow_add_one hr.ne']
  dsimp only [Pi.add_apply, a]
  field_simp
  ring

private def endpoint := Real.exp (4 * Real.pi)

theorem radialTrialDirichletBoundary (s : ℝ) :
    radialTrial s 1 = 0 ∧ radialTrial s (Real.exp (4 * Real.pi)) = 0 := by
  norm_num [radialTrial, wave]

private theorem radialIntervalPos {x : ℝ} (hx : x ∈ Set.uIcc 1 endpoint) : 0 < x := by
  have hb : 1 ≤ endpoint := Real.one_le_exp (by positivity)
  rw [Set.uIcc_of_le hb] at hx
  linarith [hx.1]

private theorem radialIntegrals :
    (∫ r in (1:ℝ)..endpoint, wave r ^ 2 / r) = 2*Real.pi ∧
    (∫ r in (1:ℝ)..endpoint, wave r * companion r / r) = 0 := by
  have contW : ContinuousOn wave (Set.uIcc 1 endpoint) :=
    fun x hx => (waveD (radialIntervalPos hx)).continuousAt.continuousWithinAt
  have contC : ContinuousOn companion (Set.uIcc 1 endpoint) :=
    fun x hx => (companionD (radialIntervalPos hx)).continuousAt.continuousWithinAt
  have nz : ∀ x ∈ Set.uIcc 1 endpoint, x ≠ 0 := fun _ hx => (radialIntervalPos hx).ne'
  constructor
  · have d (x : ℝ) (hx : x ∈ Set.uIcc 1 endpoint) :
        HasDerivAt (fun r => Real.log r / 2 - Real.sin (Real.log r / 2)) (wave x^2/x) x := by
      have h := (Real.hasDerivAt_log (nz x hx)).div_const 2
      convert h.sub h.sin using 1
      unfold wave
      rw [show Real.log x / 2 = 2 * (Real.log x / 4) by ring, Real.cos_two_mul]
      field_simp [nz x hx]
      nlinarith [Real.sin_sq_add_cos_sq (Real.log x/4)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (((contW.pow 2).div continuousOn_id nz).intervalIntegrable)]
    simp [endpoint, show 4*Real.pi / 2 = 2*Real.pi by ring, Real.sin_two_pi]
  · have d (x : ℝ) (hx : x ∈ Set.uIcc 1 endpoint) :
        HasDerivAt (fun r => 2 * wave r ^ 2) (wave x * companion x / x) x := by
      convert (((waveD (radialIntervalPos hx)).pow 2).const_mul 2) using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (((contW.mul contC).div continuousOn_id nz).intervalIntegrable)]
    norm_num [wave, endpoint]

def weightedRadialQuotient (s : ℝ) : ℝ :=
  (∫ r in (1:ℝ)..endpoint, -(r^s * radialTrial s r) * deriv (radialFlux s) r) /
  (∫ r in (1:ℝ)..endpoint, r^(s-2) * (radialTrial s r)^2 * r^2)

theorem weightedKineticQuotient (s : ℝ) :
    weightedRadialQuotient s = (1-s^2)/4 + 1/16 := by
  let a := -(s+1)/2
  let A := (1-s^2)/4 + 1/16
  have wgt (r : ℝ) (hr : 0 < r) : r^s * r^a * r^a = r⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, show s+a+a = -1 by dsimp [a]; ring,
      Real.rpow_neg_one]
  have den (r : ℝ) (hr : 0 < r) :
      r^(s-2) * (radialTrial s r)^2 * r^2 = wave r^2/r := by
    have hh : r^(s-2) * r^2 = r^s := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      norm_num
    unfold radialTrial
    change r^(s-2) * (r^a * wave r)^2 * r^2 = _
    calc
      _ = (r^(s-2)*r^2) * r^a * r^a * wave r^2 := by ring
      _ = _ := by rw [hh, wgt r hr]; ring
  have num (r : ℝ) (hr : 0 < r) :
      -(r^s * radialTrial s r) * deriv (radialFlux s) r =
        A * (wave r ^ 2 / r) + (s/4) * (wave r * companion r / r) := by
    rw [fluxDerivative s r hr]
    unfold radialTrial
    change -(r^s * (r^a * wave r)) * (r^a * _) = _
    calc
      _ = -(r^s*r^a*r^a) * wave r *
        (((a+1)*a-1/16)*wave r + ((2*a+1)/4)*companion r) := by ring
      _ = _ := by rw [wgt r hr]; dsimp [a, A]; ring
  have cW : ContinuousOn wave (Set.uIcc 1 endpoint) :=
    fun x hx => (waveD (radialIntervalPos hx)).continuousAt.continuousWithinAt
  have cC : ContinuousOn companion (Set.uIcc 1 endpoint) :=
    fun x hx => (companionD (radialIntervalPos hx)).continuousAt.continuousWithinAt
  have nz : ∀ x ∈ Set.uIcc 1 endpoint, x ≠ 0 := fun _ hx => (radialIntervalPos hx).ne'
  unfold weightedRadialQuotient
  rw [intervalIntegral.integral_congr (fun r hr => num r (radialIntervalPos hr)),
    intervalIntegral.integral_congr (fun r hr => den r (radialIntervalPos hr)),
    intervalIntegral.integral_add (f := fun x => A * (wave x^2 / x))
      (g := fun x => (s/4) * (wave x * companion x / x))
      ((((cW.pow 2).div continuousOn_id nz).intervalIntegrable).const_mul A)
      ((((cW.mul cC).div continuousOn_id nz).intervalIntegrable).const_mul (s/4)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    radialIntegrals.1, radialIntegrals.2]
  dsimp [A]
  field_simp [Real.pi_ne_zero]
  ring

theorem weightedKineticSigns :
    weightedRadialQuotient 2 = -11/16 ∧ weightedRadialQuotient 2 < 0 ∧
    weightedRadialQuotient 3 = -31/16 ∧ weightedRadialQuotient 3 < 0 ∧
    weightedRadialQuotient 4 = -59/16 ∧ weightedRadialQuotient 4 < 0 := by
  norm_num [weightedKineticQuotient]


/-- Lower and upper fixed-point enclosures obtained by successive squaring. -/
private def squareRound (d extra seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n+1 => let x := squareRound d extra seed n; x^2 / d + extra

private theorem expLower (d seed : ℕ) (hd : 0 < d) (x : ℝ)
    (h : (seed:ℝ)/d ≤ Real.exp x) (n : ℕ) :
    (squareRound d 0 seed n : ℝ)/d ≤ Real.exp (2^n*x) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  induction n with
  | zero => simpa [squareRound] using h
  | succ n ih =>
    let v := squareRound d 0 seed n
    have hc := (Nat.cast_div_le (α := ℝ) (m := v^2) (n := d))
    push_cast at hc
    have hs := pow_le_pow_left₀ (show 0 ≤ (v:ℝ)/d by positivity) ih 2
    rw [show (2:ℝ)^(n+1)*x = 2^n*x + 2^n*x by ring, Real.exp_add, ← sq]
    change ((v^2 / d + 0 : ℕ) : ℝ)/d ≤ _
    simp only [add_zero]
    exact (div_le_div_of_nonneg_right hc hd'.le).trans (by
      convert hs using 1; ring)

private theorem expUpper (d seed : ℕ) (hd : 0 < d) (x : ℝ)
    (h : Real.exp x ≤ (seed:ℝ)/d) (n : ℕ) :
    Real.exp (2^n*x) ≤ (squareRound d 1 seed n : ℝ)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  induction n with
  | zero => simpa [squareRound] using h
  | succ n ih =>
    let v := squareRound d 1 seed n
    have hc : (v:ℝ)^2 ≤ (d:ℝ) * ((v^2 / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ (v^2) hd).le
    have hs := pow_le_pow_left₀ (Real.exp_pos _).le ih 2
    rw [show (2:ℝ)^(n+1)*x = 2^n*x + 2^n*x by ring, Real.exp_add, ← sq]
    refine hs.trans ?_
    change ((v:ℝ)/d)^2 ≤ ((v^2 / d + 1 : ℕ) : ℝ)/d
    field_simp
    nlinarith

def logarithmicChargeBound (z : ℝ) :=
  z + 33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ)

def threeChannelChargeBound (z : ℝ) :=
  (100000/94657) * z + (162/25) * z^(1/3:ℝ)

private theorem chargePower (z : ℝ) (hz : 1 ≤ z) :
    (33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ))^7 =
      33512^7 * z^6 * (3+Real.log z)^3 := by
  have hl := Real.log_nonneg hz
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (z^(6/7:ℝ)) 7,
    ← Real.rpow_mul (by linarith), ← Real.rpow_natCast ((3+Real.log z)^(3/7:ℝ)) 7,
    ← Real.rpow_mul (by linarith)]
  norm_num

private theorem belowCrossingLog :
    (1071648535463177405149775599096408485982510320315835846206/10^55 : ℝ) ≤ Real.log 34761983503502027568995498254023743181903293967 := by
  let x : ℝ := (1071648535463177405149775599096408485982510320315835846206/10^55) / 2^210
  let d : ℕ := 10^135
  let seed : ℕ := 1000000000000000000000000000000000000000000000000000000000000065125832116063188598588561375582464094982401147576660298497855707038857021
  apply (Real.le_log_iff_exp_le (by norm_num)).2
  have h := expUpper d seed (by decide) x
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num [x]) (by norm_num [x])).trans
      (by norm_num [seed, d, x])) 210
  have h' : squareRound d 1 seed 210 ≤ 34761983503502027568995498254023743181903293967 * d := by decide +kernel
  have hc : (squareRound d 1 seed 210 : ℝ) / d ≤ 34761983503502027568995498254023743181903293967 := by
    apply (div_le_iff₀ (by norm_num [d])).2
    exact_mod_cast h'
  convert h.trans hc using 2; norm_num [x]

private theorem belowCrossingComparison :
    let z : ℝ := 34761983503502027568995498254023743181903293967
    threeChannelChargeBound z < logarithmicChargeBound z := by
  let z : ℝ := 34761983503502027568995498254023743181903293967
  let l : ℝ := 1071648535463177405149775599096408485982510320315835846206/10^55
  let u : ℝ := 326363450716966968020957846652129636/10^20
  have hz : 1 ≤ z := by norm_num [z]
  have hl := Real.log_nonneg hz
  have hc : (z^(1/3:ℝ))^3 = z := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]
    norm_num
  have hroot : z^(1/3:ℝ) < u := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [hc]
    norm_num [u, z]
  have hlog : l ≤ Real.log z := belowCrossingLog
  have hcert : ((5343/94657)*z+(162/25)*u)^7 < 33512^7 * z^6 * (3+l)^3 := by
    norm_num [u, z, l]
  have hp : ((5343/94657)*z+(162/25)*z^(1/3:ℝ))^7 <
      (33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ))^7 := by
    rw [chargePower z hz]
    have hu : 0 < u := by norm_num [u]
    have hl0 : 0 < l := by norm_num [l]
    clear_value u l z
    refine lt_of_le_of_lt ?_ (hcert.trans_le ?_) <;> gcongr
  have hh := lt_of_pow_lt_pow_left₀ 7 (by positivity) hp
  change threeChannelChargeBound z < logarithmicChargeBound z
  unfold threeChannelChargeBound logarithmicChargeBound
  linarith

private theorem aboveCrossingLog :
    (1071648535463177405149775599096408485982510320316123516788/10^55 : ℝ) ≥ Real.log 34761983503502027568995498254023743181903293968 := by
  let x : ℝ := (1071648535463177405149775599096408485982510320316123516788/10^55) / 2^210
  let d : ℕ := 10^135
  let seed : ℕ := 1000000000000000000000000000000000000000000000000000000000000065125832116063188598588561375582464094982401147594142509696847621427334601
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have h := expLower d seed (by decide) x
    ((show (seed:ℝ)/d ≤ x+1 by norm_num [seed, d, x]).trans (Real.add_one_le_exp x)) 210
  have h' : 34761983503502027568995498254023743181903293968 * d ≤ squareRound d 0 seed 210 := by decide +kernel
  have hc : (34761983503502027568995498254023743181903293968:ℝ) ≤ (squareRound d 0 seed 210 : ℝ) / d := by
    apply (le_div_iff₀ (by norm_num [d])).2
    exact_mod_cast h'
  convert hc.trans h using 2; norm_num [x]

private theorem aboveCrossingComparison :
    let z : ℝ := 34761983503502027568995498254023743181903293968
    logarithmicChargeBound z < threeChannelChargeBound z := by
  let z : ℝ := 34761983503502027568995498254023743181903293968
  let l : ℝ := 1071648535463177405149775599096408485982510320316123516788/10^55
  let u : ℝ := 326363450716966968020957846652129635/10^20
  have hz : 1 ≤ z := by norm_num [z]
  have hl := Real.log_nonneg hz
  have hc : (z^(1/3:ℝ))^3 = z := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]
    norm_num
  have hroot : z^(1/3:ℝ) > u := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [hc]
    norm_num [u, z]
  have hlog : l ≥ Real.log z := aboveCrossingLog
  have hcert : ((5343/94657)*z+(162/25)*u)^7 > 33512^7 * z^6 * (3+l)^3 := by
    norm_num [u, z, l]
  have hp : ((5343/94657)*z+(162/25)*z^(1/3:ℝ))^7 >
      (33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ))^7 := by
    rw [chargePower z hz]
    have hu : 0 < u := by norm_num [u]
    have hl0 : 0 < l := by norm_num [l]
    clear_value u l z
    refine lt_of_le_of_lt ?_ (hcert.trans_le ?_) <;> gcongr
  have hh := lt_of_pow_lt_pow_left₀ 7 (by positivity) hp
  change logarithmicChargeBound z < threeChannelChargeBound z
  unfold threeChannelChargeBound logarithmicChargeBound
  linarith

theorem adjacentIntegerCrossover :
    threeChannelChargeBound 34761983503502027568995498254023743181903293967 < logarithmicChargeBound 34761983503502027568995498254023743181903293967 ∧
    logarithmicChargeBound 34761983503502027568995498254023743181903293968 < threeChannelChargeBound 34761983503502027568995498254023743181903293968 :=
  ⟨belowCrossingComparison, aboveCrossingComparison⟩


private def slope : ℝ := 5343/94657
private def correction : ℝ := 162/25

private def advantage (t : ℝ) :=
  (slope + correction*Real.exp (-2*t/3))^7 * Real.exp t / (3+t)^3

private theorem advantageCriterion (z : ℝ) (hz : 1 ≤ z) :
    logarithmicChargeBound z < threeChannelChargeBound z ↔
      33512^7 < advantage (Real.log z) := by
  have hz' : 0 < z := by linarith
  have hl := Real.log_nonneg hz
  have he : z * Real.exp (-2*Real.log z/3) = z^(1/3:ℝ) := by
    rw [Real.rpow_def_of_pos hz']
    nth_rw 1 [← Real.exp_log hz']
    rw [← Real.exp_add]
    congr 1
    ring
  let w := 33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ)
  let v := slope*z + correction*z^(1/3:ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hv : 0 ≤ v := by dsimp [v, slope, correction]; positivity
  have hh : logarithmicChargeBound z < threeChannelChargeBound z ↔ w < v := by
    dsimp [logarithmicChargeBound, threeChannelChargeBound, w, v, slope, correction]
    constructor <;> intro h <;> linarith
  have hv' : v = (slope + correction * Real.exp (-2*Real.log z/3))*z := by
    dsimp [v]
    rw [← he]
    ring
  rw [hh, ← pow_lt_pow_iff_left₀ hw hv (by decide : 7 ≠ 0), hv', mul_pow (slope + correction * Real.exp (-2 * Real.log z / 3)) z]
  change  (33512 * z^(6/7:ℝ) * (3+Real.log z)^(3/7:ℝ))^7 < _ ↔ _
  rw [chargePower z hz]
  unfold advantage
  rw [lt_div_iff₀ (by positivity), Real.exp_log hz']
  have hz6 : 0 < z^6 := by positivity
  rw [show (slope+correction*Real.exp (-2*Real.log z/3))^7*z^7 =
      ((slope+correction*Real.exp (-2*Real.log z/3))^7*z)*z^6 by ring,
    show 33512^7*z^6*(3+Real.log z)^3 = (33512^7*(3+Real.log z)^3)*z^6 by ring,
    mul_lt_mul_iff_left₀ hz6]

private theorem advantageSmall (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 21) :
    advantage t < 33512^7 := by
  have h₁ : Real.exp (-2*t/3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : Real.exp t ≤ 3^21 := by
    have he : Real.exp (1:ℝ) ≤ 3 := le_of_lt (by linarith [Real.exp_one_lt_d9])
    calc
      _ ≤ Real.exp (21*1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)^21 := Real.exp_nat_mul 1 21
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hs : slope + correction * Real.exp (-2*t/3) ≤ 7 := by
    dsimp [slope, correction]
    linarith
  have hn : 0 ≤ slope+correction*Real.exp (-2*t/3) := by
    dsimp [slope, correction]; positivity
  have h₃ := mul_le_mul (pow_le_pow_left₀ hn hs 7) h₂ (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 7^7)
  have hd : (1:ℝ) ≤ (3+t)^3 := one_le_pow₀ (by linarith)
  unfold advantage
  apply lt_of_le_of_lt (div_le_self (by positivity) hd)
  exact h₃.trans_lt (by norm_num)

private theorem advantageMonotone : MonotoneOn advantage (Set.Ici 21) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
  · intro x hx
    have hx' : 21 ≤ x := hx
    unfold advantage
    fun_prop (disch := positivity)
  · intro x hx
    have hx' : 21 < x := by simpa using hx
    let e := Real.exp (-2*x/3)
    let a := slope+correction*e
    have he : HasDerivAt (fun t : ℝ => Real.exp (-2*t/3)) ((-2/3)*e) x := by
      convert ((((hasDerivAt_id x).const_mul (-2:ℝ)).div_const 3).exp) using 1
      · rfl
      · change (-2/3)*Real.exp (-2*x/3) = Real.exp (-2*x/3) * ((-2*1)/3)
        ring
    have ha := (he.const_mul correction).const_add slope
    have hd := (((ha.pow 7).mul (Real.hasDerivAt_exp x)).div
      (((hasDerivAt_id x).const_add (3:ℝ)).pow 3) (by dsimp; positivity))
    exact hd.hasDerivWithinAt
  · intro x hx
    have hx' : 21 < x := by simpa using hx
    let e := Real.exp (-2*x/3)
    let a := slope+correction*e
    have hepos : 0 < e := Real.exp_pos _
    have hap : 0 < a := by dsimp [a, slope, correction]; positivity
    have he : e ≤ 1/1000 := by
      have he₁ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hb : (1000:ℝ) ≤ Real.exp 14 := by
        calc
          _ ≤ 2^14 := by norm_num
          _ ≤ (Real.exp 1)^14 := pow_le_pow_left₀ (by norm_num) he₁ _
          _ = Real.exp 14 := by norm_num [← Real.exp_nat_mul]
      have he₂ : e ≤ Real.exp (-14) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at he₂
      exact he₂.trans (by simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<1000) hb)
    have hp : 0 ≤ slope*x - correction*e*(14+11*x/3) := by
      have h := mul_le_mul_of_nonneg_right he (show 0 ≤ 14+11*x/3 by linarith)
      dsimp [slope, correction]
      linarith
    change 0 ≤ ((7 * a^(7-1) * (correction*((-2/3)*e)) * Real.exp x +
      a^7 * Real.exp x) * (3+x)^3 - a^7*Real.exp x *
      (3*(3+x)^(3-1)*1)) / ((3+x)^3)^2
    apply div_nonneg _ (sq_nonneg _)
    have hh := mul_nonneg (show 0 ≤ a^6 * Real.exp x * (3+x)^2 by positivity) hp
    convert hh using 1
    dsimp [a]
    ring

theorem firstIntegerCrossover (Z : ℕ) (hZ : 1 ≤ Z) :
    logarithmicChargeBound Z < threeChannelChargeBound Z ↔
      34761983503502027568995498254023743181903293968 ≤ Z := by
  let k : ℕ := 34761983503502027568995498254023743181903293968
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hk : (1:ℝ) ≤ k := by norm_num [k]
  have hp : (1:ℝ) ≤ ((k-1:ℕ):ℝ) := by norm_num [k]
  have high := (advantageCriterion k hk).1 aboveCrossingComparison
  have low : ¬ 33512^7 < advantage (Real.log ((k-1:ℕ):ℝ)) := by
    intro h
    exact (not_lt_of_gt belowCrossingComparison) ((advantageCriterion _ hp).2 h)
  have ht : 21 ≤ Real.log (k:ℝ) := by
    by_contra! h
    exact (not_lt_of_gt (advantageSmall _ (Real.log_nonneg hk) h.le)) high
  rw [advantageCriterion _ hz]
  change _ ↔ k ≤ Z
  constructor
  · intro h
    by_contra! hz'
    have h21 : 21 ≤ Real.log (Z:ℝ) := by
      by_contra! h'
      exact (not_lt_of_gt (advantageSmall _ (Real.log_nonneg hz) h'.le)) h
    have hzle : (Z:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show Z ≤ k-1 by omega)
    have hlog := Real.log_le_log (by linarith : 0 < (Z:ℝ)) hzle
    exact low (h.trans_le (advantageMonotone h21 (h21.trans hlog) hlog))
  · intro h
    have hlog := Real.log_le_log (by linarith : 0 < (k:ℝ))
      (show (k:ℝ) ≤ Z by exact_mod_cast h)
    exact high.trans_le (advantageMonotone ht (ht.trans hlog) hlog)

end
end W4Ionization.Obstructions
