import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumSharp.He2CoreData

namespace W4Ionization.HeliumSharp
open W4Ionization.HeliumDianion

noncomputable section

def coreMean : ℝ := -(247101313344273/85106498713900)
def coreGap : ℝ := -35/16-coreMean
def ionGap : ℝ := -2-coreMean
def bazleyFloor : ℝ := -14518737/5000000
def compactMean : ℝ := -2557466206438826382149644046107773722733/880892283823185642078317843690803645634
def templeFloor : ℝ := compactMean-(212240977/200000000000)/(-35/16-compactMean)
def infidelity (L : ℝ) := (coreMean-L)/(-35/16-L)
def dipUpper (d : ℝ) := (trialDipoleTwo : ℝ)+d*(14671/10000+31233/10000)
def coreM2 : ℝ := (3/2)/coreGap
def coreM4 : ℝ := coreM2^2+2*coreM2/coreGap

theorem trial_gap_exact : -35/16-heTrialEnergy = coreGap ∧
    coreGap = 243723389630467/340425994855600 ∧ 715936/1000000 < coreGap := by
  rw [he_trial_energy_exact]
  norm_num [coreMean, coreGap]

theorem overlap_certificates :
    infidelity bazleyFloor = 1323050965873443/3047865421346710943 ∧
    2*infidelity bazleyFloor/(2-infidelity bazleyFloor) ≤ (209/10000 : ℝ)^2 ∧
    templeFloor =
      -80667128517728310757882182649718599262616995296641605663696718379832659608242543429092753/
       27770760652422780675354616846106121787534467931328999387073411247891225555609662500000000 ∧
    2*infidelity templeFloor/(2-infidelity templeFloor) ≤ (429/10000 : ℝ)^2 ∧
    (trialDipoleFour : ℝ) ≤ (14671/10000 : ℝ)^2 ∧
    5/coreGap^2 ≤ (31233/10000 : ℝ)^2 := by
  norm_num [infidelity,bazleyFloor,coreMean,templeFloor,compactMean,trialDipoleFour,coreGap]

theorem dipole_certificates :
    dipUpper (209/10000) = 364626158554958188589/430851649739118750000 ∧
    dipUpper (429/10000) = 408137349640132104209/430851649739118750000 ∧
    2*dipUpper (209/10000)/coreGap = 729252317109916377178/308462415001059796875 ∧
    2*dipUpper (429/10000)/coreGap = 816274699280264208418/308462415001059796875 ∧
    2/coreGap^2 = 231779715946849995329702720000/59401090652964429182814638089 ∧
    dipUpper (209/10000) ≤ 1/coreGap := by
  norm_num [dipUpper,trialDipoleTwo,coreGap,coreMean]

def directCost (r : ℝ) := 2*coreM4/r^3
def schurCost (r : ℝ) := (23/25+(739047/5000)/r)^2/(r^2*(coreGap-2/r))

theorem exterior_certificates :
    coreM2 = 510638992283400/243723389630467 ∧
    coreM4 = 608421754360481237740469640000/59401090652964429182814638089 ∧
    coreM4 ≤ (6401/2000 : ℝ)^2 ∧ (9+2/ionGap)*coreM4 ≤ (26793/2500 : ℝ)^2 ∧
    dipUpper (209/10000) ≤ (23/25 : ℝ)^2 ∧
    6*(6401/2000+2*(26793/2500):ℝ) = 739047/5000 ∧
    coreGap-2/25 = 216489310042019/340425994855600 ∧
    directCost 25 = 1946949613953539960769502848/1485027266324110729570365952225 ∧
    schurCost 25 = 620763634133177050954051/5285383545947729492187500 ∧
    1/8-directCost 25-schurCost 25 =
      3918082940364582294751723050714137054879349890524797/
      627915094297055329906167832403321136126059130859375000 ∧
    (-2-4/25:ℝ) = -54/25 := by
  norm_num [coreM2,coreM4,coreGap,coreMean,ionGap,dipUpper,trialDipoleTwo,directCost,schurCost]

theorem exterior_sector_floors (r : ℝ) (hr : 25 ≤ r) :
    -6/25 ≤ -6/r ∧ -54/25 ≤ -2-4/r := by
  have hp : 0 < r := by linarith
  constructor
  · apply (le_div_iff₀ hp).2
    linarith
  · have h : (4:ℝ)/r ≤ 4/25 := by gcongr
    linarith

/-- Scalar geometry for a single core electron, where t=|x|, r=|y|,
    d=|y-x| and a=x·y/r. The estimates hold on either side of t=r/2. -/
theorem multipole_pointwise {r t d a : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hh : |r-d| ≤ t) (ha : |a| ≤ t) (cosine : d^2 = r^2+t^2-2*r*a) :
    |1/d-1/r-a/r^2| ≤ 3*t^2/(2*r^2*d) := by
  have ht := (abs_nonneg _).trans hh
  have he : (1/d-1/r-a/r^2)*(r^2*d) = ((r-d)^2-t^2)/2+a*(r-d) := by
    field_simp
    nlinarith only [cosine]
  have hsq : (r-d)^2 ≤ t^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hprod : |a*(r-d)| ≤ t*t := by
    rw [abs_mul]
    exact mul_le_mul ha hh (abs_nonneg _) ht
  have htotal : |((r-d)^2-t^2)/2+a*(r-d)| ≤ 3*t^2/2 := by
    have h := abs_add_le (((r-d)^2-t^2)/2) (a*(r-d))
    rw [abs_of_nonpos (by linarith : ((r-d)^2-t^2)/2 ≤ 0)] at h
    nlinarith only [h,hprod,sq_nonneg (r-d)]
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < r^2*d)] at htotal
  apply (le_div_iff₀ (by positivity)).2
  linarith only [htotal]

/-- Neutral two-electron spectral data. The fields name the continuum inputs of the
    shell min–max argument (Liang A.1), ground-state transform, translated Hardy
    inequality, and exterior Dirichlet form reduction in core_exterior.py.
    The optional lower-energy reference is supplied at the use site. -/
structure NeutralCoreEstimates where
  groundEnergy : ℝ
  orthogonalFloor : ℝ
  polarizability : ℝ
  dipoleSquared : ℝ
  /-- Norm of (W-D/r²)Φ for a fixed outer position of radius r; rotation invariance is understood. -/
  remainderNorm : ℝ → ℝ
  /-- L² norms of the individual dipole-subtracted terms on |xᵢ| ≤ r/2 and its complement. -/
  nearNorm : Fin 2 → ℝ → ℝ
  farNorm : Fin 2 → ℝ → ℝ
  /-- Radial coefficient multiplying the squared tagged P amplitude in the exterior
      Dirichlet lower form after Hardy and elimination of Q. -/
  exteriorSurplus : ℝ → ℝ
  ritz : groundEnergy ≤ heTrialEnergy
  shell_minmax : (1007/324 + |(-448/19683 : ℚ)| ≤ 47/15) →
    (35/4 : ℚ) < 9 → (9:ℚ) < (47/15 : ℚ)^2 → (105/2 : ℚ) ≤ (29/4 : ℚ)^2 →
    (∀ t : ℝ, 0 ≤ t → t ≤ 47/15 → 0 ≤ schurSlack t) → shellFloor ≤ orthogonalFloor
  dipole_sum_rule : coreGap ≤ orthogonalFloor-groundEnergy → dipoleSquared ≤ 1/coreGap
  /-- Resolvent estimate for the dipole in the odd spatial sector. -/
  resolvent : coreGap ≤ orthogonalFloor-groundEnergy → polarizability ≤ 2*dipoleSquared/coreGap
  /-- Sum rule, ground-state fourth moment, and phase-aligned trial-state comparison. -/
  overlap : ∀ L d u v : ℝ, L ≤ groundEnergy → L ≤ coreMean → coreGap ≤ orthogonalFloor-groundEnergy →
    0 ≤ d → 2*infidelity L/(2-infidelity L) ≤ d^2 →
    0 ≤ u → (trialDipoleFour : ℝ) ≤ u^2 → 0 ≤ v → 5/coreGap^2 ≤ v^2 →
    dipoleSquared ≤ (trialDipoleTwo : ℝ)+d*(u+v)
  /-- Compact trial mean and variance in ball_trial.json and Temple's inequality. -/
  compact_temple : -35/16 ≤ orthogonalFloor → templeFloor ≤ groundEnergy
  remainder_triangle : ∀ r : ℝ, 0 < r →
    remainderNorm r ≤ nearNorm 0 r + farNorm 0 r + nearNorm 1 r + farNorm 1 r
  /-- On |xᵢ| ≤ r/2, |y-xᵢ| ≥ r/2; the fourth moment controls the L² norm. -/
  near_moment : ∀ A : ℝ, coreGap ≤ orthogonalFloor-groundEnergy → 0 ≤ A → coreM4 ≤ A^2 →
    ∀ (i : Fin 2) (r : ℝ), 0 < r → nearNorm i r ≤ 3*A/r^3
  /-- On |xᵢ| > r/2 use |xᵢ|² ≤ 2|xᵢ|³/r and translated Hardy on |xᵢ|³Φ. -/
  far_hardy : ∀ G : ℝ, coreGap ≤ orthogonalFloor-groundEnergy →
    0 ≤ G → (9+2/ionGap)*coreM4 ≤ G^2 →
    ∀ (i : Fin 2) (r : ℝ), 0 < r → farNorm i r ≤ 6*G/r^3
  /-- Newton's inequality for the direct term, the P/Q Schur estimate and Dirichlet Hardy. -/
  dirichlet_hardy : ∀ d C r : ℝ, 0 ≤ d → dipoleSquared ≤ d^2 →
    (∀ s : ℝ, 0 < s → remainderNorm s ≤ C/s^3) → 0 < r → 0 < coreGap-2/r →
    (1/8-directCost r-(d+C/r)^2/(r^2*(coreGap-2/r)))/r^2 ≤ exteriorSurplus r

theorem excited_floor (M : NeutralCoreEstimates) : -35/16 ≤ M.orthogonalFloor := by
  rw [← shell_floors_exact.2.2.2]
  obtain ⟨_,_,h2,hp,hT,h3⟩ := shell_compressions_exact
  exact M.shell_minmax h2 hp hT h3 fun t _ ht =>
    (by norm_num : (0:ℝ) ≤ 1/225).trans (block_schur_uniform t ht)

theorem odd_gap_lower (M : NeutralCoreEstimates) : coreGap ≤ M.orthogonalFloor-M.groundEnergy :=
  trial_gap_exact.1 ▸ sub_le_sub (excited_floor M) M.ritz

theorem odd_gap_gt (M : NeutralCoreEstimates) : 715936/1000000 < M.orthogonalFloor-M.groundEnergy :=
  trial_gap_exact.2.2.trans_le (odd_gap_lower M)

private theorem dipole_bound (M : NeutralCoreEstimates) {L d : ℝ} (hL : L ≤ M.groundEnergy)
    (hd : 0 ≤ d) (h : 2*infidelity L/(2-infidelity L) ≤ d^2) : M.dipoleSquared ≤ dipUpper d :=
  M.overlap L d _ _ hL (hL.trans (M.ritz.trans_eq he_trial_energy_exact)) (odd_gap_lower M)
    hd h (by norm_num) overlap_certificates.2.2.2.2.1 (by norm_num) overlap_certificates.2.2.2.2.2

private theorem alpha_bound (M : NeutralCoreEstimates) {d : ℝ} (hd : M.dipoleSquared ≤ dipUpper d) :
    M.polarizability ≤ 2*dipUpper d/coreGap := by
  apply (M.resolvent (odd_gap_lower M)).trans
  gcongr
  exact (by norm_num : (0:ℝ) < 715936/1000000).trans trial_gap_exact.2.2 |>.le

theorem polarizability_sum_rule (M : NeutralCoreEstimates) : M.polarizability ≤ 2/coreGap^2 := by
  have hg : 0 < coreGap := (by norm_num : (0:ℝ) < 715936/1000000).trans trial_gap_exact.2.2
  apply (M.resolvent (odd_gap_lower M)).trans
  calc
    2*M.dipoleSquared/coreGap ≤ 2*(1/coreGap)/coreGap := by
      gcongr
      exact M.dipole_sum_rule (odd_gap_lower M)
    _ = 2/coreGap^2 := by ring

theorem polarizability_temple (M : NeutralCoreEstimates) : M.polarizability < 264627/100000 := by
  apply (alpha_bound M (dipole_bound M (M.compact_temple (excited_floor M))
    (by norm_num) overlap_certificates.2.2.2.1)).trans_lt
  rw [dipole_certificates.2.2.2.1]
  norm_num

theorem polarizability_bazley (M : NeutralCoreEstimates) (hB : bazleyFloor ≤ M.groundEnergy) :
    M.polarizability < 2364153/1000000 := by
  apply (alpha_bound M (dipole_bound M hB (by norm_num) overlap_certificates.2.1)).trans_lt
  rw [dipole_certificates.2.2.1]
  norm_num

theorem multipole_remainder (M : NeutralCoreEstimates) (r : ℝ) (hr : 0 < r) :
    M.remainderNorm r ≤ (739047/5000)/r^3 := by
  have hn := M.near_moment (6401/2000) (odd_gap_lower M) (by norm_num) exterior_certificates.2.2.1
  have hf := M.far_hardy (26793/2500) (odd_gap_lower M) (by norm_num) exterior_certificates.2.2.2.1
  apply (M.remainder_triangle r hr).trans
  apply (add_le_add (add_le_add (add_le_add (hn 0 r hr) (hf 0 r hr)) (hn 1 r hr)) (hf 1 r hr)).trans_eq
  ring

theorem hardy_exterior_margin (M : NeutralCoreEstimates) (hB : bazleyFloor ≤ M.groundEnergy)
    (r : ℝ) (hr : 25 ≤ r) : (623/100000)/r^2 < M.exteriorSurplus r := by
  have hr0 : 0 < r := by linarith
  have hgap : 0 < coreGap-2/25 := by norm_num [coreGap,coreMean]
  have hgr : coreGap-2/25 ≤ coreGap-2/r := by gcongr
  have hD : directCost r ≤ directCost 25 := by
    unfold directCost
    have hM : 0 ≤ coreM4 := by norm_num [coreM4,coreM2,coreGap,coreMean]
    gcongr
  have hS : schurCost r ≤ schurCost 25 := by
    unfold schurCost
    apply div_le_div₀ (by positivity) _ (mul_pos (by norm_num) hgap) _
    · gcongr
    · exact mul_le_mul (by gcongr) hgr hgap.le (sq_nonneg r)
  have h25 : (623/100000:ℝ) < 1/8-directCost 25-schurCost 25 := by
    norm_num [directCost,schurCost,coreM4,coreM2,coreGap,coreMean]
  apply lt_of_lt_of_le _ (M.dirichlet_hardy (23/25) (739047/5000) r (by norm_num)
    ((dipole_bound M hB (by norm_num) overlap_certificates.2.1).trans exterior_certificates.2.2.2.2.1)
    (multipole_remainder M) hr0 (hgap.trans_le hgr))
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos hr0)
  change 623/100000 < 1/8-directCost r-schurCost r
  linarith

end
end W4Ionization.HeliumSharp
