import Mathlib

/-!
# Core–outer `r^p`-weight necessary condition for the atomic ionization obstruction

This file formalizes the structural obstruction used by the W4 analysis of sublinear
ionization of light atoms.

Main objects:

* `IsSphereConfig m ω`: a non-degenerate configuration of `m` pairwise-distinct unit
  vectors.  Pairwise distinctness removes the `0⁻¹ = 0` artefact of the naive real-valued
  Thomson energy.
* `pairCoulomb ω`: the pairwise (normalised) Coulomb energy `∑_{i<j} 1/|ω_i - ω_j|`
  on the unit sphere.
* `thomsonEnergy m`: the infimum of the pairwise Coulomb energy over all
  unit-sphere configurations (the classical Thomson energy).

Main results:

* `sum_sq_dist_unit_sphere`: the exact mean-square distance identity
  `∑_{i<j} |ω_i - ω_j|² = m² - |∑_i ω_i|²`.
* `pairCoulomb_jensen_lower`: the Jensen / Cauchy–Schwarz lower bound
  `(m(m-1)/2)³ ≤ m² · (pairCoulomb ω)²`.
* `coreOuter_rpow_identity`: the exact core–outer `r^p`-weight leading-order identity at
  common outer radius `R`.
* concrete witnesses: the equilateral triangle (`m = 3`), the regular tetrahedron
  (`m = 4`) and the resulting numerical cliffs, plus `thomsonEnergy 3 = √3`,
  `thomsonEnergy 4 ≤ 3√6/2 < 4` and `2 · thomsonEnergy 5 > 1264/100`.

* `coreOuter_rpow_necessary`: a uniform lower bound for the full energy forces the
  Thomson inequality for each core size when `p > 1`.
-/

namespace W4Ionization.Obstructions

noncomputable section

open scoped InnerProductSpace

/-- Three-dimensional Euclidean position space. -/
abbrev Pos3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean vector with coordinates `(a, b, c)`. -/
def v3 (a b c : ℝ) : Pos3 := WithLp.toLp 2 ![a, b, c]

/-! ## Spherical Coulomb–Thomson energy -/

/-- A non-degenerate unit-sphere configuration: `m` pairwise-distinct unit vectors. -/
def IsSphereConfig (m : ℕ) (ω : Fin m → Pos3) : Prop :=
  (∀ i, ‖ω i‖ = 1) ∧ Function.Injective ω

/-- The pairwise (normalised) Coulomb energy, counting each unordered pair once. -/
def pairCoulomb {m : ℕ} (ω : Fin m → Pos3) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then (dist (ω i) (ω j))⁻¹ else 0

/-- The Thomson energy: the infimum of the pairwise Coulomb energy over unit-sphere configs. -/
def thomsonEnergy (m : ℕ) : ℝ :=
  sInf (pairCoulomb '' {ω : Fin m → Pos3 | IsSphereConfig m ω})

/-- The pairwise Coulomb energy is non-negative. -/
theorem pairCoulomb_nonneg {m : ℕ} (ω : Fin m → Pos3) : 0 ≤ pairCoulomb ω := by
  unfold pairCoulomb
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with h
  · exact inv_nonneg.mpr dist_nonneg
  · exact le_rfl

/-- A doubly-indexed sum of a symmetric, diagonal-vanishing function equals twice the
upper-triangular sum. -/
theorem sum_lt_pair {m : ℕ} (g : Fin m → Fin m → ℝ) (hsym : ∀ i j, g i j = g j i)
    (hdiag : ∀ i, g i i = 0) :
    ∑ i, ∑ j, g i j = 2 * ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have key : ∀ i j : Fin m, g i j
      = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h' : ¬ j < i := not_lt.mpr h.le
      simp [h, h']
    · subst h
      simp [hdiag]
    · have h' : ¬ i < j := not_lt.mpr h.le
      simp [h, h']
  have hcomm : ∑ i, ∑ j, (if j < i then g i j else 0)
      = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm (f := fun i j => if j < i then g i j else 0)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [h, hsym b a]
    · subst h; simp
    · have h' : ¬ a < b := not_lt.mpr h.le
      simp [h']
  have hsplit : ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0))
      = (∑ i, ∑ j, (if i < j then g i j else 0))
        + (∑ i, ∑ j, (if j < i then g i j else 0)) := by
    simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, g i j
      = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
  rw [h1, hsplit, hcomm]
  ring

/-- Squared norm of a sum equals the double inner-product sum. -/
theorem inner_sum_sum {m : ℕ} (ω : Fin m → Pos3) :
    ‖∑ i, ω i‖ ^ 2 = ∑ i, ∑ j, ⟪ω i, ω j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]

/-! ## The exact mean-square distance identity -/

/-- **Mean-square distance identity** on the unit sphere. -/
theorem sum_sq_dist_unit_sphere {m : ℕ} (ω : Fin m → Pos3) (hunit : ∀ i, ‖ω i‖ = 1) :
    ∑ i, ∑ j, (if i < j then ‖ω i - ω j‖ ^ 2 else 0) = (m : ℝ) ^ 2 - ‖∑ i, ω i‖ ^ 2 := by
  have hpt : ∀ i j : Fin m, ‖ω i - ω j‖ ^ 2 = 2 - 2 * ⟪ω i, ω j⟫_ℝ := by
    intro i j
    rw [norm_sub_sq_real, hunit i, hunit j]; ring
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m, (2 - 2 * ⟪ω i, ω j⟫_ℝ))
        = (m : ℝ) * 2 - 2 * ∑ j, ⟪ω i, ω j⟫_ℝ := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
  have hfull1 : ∑ i : Fin m, ∑ j : Fin m, ‖ω i - ω j‖ ^ 2
      = ∑ i : Fin m, ((m : ℝ) * 2 - 2 * ∑ j, ⟪ω i, ω j⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.sum_congr rfl fun j _ => hpt i j).trans (hrow i)
  have hfull2 : ∑ i : Fin m, ((m : ℝ) * 2 - 2 * ∑ j, ⟪ω i, ω j⟫_ℝ)
      = (m : ℝ) * ((m : ℝ) * 2) - 2 * ∑ i, ∑ j, ⟪ω i, ω j⟫_ℝ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hfull : ∑ i : Fin m, ∑ j : Fin m, ‖ω i - ω j‖ ^ 2
      = 2 * (m : ℝ) ^ 2 - 2 * ‖∑ i, ω i‖ ^ 2 := by
    rw [hfull1, hfull2, inner_sum_sum]; ring
  have hsym : ∀ i j : Fin m, ‖ω i - ω j‖ ^ 2 = ‖ω j - ω i‖ ^ 2 := fun i j => by
    rw [norm_sub_rev]
  have hdiag : ∀ i : Fin m, ‖ω i - ω i‖ ^ 2 = 0 := by intro i; simp
  have hgoal := hfull
  rw [sum_lt_pair (fun i j => ‖ω i - ω j‖ ^ 2) hsym hdiag] at hgoal
  linarith

/-! ## Cauchy–Schwarz lower bound on the pairwise Coulomb energy -/

/-- The finset of ordered pairs `i < j`. -/
def pairFinset (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem mem_pairFinset {m : ℕ} {p : Fin m × Fin m} :
    p ∈ pairFinset m ↔ p.1 < p.2 := by
  simp [pairFinset]

/-- A sum over the upper-triangular finset as an iterated `if i < j` sum. -/
theorem sum_pairFinset {m : ℕ} (F : Fin m × Fin m → ℝ) :
    ∑ p ∈ pairFinset m, F p = ∑ i : Fin m, ∑ j : Fin m, (if i < j then F (i, j) else 0) := by
  rw [pairFinset, Finset.sum_filter, Fintype.sum_prod_type]

/-- `pairCoulomb` as a sum over the upper-triangular finset. -/
theorem pairCoulomb_eq_pairFinset {m : ℕ} (ω : Fin m → Pos3) :
    pairCoulomb ω = ∑ p ∈ pairFinset m, (dist (ω p.1) (ω p.2))⁻¹ := by
  rw [pairCoulomb]
  exact (sum_pairFinset (fun p => (dist (ω p.1) (ω p.2))⁻¹)).symm

/-- The mean-square distance bound over the upper-triangular finset. -/
theorem sum_sq_dist_le {m : ℕ} (ω : Fin m → Pos3) (hunit : ∀ i, ‖ω i‖ = 1) :
    ∑ p ∈ pairFinset m, (dist (ω p.1) (ω p.2)) ^ 2 ≤ (m : ℝ) ^ 2 := by
  have h := sum_sq_dist_unit_sphere ω hunit
  have h' : ∑ i : Fin m, ∑ j : Fin m, (if i < j then (dist (ω i) (ω j)) ^ 2 else 0)
      = (m : ℝ) ^ 2 - ‖∑ i, ω i‖ ^ 2 := by
    simpa only [dist_eq_norm] using h
  rw [← sum_pairFinset (fun p => (dist (ω p.1) (ω p.2)) ^ 2)] at h'
  nlinarith [sq_nonneg ‖∑ i, ω i‖]

/-- `2 · #{(i,j) : i < j} = m(m-1)`. -/
theorem two_mul_card_pairFinset (m : ℕ) :
    2 * ∑ _ ∈ pairFinset m, (1 : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := by
  have hS : ∑ _ ∈ pairFinset m, (1 : ℝ)
      = ∑ i : Fin m, ∑ j : Fin m, (if i < j then (1 : ℝ) else 0) :=
    sum_pairFinset (fun _ => (1 : ℝ))
  rw [hS]
  have hone : ∀ i : Fin m, (∑ j : Fin m, (if i = j then (1 : ℝ) else 0)) = 1 := by
    intro i
    simp
  have hdiagsum : ∀ i : Fin m,
      (∑ j : Fin m, (if i = j then (0 : ℝ) else 1)) = (m : ℝ) - 1 := by
    intro i
    have hsplit : (∑ j : Fin m, (if i = j then (0 : ℝ) else 1))
        = (∑ j : Fin m, (1 : ℝ)) - ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
    rw [hsplit, hone i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hmain : (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else 1))
      = (m : ℝ) ^ 2 - (m : ℝ) := by
    have hstep : (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else 1))
        = ∑ i : Fin m, ((m : ℝ) - 1) := Finset.sum_congr rfl fun i _ => hdiagsum i
    rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsym : ∀ i j : Fin m, (if i = j then (0 : ℝ) else 1) = (if j = i then (0 : ℝ) else 1) := by
    intro i j; by_cases h : i = j <;> simp [h, eq_comm]
  have hdiag : ∀ i : Fin m, (if i = i then (0 : ℝ) else 1) = 0 := by intro i; simp
  have hpair := sum_lt_pair (fun i j => if i = j then (0 : ℝ) else 1) hsym hdiag
  have hgd : ∀ i j : Fin m,
      (if i < j then (if i = j then (0 : ℝ) else 1) else 0)
        = (if i < j then (1 : ℝ) else 0) := by
    intro i j
    by_cases h : i < j
    · have hne : i ≠ j := ne_of_lt h
      simp [h, hne]
    · simp [h]
  simp only [hgd] at hpair
  rw [hmain] at hpair
  exact hpair.symm

/-- **Jensen / Cauchy–Schwarz lower bound**, abstract cardinality form. -/
theorem pairCoulomb_sq_lower {m : ℕ} (hm : 2 ≤ m) (ω : Fin m → Pos3)
    (hunit : ∀ i, ‖ω i‖ = 1) (hinj : Function.Injective ω) :
    (∑ _ ∈ pairFinset m, (1 : ℝ)) ^ 3
      ≤ (m : ℝ) ^ 2 * (pairCoulomb ω) ^ 2 := by
  set d : Fin m × Fin m → ℝ := fun p => dist (ω p.1) (ω p.2) with hddef
  have hd : ∀ p ∈ pairFinset m, 0 < d p := by
    intro p hp
    rw [mem_pairFinset] at hp
    rw [hddef, dist_pos]
    exact fun h => (ne_of_lt hp) (hinj h)
  have hdnonneg : ∀ p ∈ pairFinset m, 0 ≤ d p := fun p hp => (hd p hp).le
  set N : ℝ := ∑ _ ∈ pairFinset m, (1 : ℝ) with hNdef
  set S1 : ℝ := ∑ p ∈ pairFinset m, d p with hS1def
  set S2 : ℝ := ∑ p ∈ pairFinset m, (d p) ^ 2 with hS2def
  set P : ℝ := ∑ p ∈ pairFinset m, (d p)⁻¹ with hPdef
  have hNnonneg : 0 ≤ N := Finset.sum_nonneg fun p _ => zero_le_one
  have hS1nonneg : 0 ≤ S1 := Finset.sum_nonneg hdnonneg
  have hPnonneg : 0 ≤ P := Finset.sum_nonneg fun p hp => inv_nonneg.mpr (hdnonneg p hp)
  have hcs1 : N ^ 2 ≤ S1 * P := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (pairFinset m)
      (fun p => Real.sqrt (d p)) (fun p => (Real.sqrt (d p))⁻¹)
    rw [hNdef, hS1def, hPdef]
    have h1 : (∑ p ∈ pairFinset m, Real.sqrt (d p) * (Real.sqrt (d p))⁻¹)
        = ∑ p ∈ pairFinset m, (1 : ℝ) :=
      Finset.sum_congr rfl fun p hp =>
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hd p hp)))
    have h2 : (∑ p ∈ pairFinset m, (Real.sqrt (d p)) ^ 2)
        = ∑ p ∈ pairFinset m, d p :=
      Finset.sum_congr rfl fun p hp => Real.sq_sqrt (hdnonneg p hp)
    have h3 : (∑ p ∈ pairFinset m, ((Real.sqrt (d p))⁻¹) ^ 2)
        = ∑ p ∈ pairFinset m, (d p)⁻¹ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [inv_pow, Real.sq_sqrt (hdnonneg p hp)]
    rw [← h1, ← h2, ← h3]
    exact h
  have hcs2 : S1 ^ 2 ≤ S2 * N := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (pairFinset m) (fun p => d p) (fun _ => (1 : ℝ))
    rw [hS1def, hS2def, hNdef]
    have h1 : (∑ p ∈ pairFinset m, d p * 1) = ∑ p ∈ pairFinset m, d p := by simp
    have h2 : (∑ p ∈ pairFinset m, (1 : ℝ) ^ 2) = ∑ p ∈ pairFinset m, (1 : ℝ) := by simp
    rw [← h1, ← h2]
    exact h
  have hS2le : S2 ≤ (m : ℝ) ^ 2 := by
    rw [hS2def, hddef]
    exact sum_sq_dist_le ω hunit
  have hS1sq : S1 ^ 2 ≤ (m : ℝ) ^ 2 * N :=
    calc S1 ^ 2 ≤ S2 * N := hcs2
      _ ≤ (m : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_right hS2le hNnonneg
  have h4 : N ^ 4 ≤ (m : ℝ) ^ 2 * N * P ^ 2 := by
    calc N ^ 4 = (N ^ 2) ^ 2 := by ring
      _ ≤ (S1 * P) ^ 2 := by nlinarith [hcs1, hNnonneg, hS1nonneg, hPnonneg]
      _ = S1 ^ 2 * P ^ 2 := by ring
      _ ≤ ((m : ℝ) ^ 2 * N) * P ^ 2 := mul_le_mul_of_nonneg_right hS1sq (sq_nonneg P)
      _ = (m : ℝ) ^ 2 * N * P ^ 2 := by ring
  have hNpos : 0 < N := by
    rw [hNdef, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hne : (pairFinset m).Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [mem_pairFinset]
    have : 0 < (pairFinset m).card := Finset.card_pos.mpr hne
    exact_mod_cast this
  have hN3 : N ^ 3 ≤ (m : ℝ) ^ 2 * P ^ 2 := by
    have hmul : N * N ^ 3 ≤ N * ((m : ℝ) ^ 2 * P ^ 2) := by
      have hN4 : N * N ^ 3 = N ^ 4 := by ring
      rw [hN4]
      calc N ^ 4 ≤ (m : ℝ) ^ 2 * N * P ^ 2 := h4
        _ = N * ((m : ℝ) ^ 2 * P ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hNpos
  have hPeq : P = pairCoulomb ω := by
    rw [hPdef, hddef]
    exact (pairCoulomb_eq_pairFinset ω).symm
  rw [hPeq] at hN3
  exact hN3

/-- **Jensen / Cauchy–Schwarz lower bound on the Thomson energy**, concrete form. -/
theorem pairCoulomb_jensen_lower {m : ℕ} (hm : 2 ≤ m) (ω : Fin m → Pos3)
    (h : IsSphereConfig m ω) :
    ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 3 ≤ (m : ℝ) ^ 2 * (pairCoulomb ω) ^ 2 := by
  obtain ⟨hunit, hinj⟩ := h
  have hbase := pairCoulomb_sq_lower hm ω hunit hinj
  have hcard : ∑ _ ∈ pairFinset m, (1 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have h2 := two_mul_card_pairFinset m
    nlinarith
  rwa [hcard] at hbase

/-- Squared-root form of the Jensen bound. -/
theorem sqrt_bound {m : ℕ} (hm : 2 ≤ m) (ω : Fin m → Pos3) (h : IsSphereConfig m ω) :
    Real.sqrt (((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 3 / (m : ℝ) ^ 2) ≤ pairCoulomb ω := by
  have hP := pairCoulomb_nonneg ω
  have hsq := pairCoulomb_jensen_lower hm ω h
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  rw [show pairCoulomb ω = Real.sqrt ((pairCoulomb ω) ^ 2) from (Real.sqrt_sq hP).symm]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ hmpos]
  linarith [sq_nonneg (pairCoulomb ω)]

/-! ## Core–outer `r^p`-weight leading-order identity -/

/-- **Core–outer `r^p`-weight identity.**  For `m` outer electrons at common radius `R`
with unit directions `ω` and radial weight `r^p`, the weighted energy minus the
`(Z - k)`-fold `r^{p-1}` potential equals `R^{p-1}` times the sphere functional.

Uniform boundedness below as `R → ∞` therefore forces `2 · pairCoulomb ω ≥ m (Z - k)`. -/
theorem coreOuter_rpow_identity {m : ℕ} (p R Z k : ℝ) (hR : 0 < R)
    (ω : Fin m → Pos3) (hunit : ∀ i, ‖ω i‖ = 1) :
    (∑ i : Fin m, ∑ j : Fin m, if i < j then
        ((‖R • ω i‖ ^ p + ‖R • ω j‖ ^ p) / ‖R • ω i - R • ω j‖) else 0)
      - (Z - k) * (∑ i : Fin m, ‖R • ω i‖ ^ (p - 1))
    = R ^ (p - 1) * (2 * pairCoulomb ω - (m : ℝ) * (Z - k)) := by
  have hn : ∀ i : Fin m, ‖R • ω i‖ = R := by
    intro i
    rw [norm_smul, hunit i, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hd : ∀ i j : Fin m, ‖R • ω i - R • ω j‖ = R * dist (ω i) (ω j) := by
    intro i j
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, dist_eq_norm]
  have hpow : R ^ p = R ^ (p - 1) * R := by
    nth_rw 1 [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hR, Real.rpow_one]
  set Rp := R ^ (p - 1) with hRpdef
  have hterm : ∀ i j : Fin m,
      (if i < j then ((‖R • ω i‖ ^ p + ‖R • ω j‖ ^ p) / ‖R • ω i - R • ω j‖) else 0)
        = 2 * Rp * (if i < j then (dist (ω i) (ω j))⁻¹ else 0) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      rw [hn i, hn j, hd i j, hpow]
      by_cases hd0 : dist (ω i) (ω j) = 0
      · simp [hd0]
      · field_simp
        ring
    · simp only [hij, ite_false, mul_zero]
  have hE : (∑ i : Fin m, ∑ j : Fin m, if i < j then
        ((‖R • ω i‖ ^ p + ‖R • ω j‖ ^ p) / ‖R • ω i - R • ω j‖) else 0)
      = 2 * Rp * pairCoulomb ω := by
    rw [pairCoulomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm i j
  have hsum2 : (∑ i : Fin m, ‖R • ω i‖ ^ (p - 1)) = (m : ℝ) * Rp := by
    simp only [hn]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hE, hsum2]
  ring

/-! ## Canonical non-empty sphere configurations -/

/-- A canonical unit vector family with distinct slopes, giving a valid configuration for
every `m`. -/
def rayVec (m : ℕ) : Fin m → Pos3 :=
  fun i => v3 ((Real.sqrt (1 + (i : ℝ) ^ 2))⁻¹)
    ((i : ℝ) / Real.sqrt (1 + (i : ℝ) ^ 2)) 0

theorem rayVec_norm (m : ℕ) (i : Fin m) : ‖rayVec m i‖ = 1 := by
  have hsq : ‖rayVec m i‖ ^ 2 = 1 := by
    simp only [rayVec]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [v3]
    have hc : (Real.sqrt (1 + (i : ℝ) ^ 2)) ^ 2 = 1 + (i : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcne : Real.sqrt (1 + (i : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
    nlinarith [hc]
  nlinarith [norm_nonneg (rayVec m i), hsq]

theorem rayVec_injective (m : ℕ) : Function.Injective (rayVec m) := by
  intro i j hij
  have h0 : (Real.sqrt (1 + (i : ℝ) ^ 2))⁻¹ = (Real.sqrt (1 + (j : ℝ) ^ 2))⁻¹ := by
    have hcoord := congrArg (fun v : Pos3 => v (0 : Fin 3)) hij
    simpa [rayVec, v3] using hcoord
  rw [inv_inj] at h0
  have hsq : (i : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
    have := (Real.sqrt_inj (by positivity) (by positivity)).mp h0
    linarith
  apply Fin.ext
  have hreal : (i : ℝ) = (j : ℝ) := by
    nlinarith [hsq, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  exact_mod_cast hreal

theorem rayVec_isSphereConfig (m : ℕ) : IsSphereConfig m (rayVec m) :=
  ⟨rayVec_norm m, rayVec_injective m⟩

theorem thomsonEnergy_nonempty (m : ℕ) :
    (pairCoulomb '' {ω : Fin m → Pos3 | IsSphereConfig m ω}).Nonempty :=
  ⟨_, rayVec m, rayVec_isSphereConfig m, rfl⟩

/-! ## Infimum bounds -/

theorem bddBelow_thomson (m : ℕ) :
    BddBelow (pairCoulomb '' {ω : Fin m → Pos3 | IsSphereConfig m ω}) :=
  ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact pairCoulomb_nonneg ω⟩

theorem thomsonEnergy_le {m : ℕ} {ω : Fin m → Pos3} (h : IsSphereConfig m ω) :
    thomsonEnergy m ≤ pairCoulomb ω :=
  csInf_le (bddBelow_thomson m) ⟨ω, h, rfl⟩

theorem thomsonEnergy_ge {m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 3 / (m : ℝ) ^ 2) ≤ thomsonEnergy m := by
  refine le_csInf (thomsonEnergy_nonempty m) ?_
  rintro _ ⟨ω, h, rfl⟩
  exact sqrt_bound hm ω h

/-! ## Concrete witnesses -/

/-- Vertices of an equilateral triangle inscribed in the unit circle `z = 0`. -/
def triVec : Fin 3 → Pos3 :=
  ![v3 1 0 0, v3 (-1 / 2) (Real.sqrt 3 / 2) 0, v3 (-1 / 2) (-(Real.sqrt 3 / 2)) 0]

/-- Vertices of a regular tetrahedron inscribed in the unit sphere. -/
def tetVec : Fin 4 → Pos3 :=
  ![v3 (Real.sqrt 3 / 3) (Real.sqrt 3 / 3) (Real.sqrt 3 / 3),
    v3 (Real.sqrt 3 / 3) (-(Real.sqrt 3 / 3)) (-(Real.sqrt 3 / 3)),
    v3 (-(Real.sqrt 3 / 3)) (Real.sqrt 3 / 3) (-(Real.sqrt 3 / 3)),
    v3 (-(Real.sqrt 3 / 3)) (-(Real.sqrt 3 / 3)) (Real.sqrt 3 / 3)]

lemma triVec_norm (i : Fin 3) : ‖triVec i‖ = 1 := by
  have h : ∀ j : Fin 3, ‖triVec j‖ ^ 2 = 1 := by
    intro j
    fin_cases j <;> rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] <;>
      simp [triVec, v3] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have := h i
  nlinarith [norm_nonneg (triVec i), this]

lemma triVec_dist (i j : Fin 3) (hij : i ≠ j) : dist (triVec i) (triVec j) = Real.sqrt 3 := by
  have hsq : dist (triVec i) (triVec j) ^ 2 = 3 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
         simp [triVec, v3] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  rw [← hsq, Real.sqrt_sq (dist_nonneg)]

theorem triVec_issphere : IsSphereConfig 3 triVec := by
  refine ⟨triVec_norm, ?_⟩
  intro i j hij
  by_contra hne
  have hd := triVec_dist i j hne
  rw [hij, dist_self] at hd
  have h0 : (0 : ℝ) = Real.sqrt 3 := hd
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem pairFinset_three : pairFinset 3 = ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  decide

/-- The pairwise Coulomb energy of the equilateral triangle is `√3`. -/
theorem triVec_pairCoulomb : pairCoulomb triVec = Real.sqrt 3 := by
  rw [pairCoulomb_eq_pairFinset, pairFinset_three]
  have h01 : dist (triVec 0) (triVec 1) = Real.sqrt 3 := triVec_dist 0 1 (by decide)
  have h02 : dist (triVec 0) (triVec 2) = Real.sqrt 3 := triVec_dist 0 2 (by decide)
  have h12 : dist (triVec 1) (triVec 2) = Real.sqrt 3 := triVec_dist 1 2 (by decide)
  simp [h01, h02, h12]
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- `thomsonEnergy 3 = √3`. -/
theorem thomsonEnergy_three : thomsonEnergy 3 = Real.sqrt 3 := by
  apply le_antisymm
  · rw [← triVec_pairCoulomb]
    exact thomsonEnergy_le triVec_issphere
  · have h := thomsonEnergy_ge (m := 3) (by norm_num)
    have hval : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / 2) ^ 3 / (((3 : ℕ) : ℝ)) ^ 2
        = (3 : ℝ) := by norm_num
    rw [hval] at h
    simpa using h

/-- The `m = 3` core–outer cliff: `2 · thomsonEnergy 3 - 3 = 2√3 - 3 > 0`. -/
theorem coreOuter_triangle_cliff : 0 < 2 * thomsonEnergy 3 - 3 := by
  rw [thomsonEnergy_three]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma tetVec_norm (i : Fin 4) : ‖tetVec i‖ = 1 := by
  have h : ∀ j : Fin 4, ‖tetVec j‖ ^ 2 = 1 := by
    intro j
    fin_cases j <;> rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] <;>
      simp [tetVec, v3] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have := h i
  nlinarith [norm_nonneg (tetVec i), this]

lemma tetVec_ne : ∀ i j : Fin 4, i ≠ j → tetVec i ≠ tetVec j := by
  intro i j hij h
  have h0 := congrArg (fun v : Pos3 => v (0 : Fin 3)) h
  have h1 := congrArg (fun v : Pos3 => v (1 : Fin 3)) h
  have h2 := congrArg (fun v : Pos3 => v (2 : Fin 3)) h
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [tetVec, v3] at h0 h1 h2
       nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)])

lemma tetVec_dist_sq (i j : Fin 4) (hij : i ≠ j) : dist (tetVec i) (tetVec j) ^ 2 = 8 / 3 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
       simp [tetVec, v3]
       nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])

theorem tetVec_issphere : IsSphereConfig 4 tetVec :=
  ⟨tetVec_norm, fun _ _ h => by_contra fun hne => tetVec_ne _ _ hne h⟩

theorem pairFinset_four :
    pairFinset 4 = ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- The pairwise Coulomb energy of the regular tetrahedron is `3√6/2`. -/
theorem tetVec_pairCoulomb : pairCoulomb tetVec = 3 * Real.sqrt 6 / 2 := by
  rw [pairCoulomb_eq_pairFinset, pairFinset_four]
  have hd : ∀ i j : Fin 4, i ≠ j → (dist (tetVec i) (tetVec j))⁻¹ = Real.sqrt 6 / 4 := by
    intro i j hij
    have hsq := tetVec_dist_sq i j hij
    have hval : dist (tetVec i) (tetVec j) = Real.sqrt (8 / 3) := by
      rw [← hsq, Real.sqrt_sq (dist_nonneg)]
    have hsqrt : Real.sqrt (8 / 3) = 2 * Real.sqrt 6 / 3 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    rw [hval, hsqrt]
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have e01 : (0 : Fin 4) ≠ 1 := by decide
  have e02 : (0 : Fin 4) ≠ 2 := by decide
  have e03 : (0 : Fin 4) ≠ 3 := by decide
  have e12 : (1 : Fin 4) ≠ 2 := by decide
  have e13 : (1 : Fin 4) ≠ 3 := by decide
  have e23 : (2 : Fin 4) ≠ 3 := by decide
  simp [hd 0 1 e01, hd 0 2 e02, hd 0 3 e03, hd 1 2 e12, hd 1 3 e13, hd 2 3 e23]
  ring

/-- `thomsonEnergy 4 ≤ 3√6/2 < 4`, the dianion tetrahedral cliff. -/
theorem thomsonEnergy_four_lt_four : thomsonEnergy 4 < 4 := by
  have hle : thomsonEnergy 4 ≤ 3 * Real.sqrt 6 / 2 := by
    rw [← tetVec_pairCoulomb]
    exact thomsonEnergy_le tetVec_issphere
  have h6 : Real.sqrt 6 < 8 / 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8 / 3)]
    norm_num
  nlinarith

/-- The `m = 4`, `k = Z - 2` tetrahedral cliff: `2 · thomsonEnergy 4 - 2·4 < 0`. -/
theorem coreOuter_tetrahedron_cliff : 2 * thomsonEnergy 4 - 4 * 2 < 0 := by
  have h := thomsonEnergy_four_lt_four
  linarith

/-- The `m = 5`, `Z = 5`, `k = 3` bound: `2 · thomsonEnergy 5 > 1264/100 > 10`. -/
theorem thomsonEnergy_five_lower : 2 * thomsonEnergy 5 > 1264 / 100 := by
  have h := thomsonEnergy_ge (m := 5) (by norm_num)
  have hval : (((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) / 2) ^ 3 / (((5 : ℕ) : ℝ)) ^ 2
      = (40 : ℝ) := by norm_num
  rw [hval] at h
  have h' : Real.sqrt 40 ≤ thomsonEnergy 5 := by simpa using h
  have h40 : (632 / 100 : ℝ) < Real.sqrt 40 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ## The full three-dimensional energy and its large-radius limit -/

open Filter Topology

/-- Weighted pair repulsion minus nuclear attraction for all particles. -/
def rpowWeightedEnergy (Z p : ℝ) {N : ℕ} (x : Fin N → Pos3) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    if i < j then (‖x i‖ ^ p + ‖x j‖ ^ p) / dist (x i) (x j) else 0) -
  Z * ∑ i : Fin N, ‖x i‖ ^ (p - 1)

/-- Keep the first k particles fixed and scale the last m along their rays. -/
def coreOuterConfig {k m : ℕ} (y : Fin k → Pos3) (ω : Fin m → Pos3) (R : ℝ) :
    Fin (k + m) → Pos3 := Fin.append y (fun j => R • ω j)

theorem coreOuterConfig_eventually_injective {k m : ℕ} {y : Fin k → Pos3}
    {ω : Fin m → Pos3} (hy : Function.Injective y) (hω : IsSphereConfig m ω) :
    ∀ᶠ R : ℝ in atTop, Function.Injective (coreOuterConfig y ω R) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_all.mpr (fun i => eventually_gt_atTop ‖y i‖)] with R hR hlarge
  refine Fin.append_injective_iff.mpr ⟨hy, ?_, ?_⟩
  · exact (smul_right_injective Pos3 hR.ne').comp hω.2
  · intro i j heq
    have h := congrArg norm heq
    change ‖y i‖ = ‖R • ω j‖ at h
    rw [norm_smul, hω.1 j, mul_one, Real.norm_eq_abs, abs_of_pos hR] at h
    exact (hlarge i).ne h

/-- Each mixed pair contributes one unit after scaling by the leading power. -/
theorem coreOuter_cross_tendsto {p : ℝ} (hp : 1 < p) (y ω : Pos3) (hω : ‖ω‖ = 1) :
    Tendsto (fun R : ℝ => (‖y‖ ^ p + R ^ p) / dist y (R • ω) / R ^ (p - 1))
      atTop (𝓝 1) := by
  have hn : Tendsto (fun R : ℝ => ‖y‖ ^ p / R ^ p + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := ‖y‖ ^ p)).div_atTop
      (tendsto_rpow_atTop (show 0 < p by linarith))).add_const 1
  have hd : Tendsto (fun R : ℝ => dist (R⁻¹ • y) ω) atTop (𝓝 1) := by
    have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [hω] using (hi.smul
      (tendsto_const_nhds (x := y))).dist (tendsto_const_nhds (x := ω))
  refine (show Tendsto (fun R : ℝ => (‖y‖ ^ p / R ^ p + 1) / dist (R⁻¹ • y) ω)
    atTop (𝓝 1) by simpa only [div_one] using! hn.div hd one_ne_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hdR : dist (R⁻¹ • y) ω = R⁻¹ * dist y (R • ω) := by
    have he : R⁻¹ • y - ω = R⁻¹ • (y - R • ω) := by
      rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      dist_eq_norm]
  rw [hdR, Real.rpow_sub hR, Real.rpow_one]
  by_cases h : dist y (R • ω) = 0
  · simp [h]
  · field_simp

private theorem energy_append {k m : ℕ} (Z p : ℝ) (y : Fin k → Pos3) (z : Fin m → Pos3) :
    rpowWeightedEnergy Z p (Fin.append y z) =
      rpowWeightedEnergy Z p y + rpowWeightedEnergy Z p z +
        ∑ i, ∑ j, (‖y i‖ ^ p + ‖z j‖ ^ p) / dist (y i) (z j) := by
  have hll (i j : Fin k) : i.castAdd m < j.castAdd m ↔ i < j := Iff.rfl
  have hlr (i : Fin k) (j : Fin m) : i.castAdd m < Fin.natAdd k j := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hrl (j : Fin m) (i : Fin k) := not_lt.mpr (hlr i j).le
  simp only [rpowWeightedEnergy, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    hll, hlr, hrl, Fin.natAdd_lt_natAdd_iff, ite_true, ite_false, Finset.sum_const_zero,
    Finset.sum_add_distrib]
  ring

/-- The full limit holds even before restricting to injective configurations. -/
theorem coreOuter_rpow_tendsto {Z p : ℝ} {k m : ℕ} (hp : 1 < p)
    (y : Fin k → Pos3) {ω : Fin m → Pos3} (hω : IsSphereConfig m ω) :
    Tendsto (fun R : ℝ => rpowWeightedEnergy Z p (coreOuterConfig y ω R) / R ^ (p - 1))
      atTop (𝓝 (2 * pairCoulomb ω - (m : ℝ) * (Z - k))) := by
  have hc := (tendsto_const_nhds (x := rpowWeightedEnergy Z p y)).div_atTop
    (tendsto_rpow_atTop (sub_pos.mpr hp))
  have hx : Tendsto (fun R : ℝ => ∑ i, ∑ j,
      (‖y i‖ ^ p + R ^ p) / dist (y i) (R • ω j) / R ^ (p - 1))
      atTop (𝓝 (∑ _ : Fin k, ∑ _ : Fin m, (1 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      coreOuter_cross_tendsto hp (y i) (ω j) (hω.1 j)
  have h := (hc.add_const (2 * pairCoulomb ω - (m : ℝ) * Z)).add hx
  rw [show (0 : ℝ) + (2 * pairCoulomb ω - (m : ℝ) * Z) +
      (∑ _ : Fin k, ∑ _ : Fin m, (1 : ℝ)) =
      2 * pairCoulomb ω - (m : ℝ) * (Z - k) by simp; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hout : rpowWeightedEnergy Z p (fun j => R • ω j) =
      R ^ (p - 1) * (2 * pairCoulomb ω - (m : ℝ) * Z) := by
    simpa only [rpowWeightedEnergy, dist_eq_norm, sub_zero] using
      coreOuter_rpow_identity p R Z 0 hR ω hω.1
  have hn (j : Fin m) : ‖R • ω j‖ = R := by
    rw [norm_smul, hω.1, mul_one, Real.norm_of_nonneg hR.le]
  simp only [coreOuterConfig, energy_append, hout, hn, add_div, Finset.sum_div,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hR (p - 1)).ne']

/-- Any uniform lower bound forces the Thomson inequality for each core size. -/
theorem coreOuter_rpow_necessary {Z p : ℝ} {k m : ℕ} (hp : 1 < p)
    {C : ℝ}
    (hbound : ∀ x : Fin (k + m) → Pos3, Function.Injective x →
      C ≤ rpowWeightedEnergy Z p x) :
    (m : ℝ) * (Z - k) ≤ 2 * thomsonEnergy m := by
  rw [mul_comm (2 : ℝ), ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_csInf (thomsonEnergy_nonempty m) ?_
  rintro _ ⟨ω, hω, rfl⟩
  have hC := (tendsto_const_nhds (x := C)).div_atTop (tendsto_rpow_atTop (sub_pos.mpr hp))
  have hlim := coreOuter_rpow_tendsto (Z := Z) hp (rayVec k) hω
  have h : 0 ≤ 2 * pairCoulomb ω - (m : ℝ) * (Z - k) := by
    refine le_of_tendsto_of_tendsto hC hlim ?_
    filter_upwards [coreOuterConfig_eventually_injective (rayVec_injective k) hω,
      eventually_gt_atTop (0 : ℝ)] with R hinj hR
    exact div_le_div_of_nonneg_right (hbound _ hinj) (Real.rpow_nonneg hR.le _)
  linarith

/-- Four outer particles in tetrahedral directions rule out a dianion lower bound. -/
theorem coreOuter_dianion_no_lower_bound {Z p : ℝ} {k : ℕ} (hp : 1 < p)
    (hZ : Z - k = 2) :
    ¬ ∃ C : ℝ, ∀ x : Fin (k + 4) → Pos3, Function.Injective x →
      C ≤ rpowWeightedEnergy Z p x := by
  rintro ⟨C, hC⟩
  have h := coreOuter_rpow_necessary (k := k) (m := 4) hp hC
  rw [hZ] at h
  norm_num at h
  linarith [thomsonEnergy_four_lt_four]

end

end W4Ionization.Obstructions
