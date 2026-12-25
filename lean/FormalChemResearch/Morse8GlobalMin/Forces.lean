module

public import FormalChemResearch.Morse8GlobalMin.Attainment

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Energy derivatives, loads, stationarity and virial identities -/

section General

variable {n : ℕ}

def Stationary {d N : ℕ} (f : Common.Config d N → ℝ) (X : Common.Config d N) : Prop :=
  DifferentiableAt ℝ f X ∧ fderiv ℝ f X = 0

def GlobalMinimizer {d N : ℕ} (f : Common.Config d N → ℝ) (X : Common.Config d N) : Prop :=
  CollisionFree X ∧ ∀ Z : Common.Config d N, CollisionFree Z → f X ≤ f Z

def edgeDot (X D : ConfigN n) (i j : Fin n) : ℝ :=
  ∑ a, (X i a - X j a) * (D i a - D j a)

def morseGamma (r : ℝ) : ℝ := (morseU r ^ 2 - morseU r) / r

def gamma (X : ConfigN n) (i j : Fin n) : ℝ := morseGamma (morseDistance X i j)

def loads (X : ConfigN n) (i : Fin n) (a : Fin 3) : ℝ :=
  ∑ j, gamma X i j * (X i a - X j a)

theorem morsePair_hasDerivAt (r : ℝ) :
    HasDerivAt morsePair (-2 * rho * (morseU r ^ 2 - morseU r)) r := by
  have h1 : HasDerivAt (fun t : ℝ => morseU t) (-rho * morseU r) r := by
    have h := (((hasDerivAt_id r).const_sub 1).const_mul rho).exp
    change HasDerivAt (fun t : ℝ => Real.exp (rho * (1 - t))) _ r
    simpa [morseU, mul_comm] using h
  have h := (((h1.sub_const 1).pow 2).sub_const 1)
  change HasDerivAt (fun t : ℝ => (morseU t - 1) ^ 2 - 1) _ r
  convert h using 1
  ring

theorem sqDist_line_hasDerivAt (X D : ConfigN n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => sqDist (X + t • D) i j) (2 * edgeDot X D i j) 0 := by
  unfold sqDist dotProduct edgeDot
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h (k : Fin n) : HasDerivAt (fun t : ℝ => X k a + t * D k a) (D k a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D k a)).const_add (X k a)
  have hs := ((h i).sub (h j)).pow 2
  have hfun : (fun y : ℝ => ((X + y • D) i - (X + y • D) j) a *
      ((X + y • D) i - (X + y • D) j) a) =
      fun y => ((X i a + y * D i a) - (X j a + y * D j a)) ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  rw [hfun]
  convert hs using 1
  norm_num
  ring

theorem differentiable_sqDist (X : ConfigN n) (i j : Fin n) :
    DifferentiableAt ℝ (fun Z : ConfigN n => sqDist Z i j) X := by
  unfold sqDist dotProduct
  fun_prop

theorem differentiable_morsePair {r : ℝ} : DifferentiableAt ℝ morsePair r := by
  unfold morsePair morseU
  fun_prop

theorem differentiable_energy (X : ConfigN n) (hf : CollisionFree X) :
    DifferentiableAt ℝ (energyN (n := n)) X := by
  have he : energyN (n := n) = fun Z => ∑ p ∈ unorderedPairs n,
      morsePair (morseDistance Z p.1 p.2) := by
    funext Z; exact energyN_eq_sum Z
  rw [he]
  apply DifferentiableAt.fun_sum
  intro p hp
  have hpos : 0 < sqDist X p.1 p.2 := hf _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)
  have hsq := differentiable_sqDist X p.1 p.2
  have hsqrt : DifferentiableAt ℝ (fun Z : ConfigN n => Real.sqrt (sqDist Z p.1 p.2)) X := by
    apply DifferentiableAt.sqrt (hsq) ?_
    simpa using hpos.ne'
  have hcomp : DifferentiableAt ℝ (fun Z : ConfigN n =>
      morsePair (Real.sqrt (sqDist Z p.1 p.2))) X :=
    differentiable_morsePair.comp X hsqrt
  simpa [morseDistance] using hcomp

theorem energy_line_hasDerivAt (X D : ConfigN n) (hf : CollisionFree X) :
    HasDerivAt (fun t : ℝ => energyN (X + t • D))
      (-2 * rho * ∑ p ∈ unorderedPairs n,
        gamma X p.1 p.2 * edgeDot X D p.1 p.2) 0 := by
  have he : energyN (n := n) = fun Z => ∑ p ∈ unorderedPairs n,
      morsePair (morseDistance Z p.1 p.2) := by
    funext Z; exact energyN_eq_sum Z
  rw [he]
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro p hp
  have hpos := hf p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  have hq := sqDist_line_hasDerivAt X D p.1 p.2
  have hq0 : sqDist (X + (0 : ℝ) • D) p.1 p.2 = sqDist X p.1 p.2 := by simp
  have hr := hq.sqrt (by rw [hq0]; exact hpos.ne')
  have h := (morsePair_hasDerivAt (Real.sqrt (sqDist (X + (0 : ℝ) • D) p.1 p.2))).comp 0 hr
  rw [hq0] at h
  convert h using 1 <;> first | rfl | (unfold gamma morseGamma morseDistance; ring)

theorem morse_line (X D : ConfigN n) (hf : CollisionFree X) :
    fderiv ℝ (energyN (n := n)) X D =
      -6 * ∑ p ∈ unorderedPairs n, gamma X p.1 p.2 * edgeDot X D p.1 p.2 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • D) D 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add X)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0
    (differentiable_energy X hf).hasFDerivAt hline (show X = X + (0 : ℝ) • D by simp)
  have h := (energy_line_hasDerivAt X D hf).unique hcomp
  have hrho : rho = 3 := rfl
  rw [hrho] at h
  linarith only [h]

theorem work_eq (X D : ConfigN n) :
    (∑ p ∈ unorderedPairs n, gamma X p.1 p.2 * edgeDot X D p.1 p.2) =
      ∑ i, ∑ a, loads X i a * D i a := by
  let W : Fin n → Fin n → ℝ := fun i j => ∑ a, gamma X i j * (X i a - X j a) * D i a
  have hv (i j : Fin n) : gamma X i j * edgeDot X D i j = W i j + W j i := by
    have hs : sqDist X j i = sqDist X i j := (sqDist_symm X i j).symm
    unfold W edgeDot gamma morseDistance
    rw [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs (i j : Fin n) : W i j =
      (if i < j then W i j else 0) + (if j < i then W i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst j; simp [W]
    · simp [h, not_lt_of_gt h]
  have hm (i : Fin n) : (∑ a, loads X i a * D i a) = ∑ j, W i j := by
    simp only [W, loads, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold unorderedPairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [hm]
  conv_rhs => arg 2; ext i; arg 2; ext j; rw [hs]
  simp only [hv, ite_add_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then W i j else 0)]

theorem stationary_iff_loads (X : ConfigN n) (hf : CollisionFree X) :
    Stationary (energyN (n := n)) X ↔ ∀ i a, loads X i a = 0 := by
  constructor
  · intro hs i a
    let D : ConfigN n := fun j b => if i = j ∧ a = b then 1 else 0
    have h := morse_line X D hf
    rw [hs.2] at h
    have hw := work_eq X D
    rw [hw] at h
    have h0 : (0 : ℝ) = -6 * ∑ i', ∑ b, loads X i' b * D i' b := by simpa using h
    have hrow (i' : Fin n) : (∑ b : Fin 3,
        loads X i' b * (if i = i' ∧ a = b then (1 : ℝ) else 0)) =
        if i' = i then loads X i a else 0 := by
      by_cases h : i' = i
      · subst i'
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro ha; simp at ha
      · simp [h, Ne.symm h]
    have hsum : (∑ i', ∑ b, loads X i' b * D i' b) = loads X i a := by
      simp only [D]
      simp only [hrow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro hi; simp at hi
    rw [hsum] at h0
    linarith only [h0]
  · intro h
    refine ⟨differentiable_energy X hf, ?_⟩
    ext D
    rw [morse_line X D hf, work_eq X D]
    have hz : (∑ i, ∑ a, loads X i a * D i a) = 0 := by simp [h]
    rw [hz, mul_zero]
    rfl

theorem dot_displacement_self (X : ConfigN n) (i j : Fin n) :
    edgeDot X X i j = sqDist X i j := by
  unfold edgeDot sqDist dotProduct
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.sub_apply]

theorem morse_stationary_virial_zero (X : ConfigN n) (hf : CollisionFree X)
    (hstat : Stationary (energyN (n := n)) X) :
    (∑ p ∈ unorderedPairs n,
      morseDistance X p.1 p.2 * (morseU (morseDistance X p.1 p.2) ^ 2 -
        morseU (morseDistance X p.1 p.2))) = 0 := by
  have h := morse_line X X hf
  rw [hstat.2] at h
  have hz : (0 : ℝ) = -6 * ∑ p ∈ unorderedPairs n, gamma X p.1 p.2 * edgeDot X X p.1 p.2 := by
    simpa using h
  have hsum : (∑ p ∈ unorderedPairs n, gamma X p.1 p.2 * edgeDot X X p.1 p.2) = 0 := by
    linarith only [hz]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [dot_displacement_self]
  have hpos : 0 < morseDistance X p.1 p.2 := by
    have := hf p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
    exact Real.sqrt_pos_of_pos this
  have hsq : morseDistance X p.1 p.2 ^ 2 = sqDist X p.1 p.2 :=
    morseDistance_sq X p.1 p.2
  unfold gamma morseGamma
  change morseDistance X p.1 p.2 * (morseU (morseDistance X p.1 p.2) ^ 2 -
      morseU (morseDistance X p.1 p.2)) =
    (morseU (morseDistance X p.1 p.2) ^ 2 - morseU (morseDistance X p.1 p.2)) /
      morseDistance X p.1 p.2 * sqDist X p.1 p.2
  field_simp [hpos.ne']
  rw [hsq]
  ring

private theorem split_pair_sum {N : ℕ} (F : Fin N → Fin N → ℝ)
    (hF : ∀ a b, F a b = F b a) (i : Fin N) :
    (∑ p ∈ unorderedPairs N, F p.1 p.2) =
      (∑ p ∈ retainedPairs {i}, F p.1 p.2) + ∑ j ∈ Finset.univ.erase i, F i j := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
    (fun p => p.1 ∉ ({i} : Finset (Fin N)) ∧ p.2 ∉ ({i} : Finset (Fin N)))
    (fun p => F p.1 p.2)
  rw [← hsplit]
  congr 1
  change (∑ p ∈ incidentPairs {i}, F p.1 p.2) = ∑ j ∈ Finset.univ.erase i, F i j
  symm
  let edge (j : Fin N) := if i < j then (i, j) else (j, i)
  let other (p : Fin N × Fin N) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin N × Fin N) :
      p ∈ incidentPairs {i} ↔ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
    simp only [incidentPairs, unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_and_or, not_not]
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [edge, not_lt_of_gt h, hmem, h]
    · simp [edge, hmem, h]
  · intro p hp
    rcases (hmem p).1 hp with ⟨hlt, h | h⟩
    · simpa [other, h] using (ne_of_gt (h ▸ hlt))
    · have hne := ne_of_lt (h ▸ hlt)
      simp [other, hne]
  · intro j hj
    have hne := Finset.ne_of_mem_erase hj
    by_cases h : i < j <;> simp [edge, other, h, hne]
  · rintro ⟨a, b⟩ hp
    rcases (hmem (a, b)).1 hp with ⟨hlt, h | h⟩
    · change a = i at h
      subst a
      simp [edge, other, hlt]
    · change b = i at h
      subst b
      change a < i at hlt
      simp [edge, other, not_lt_of_gt hlt, ne_of_lt hlt]
  · intro j _
    by_cases h : i < j <;> simp [edge, h, hF i j]

theorem morse_stationary_axial_force_balance (X : ConfigN n) (hf : CollisionFree X)
    (hstat : Stationary (energyN (n := n)) X) (i j : Fin n) (hij : i ≠ j) :
    gamma X i j * morseDistance X i j ^ 2 +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        gamma X i k * (∑ a, (X j a - X i a) * (X k a - X i a)) = 0 := by
  classical
  let D : ConfigN n := fun k a => if k = i then X j a - X i a else 0
  let F (a b : Fin n) := gamma X a b * edgeDot X D a b
  have hsym (a b : Fin n) : F a b = F b a := by
    have hg : gamma X a b = gamma X b a := by
      unfold gamma; rw [morseDistance_symm]
    unfold F edgeDot
    rw [hg]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hsum : (∑ p ∈ unorderedPairs n, F p.1 p.2) = 0 := by
    have h := morse_line X D hf
    rw [hstat.2] at h
    have hz : (0 : ℝ) = -6 * ∑ p ∈ unorderedPairs n,
        gamma X p.1 p.2 * edgeDot X D p.1 p.2 := by simpa using h
    linarith only [hz]
  have hretained : (∑ p ∈ retainedPairs {i}, F p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    have h1 : p.1 ≠ i := by simpa using hn.1
    have h2 : p.2 ≠ i := by simpa using hn.2
    simp [F, edgeDot, D, h1, h2]
  let A (k : Fin n) := gamma X i k * ∑ a, (X j a - X i a) * (X k a - X i a)
  have hterm (k : Fin n) (hk : k ∈ Finset.univ.erase i) : F i k = -A k := by
    have hne := Finset.ne_of_mem_erase hk
    simp only [F, A, edgeDot, D, hne, ite_false, ite_true]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [split_pair_sum F hsym i, hretained, zero_add,
    Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_eq_zero] at hsum
  rw [← Finset.sum_erase_add _ A (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)] at hsum
  have hself : A j = gamma X i j * morseDistance X i j ^ 2 := by
    simp only [A]
    have hsq : ∑ a, (X j a - X i a) * (X j a - X i a) = sqDist X i j := by
      unfold sqDist dotProduct
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.sub_apply]
      ring
    rw [hsq, morseDistance_sq]
  rw [hself, add_comm] at hsum
  exact hsum

end General

variable {n : ℕ}

/-! ### Symmetry of stationarity and weak graphs -/

theorem gamma_relabel (σ : Equiv.Perm (Fin n)) (X : ConfigN n) (i j : Fin n) :
    gamma (relabel σ X) i j = gamma X (σ i) (σ j) := rfl

theorem loads_relabel (σ : Equiv.Perm (Fin n)) (X : ConfigN n) (i : Fin n) (a : Fin 3) :
    loads (relabel σ X) i a = loads X (σ i) a := by
  unfold loads
  rw [← Equiv.sum_comp σ (fun j => gamma X (σ i) j * (X (σ i) a - X j a))]
  rfl

theorem stationary_relabel (σ : Equiv.Perm (Fin n)) {X : ConfigN n}
    (hf : CollisionFree X) (hs : Stationary (energyN (n := n)) X) :
    Stationary (energyN (n := n)) (relabel σ X) := by
  have hf' : CollisionFree (relabel σ X) := by
    intro i j hij
    exact hf (σ i) (σ j) (σ.injective.ne hij)
  rw [stationary_iff_loads _ hf']
  intro i a
  rw [loads_relabel]
  exact (stationary_iff_loads X hf).mp hs (σ i) a

theorem rename_self {N : ℕ} (σ : Equiv.Perm (Fin N)) {e : EdgePair N}
    (he : e ∈ unorderedPairs N) : rename σ (rename σ.symm e) = e := by
  rw [rename_comp]
  have h : (σ ∘ σ.symm) = id := by funext i; simp
  rw [h]
  have hle := (Finset.mem_filter.mp he).2.le
  simp [rename, min_eq_left hle, max_eq_right hle]

theorem pairEnergy_relabel (σ : Equiv.Perm (Fin n)) (X : ConfigN n) (e : Fin n × Fin n) :
    pairEnergy (relabel σ X) e = pairEnergy X (rename σ e) := by
  unfold pairEnergy morseDistance
  congr 1
  change Real.sqrt (sqDist X (σ e.1) (σ e.2)) =
    Real.sqrt (sqDist X (rename σ e).1 (rename σ e).2)
  congr 1
  have hpair : (σ e.1 = (rename σ e).1 ∧ σ e.2 = (rename σ e).2) ∨
      (σ e.1 = (rename σ e).2 ∧ σ e.2 = (rename σ e).1) := by
    unfold rename
    by_cases h : σ e.1 ≤ σ e.2
    · left
      exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
    · right
      exact ⟨(max_eq_left (le_of_not_ge h)).symm, (min_eq_right (le_of_not_ge h)).symm⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, sqDist_symm]

theorem weak_relabel (σ : Equiv.Perm (Fin n)) (X : ConfigN n) :
    weakPairs (relabel σ X) (3 / 10) =
      (weakPairs X (3 / 10)).image (rename σ.symm) := by
  ext e
  rw [Finset.mem_image]
  constructor
  · intro he
    rw [weakPairs, Finset.mem_filter] at he
    obtain ⟨hord, hval⟩ := he
    refine ⟨rename σ e, ?_, ?_⟩
    · rw [weakPairs, Finset.mem_filter]
      refine ⟨rename_mem σ hord, ?_⟩
      rw [← pairEnergy_relabel σ X e]
      exact hval
    · exact rename_self σ.symm hord
  · rintro ⟨f, hf, rfl⟩
    rw [weakPairs, Finset.mem_filter] at hf ⊢
    obtain ⟨hford, hfval⟩ := hf
    refine ⟨rename_mem σ.symm hford, ?_⟩
    rw [pairEnergy_relabel σ X (rename σ.symm f), rename_self σ hford]
    exact hfval

end FormalChemResearch.Morse8GlobalMin
