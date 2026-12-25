module

public import FormalChemResearch.Common.Potentials
public import FormalChemResearch.Common.Geometry
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common

/-- The three-dimensional Morse cluster at rho = 3 with eight particles. -/
abbrev Config := Common.Config 3 8
abbrev ConfigN (n : ℕ) := Common.Config 3 n

/-- The paper's Morse parameter. -/
def rho : ℝ := 3

/-- The shared Morse pair potential specialized to rho = 3. -/
def morse3 : PairSpec := Common.morse rho

def morseU (r : ℝ) : ℝ := Real.exp (rho * (1 - r))

def morsePair (r : ℝ) : ℝ := (morseU r - 1) ^ 2 - 1

theorem morse3_energy_eq (s : ℝ) : morse3.energy s = morsePair (Real.sqrt s) := rfl

def morseDistance {n : ℕ} (X : ConfigN n) (i j : Fin n) : ℝ :=
  Real.sqrt (sqDist X i j)

def energy (X : Config) : ℝ := pairSum morse3.energy X

def energyN {n : ℕ} (X : ConfigN n) : ℝ := pairSum morse3.energy X

def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem sqDist_symm {d N : ℕ} (X : Common.Config d N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  unfold sqDist dotProduct
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.sub_apply]
  ring

theorem sqDist_eq_sum {d N : ℕ} (X : Common.Config d N) (i j : Fin N) :
    sqDist X i j = ∑ a, (X i a - X j a) ^ 2 := by
  unfold sqDist dotProduct
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.sub_apply]
  ring

theorem pairSum_eq_unorderedPairs {d N : ℕ} (V : ℝ → ℝ) (X : Common.Config d N) :
    pairSum V X = ∑ p ∈ unorderedPairs N, V (sqDist X p.1 p.2) := by
  classical
  let f : Fin N → Fin N → ℝ := fun i j => if i = j then 0 else V (sqDist X i j)
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    by_cases h : i = j
    · subst j; simp [f]
    · simp [f, h, Ne.symm h, sqDist_symm]
  let g : Fin N → Fin N → ℝ := fun i j => if i < j then f i j else 0
  have hsplit : ∀ i j, f i j = g i j + g j i := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [g, f, h, not_lt_of_gt h, ne_of_lt h]
    · subst j
      simp [g, f]
    · simp [g, h, not_lt_of_gt h, hf j i]
  have h1 : (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm (f := fun i j => g j i)]
  have h2 : (∑ i, ∑ j, g i j) = ∑ p ∈ unorderedPairs N, f p.1 p.2 := by
    rw [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have h3 : (∑ p ∈ unorderedPairs N, f p.1 p.2) =
      ∑ p ∈ unorderedPairs N, V (sqDist X p.1 p.2) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    simp [f, hne]
  unfold pairSum
  rw [h1, h2, h3]
  ring

theorem energy_eq_sum (X : Config) :
    energy X = ∑ p ∈ unorderedPairs 8, morsePair (morseDistance X p.1 p.2) := by
  rw [energy, pairSum_eq_unorderedPairs]
  rfl

theorem energyN_eq_sum {n : ℕ} (X : ConfigN n) :
    energyN X = ∑ p ∈ unorderedPairs n, morsePair (morseDistance X p.1 p.2) := by
  rw [energyN, pairSum_eq_unorderedPairs]
  rfl

theorem sqDist_nonneg' {n : ℕ} (X : ConfigN n) (i j : Fin n) : 0 ≤ sqDist X i j :=
  sqDist_nonneg X i j

theorem morseDistance_sq {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    morseDistance X i j ^ 2 = sqDist X i j :=
  Real.sq_sqrt (sqDist_nonneg X i j)

theorem morseDistance_symm {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    morseDistance X i j = morseDistance X j i :=
  congrArg Real.sqrt (sqDist_symm X i j)

theorem morseDistance_nonneg {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    0 ≤ morseDistance X i j := Real.sqrt_nonneg _

theorem morseDistance_pos {n : ℕ} {X : ConfigN n} (hX : CollisionFree X)
    {i j : Fin n} (hij : i ≠ j) : 0 < morseDistance X i j :=
  Real.sqrt_pos_of_pos (hX i j hij)

theorem morsePair_ge_neg_one (r : ℝ) : -1 ≤ morsePair r := by
  unfold morsePair
  linarith only [sq_nonneg (morseU r - 1)]

theorem morsePair_eq_neg_one_iff {r : ℝ} (hρ : 0 < rho) :
    morsePair r = -1 ↔ r = 1 := by
  unfold morsePair morseU
  constructor
  · intro h
    have hsq : (Real.exp (rho * (1 - r)) - 1) ^ 2 = 0 := by linarith only [h]
    have hu : Real.exp (rho * (1 - r)) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hz : rho * (1 - r) = 0 :=
      Real.exp_injective (by simpa only [Real.exp_zero] using hu)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hρ.ne')).symm
  · rintro rfl
    simp

private theorem morseU_strictAnti : StrictAnti morseU := by
  intro a b hab
  unfold morseU
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) (by norm_num [rho]))

theorem morseU_ge_one_of_le_one {r : ℝ} (hr : r ≤ 1) : 1 ≤ morseU r := by
  unfold morseU
  exact Real.one_le_exp (mul_nonneg (by norm_num [rho] : (0:ℝ) ≤ rho) (sub_nonneg.mpr hr))

theorem morsePair_strictAntiOn : StrictAntiOn morsePair (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hub := morseU_ge_one_of_le_one hb.2
  have hu := morseU_strictAnti hab
  have h0 : 0 ≤ morseU b - 1 := sub_nonneg.mpr hub
  have hlt : morseU b - 1 < morseU a - 1 := sub_lt_sub_right hu 1
  have hsq := pow_lt_pow_left₀ hlt h0 (by decide : 2 ≠ 0)
  unfold morsePair
  linarith only [hsq]

theorem morsePair_strictMonoOn : StrictMonoOn morsePair (Set.Ici 1) := by
  intro a ha b _ hab
  have hu := morseU_strictAnti hab
  have ha' : morseU a ≤ 1 := by
    unfold morseU
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num [rho] : (0:ℝ) ≤ rho)
      (sub_nonpos.mpr ha))
  have hs := pow_lt_pow_left₀ (sub_lt_sub_left hu 1) (sub_nonneg.mpr ha') (by decide : 2 ≠ 0)
  unfold morsePair
  nlinarith only [hs]

theorem morse_separation {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (h : morsePair s ≤ morsePair t) : t ≤ s := by
  by_cases ht0 : t ≤ 0
  · linarith
  · have ht0' : 0 < t := lt_of_not_ge ht0
    refine le_of_not_gt fun hst => ?_
    exact (morsePair_strictAntiOn (Set.mem_Icc.mpr ⟨hs, hst.le.trans ht⟩)
      (Set.mem_Icc.mpr ⟨ht0'.le, ht⟩) hst).not_ge h

end FormalChemResearch.Morse8GlobalMin
