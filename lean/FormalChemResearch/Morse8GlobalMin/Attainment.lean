module

public import FormalChemResearch.Morse8GlobalMin.Geometry

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-- The paper's energy ceiling `U_8 = -2204290079 / 10^8`. -/
def target : ℚ := -2204290079 / 100000000

theorem target_eq : (target : ℝ) = -22.04290079 := by
  norm_num [target]

/-! ### Coordinate-gap compression and attainment -/

section Compress

variable {n : ℕ}

private def below (x : Fin n → ℝ) (i : Fin n) := Finset.univ.filter fun j => x j < x i

private theorem compress_axis (x : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ n) ∧
    ∀ i j, x i ≤ x j → min 1 (x j - x i) ≤ y j - y i ∧ y j - y i ≤ x j - x i := by
  let r (i : Fin n) : ℝ := (below x i).card
  have H (j : Fin n) : ∃ k, x k ≤ x j ∧ ∀ l, x l ≤ x j → r k - x k ≤ r l - x l := by
    obtain ⟨k, hk, h⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x k ≤ x j)
      (fun k => r k - x k) ⟨j, by simp⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2, fun l hl => h _ (by simp [hl])⟩
  choose k hk hmin using H
  refine ⟨fun j => x j + (r (k j) - x (k j)), ?_, ?_⟩
  · intro j
    have hl : 0 ≤ r (k j) := Nat.cast_nonneg _
    have hu : r j ≤ n := by
      have ha := Finset.card_le_univ (below x j)
      rw [Fintype.card_fin] at ha
      unfold r
      exact_mod_cast ha
    constructor <;> linarith [hk j, hmin j j le_rfl]
  · intro i j hij
    constructor
    · by_cases h : x (k j) ≤ x i
      · linarith [hmin i (k j) h, min_le_right 1 (x j - x i)]
      · have hlt : below x i ⊂ below x (k j) := by
          have hsub : below x i ⊆ below x (k j) := by
            intro t ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp ht).2
              (lt_of_not_ge h)⟩
          exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, by simp [below, lt_of_not_ge h],
            by simp [below]⟩
        have hc : r i + 1 ≤ r (k j) := by
          unfold r
          exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hlt)
        linarith [min_le_left 1 (x j - x i), hmin i i le_rfl, hk j]
    · linarith [hmin j (k i) ((hk i).trans hij)]

theorem compact_cluster (X : ConfigN n) : ∃ Y : ConfigN n,
    Y ∈ Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => (n : ℝ)) ∧ energyN Y ≤ energyN X := by
  choose y hy hc using fun a : Fin 3 => compress_axis (fun i => X i a)
  let Y : ConfigN n := fun i a => y a i
  refine ⟨Y, ⟨fun i a => (hy a i).1, fun i a => (hy a i).2⟩, ?_⟩
  have hcoord (i j : Fin n) (a : Fin 3) :
      (Y i a - Y j a) ^ 2 ≤ (X i a - X j a) ^ 2 ∧
      ((Y i a - Y j a) ^ 2 = (X i a - X j a) ^ 2 ∨ 1 ≤ (Y i a - Y j a) ^ 2) := by
    have aux (s t : ℝ) (hs : 0 ≤ s) (h : min 1 s ≤ t ∧ t ≤ s) :
        t ^ 2 ≤ s ^ 2 ∧ (t ^ 2 = s ^ 2 ∨ 1 ≤ t ^ 2) := by
      refine ⟨pow_le_pow_left₀ ((le_min zero_le_one hs).trans h.1) h.2 2, ?_⟩
      rcases min_le_iff.mp h.1 with h' | h'
      · right
        nlinarith
      · left
        rw [le_antisymm h.2 h']
    rcases le_total (X j a) (X i a) with h | h
    · exact aux _ _ (sub_nonneg.mpr h) (hc a j i h)
    · rw [sub_sq_comm (Y i a), sub_sq_comm (X i a)]
      exact aux _ _ (sub_nonneg.mpr h) (hc a i j h)
  rw [energyN_eq_sum, energyN_eq_sum]
  apply Finset.sum_le_sum
  rintro ⟨i, j⟩ _
  change morsePair (morseDistance Y i j) ≤ morsePair (morseDistance X i j)
  have hd : sqDist Y i j ≤ sqDist X i j := by
    rw [sqDist_eq_sum, sqDist_eq_sum]
    exact Finset.sum_le_sum fun a _ => (hcoord i j a).1
  by_cases he : ∀ a, (Y i a - Y j a) ^ 2 = (X i a - X j a) ^ 2
  · have : sqDist Y i j = sqDist X i j := by
      rw [sqDist_eq_sum, sqDist_eq_sum]
      exact Finset.sum_congr rfl fun a _ => he a
    rw [morseDistance, morseDistance, this]
  · have hex : ∃ a, (Y i a - Y j a) ^ 2 ≠ (X i a - X j a) ^ 2 := by
      by_contra h; apply he; intro a
      by_contra hne; exact h ⟨a, hne⟩
    obtain ⟨a, ha⟩ := hex
    have hr : 1 ≤ morseDistance Y i j := by
      apply Real.le_sqrt_of_sq_le
      rw [one_pow]
      have hsum : ∑ b, (Y i b - Y j b) ^ 2 = sqDist Y i j := (sqDist_eq_sum Y i j).symm
      rw [← hsum]
      exact ((hcoord i j a).2.resolve_left ha).trans
        (Finset.single_le_sum (f := fun b => (Y i b - Y j b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact morsePair_strictMonoOn.monotoneOn hr (hr.trans (Real.sqrt_le_sqrt hd))
      (Real.sqrt_le_sqrt hd)

theorem cluster_minimum (n : ℕ) : ∃ X : ConfigN n,
    ∀ Y : ConfigN n, energyN X ≤ energyN Y := by
  let S : Set (ConfigN n) := Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => (n : ℝ))
  have hc : Continuous (energyN (n := n)) := by
    have he : energyN (n := n) = fun X => ∑ p ∈ unorderedPairs n,
        morsePair (morseDistance X p.1 p.2) := by
      funext X; exact energyN_eq_sum X
    rw [he]
    refine continuous_finsetSum _ fun p _ => ?_
    unfold morsePair morseU morseDistance sqDist dotProduct
    fun_prop
  have hn : S.Nonempty := ⟨fun _ _ => 0, le_rfl, fun _ _ => Nat.cast_nonneg _⟩
  obtain ⟨X, _, hx⟩ := (show IsCompact S from isCompact_Icc).exists_isMinOn hn hc.continuousOn
  refine ⟨X, fun Z => ?_⟩
  obtain ⟨Y, hy, hle⟩ := compact_cluster Z
  exact (hx hy).trans hle

theorem compact_representative (X : Config) : ∃ Y : Config,
    Y ∈ Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => (8 : ℝ)) ∧ energy Y ≤ energy X := by
  simpa only [Nat.cast_ofNat, energy, energyN] using compact_cluster X

end Compress

/-! ### Collision-freeness below the cap -/

theorem morsePair_zero_gt_eight : (8 : ℝ) < morsePair 0 := by
  unfold morsePair morseU rho
  have h : (4 : ℝ) < Real.exp 3 := by
    have := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)
    linarith
  norm_num
  nlinarith

theorem energy_cap_collisionFree (X : Config) (h : energy X ≤ -22) : CollisionFree X := by
  intro i j hij
  by_contra hpos
  have hsq : sqDist X i j = 0 := le_antisymm (le_of_not_gt hpos) (sqDist_nonneg X i j)
  have hd : morseDistance X i j = 0 := by simp [morseDistance, hsq]
  -- Choose the ordered representative of the pair.
  have hp : ∃ p ∈ unorderedPairs 8, morseDistance X p.1 p.2 = 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hd⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, by
        rw [morseDistance_symm]; exact hd⟩
  obtain ⟨p, hp, hzero⟩ := hp
  have hpair : (8 : ℝ) < pairEnergy X p := by
    rw [pairEnergy, hzero]; exact morsePair_zero_gt_eight
  have hcard : ((unorderedPairs 8).erase p).card = 27 := by
    rw [Finset.card_erase_of_mem hp, unorderedPairs_card_eight]
  have hrest : (-27 : ℝ) ≤ ∑ q ∈ (unorderedPairs 8).erase p, pairEnergy X q := by
    have := Finset.sum_le_sum (s := (unorderedPairs 8).erase p)
      (f := fun _ => (-1 : ℝ)) (g := fun q => pairEnergy X q)
      (fun q _ => morsePair_ge_neg_one (morseDistance X q.1 q.2))
    simpa [hcard] using this
  have hsum : energy X = pairEnergy X p + ∑ q ∈ (unorderedPairs 8).erase p, pairEnergy X q := by
    rw [energy_eq_sum]
    change ∑ q ∈ unorderedPairs 8, pairEnergy X q = _
    rw [← Finset.sum_erase_add _ (fun q => pairEnergy X q) hp, add_comm]
  linarith

/-! ### Archived rational witness at the `10^-19` grid -/

abbrev Grid := Fin 8 → Fin 3 → ℤ

def witnessScale : ℕ := 10 ^ 19

/-- The archived `D_2d` witness from the `m8_rho3_tau_30` certificate. -/
def witnessGrid : Grid :=
  ![![-4189926024803365322, 3957480654463556333, -3018805370596690607],
    ![-3185783124300336165, -32277611270249968, 5672747405803922032],
    ![5093305677264236271, 5283051222947907737, -5013289547990316809],
    ![1461867026986645265, 7998805153565948031, 3587133388797870812],
    ![-7246112326826010228, -4920546942114498314, -1505834976284002705],
    ![690939622575128692, -8361309434399357453, 2931991135476448702],
    ![1444801141896856239, -3495237785751455230, -5293975969982302104],
    ![5930908007206845248, -429965257441851135, 2640033934775070678]]

def witnessPoint (p : Grid) : Config := fun i a => (p i a : ℝ) / (witnessScale : ℝ)

def witnessNumerator (p : Grid) (i j : Fin 8) : ℕ :=
  (∑ a : Fin 3, (p i a - p j a) ^ 2).toNat

theorem witness_sqDist (p : Grid) (i j : Fin 8) :
    sqDist (witnessPoint p) i j =
      (witnessNumerator p i j : ℝ) / (witnessScale : ℝ) ^ 2 := by
  have hn : 0 ≤ ∑ a : Fin 3, (p i a - p j a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Int.cast_natCast, witnessNumerator, Int.toNat_of_nonneg hn]
  unfold sqDist dotProduct
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, witnessPoint, Finset.sum_div,
    Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro a _
  field_simp

/-- Exact `Nat.sqrt` rational enclosure of a distance `sqrt num / scale`. -/
def sqrtDistInterval (num : ℕ) : QInterval :=
  let s := Nat.sqrt num
  ⟨(s : ℚ) / (witnessScale : ℚ), ((s + 1 : ℕ) : ℚ) / (witnessScale : ℚ), by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ s⟩

theorem mem_sqrtDistInterval (num : ℕ) :
    QInterval.mem (Real.sqrt (num : ℝ) / (witnessScale : ℝ)) (sqrtDistInterval num) := by
  have hlo : (Nat.sqrt num : ℝ) ^ 2 ≤ (num : ℝ) := by exact_mod_cast Nat.sqrt_le' num
  have hhi : (num : ℝ) ≤ ((Nat.sqrt num + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' num).le
  have hsc : (0 : ℝ) < (witnessScale : ℝ) := by norm_num [witnessScale]
  constructor
  · unfold sqrtDistInterval
    simp only [Rat.cast_div, Rat.cast_natCast]
    rw [div_le_div_iff₀ hsc hsc]
    have h1 : (Nat.sqrt num : ℝ) ≤ Real.sqrt (num : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt num))]
      exact Real.sqrt_le_sqrt hlo
    nlinarith
  · unfold sqrtDistInterval
    simp only [Rat.cast_div, Rat.cast_natCast]
    rw [div_le_div_iff₀ hsc hsc]
    have h1 : Real.sqrt (num : ℝ) ≤ ((Nat.sqrt num + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hhi⟩
    nlinarith

/-- A rational enclosure of a pair energy at an exact squared distance `num / scale^2`. -/
def pairInterval (num : ℕ) : QInterval :=
  let R := sqrtDistInterval num
  let X := (QInterval.point 1).sub R
  let Y := (QInterval.point 3).mul X
  QInterval.evalWell (Y.exp 16)

theorem mem_pairInterval (num : ℕ) :
    QInterval.mem (morse3.energy ((num : ℝ) / (witnessScale : ℝ) ^ 2)) (pairInterval num) := by
  have hR := mem_sqrtDistInterval num
  have h1 : QInterval.mem (1 : ℝ) (QInterval.point 1) := by
    simpa using QInterval.mem_point (1 : ℚ)
  have h3 : QInterval.mem (3 : ℝ) (QInterval.point 3) := by
    simpa using QInterval.mem_point (3 : ℚ)
  have hX := QInterval.mem_sub h1 hR
  have hY := QInterval.mem_mul h3 hX
  have hW := QInterval.mem_evalWell (QInterval.mem_exp hY 16)
  have hs : morse3.energy ((num : ℝ) / (witnessScale : ℝ) ^ 2) =
      well (Real.exp (3 * (1 - Real.sqrt ((num : ℝ) / (witnessScale : ℝ) ^ 2)))) := rfl
  rw [hs]
  have hsqrt : Real.sqrt ((num : ℝ) / (witnessScale : ℝ) ^ 2) =
      Real.sqrt (num : ℝ) / (witnessScale : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_sq (by norm_num [witnessScale])]
  rw [hsqrt]
  exact hW

def witnessPairInterval (p : Grid) (i j : Fin 8) : QInterval :=
  pairInterval (witnessNumerator p i j)

theorem witness_pair_mem (p : Grid) (i j : Fin 8) :
    QInterval.mem (morse3.energy (sqDist (witnessPoint p) i j))
      (witnessPairInterval p i j) := by
  have h := mem_pairInterval (witnessNumerator p i j)
  have hq : ((witnessNumerator p i j : ℝ) / (witnessScale : ℝ) ^ 2) =
      sqDist (witnessPoint p) i j := (witness_sqDist p i j).symm
  rwa [hq] at h

/-- Kernel-checked rational upper bound for the archived witness energy. -/
def witnessSumUpper (p : Grid) : ℚ :=
  ∑ e ∈ unorderedPairs 8, (witnessPairInterval p e.1 e.2).hi

set_option maxRecDepth 32768 in
theorem witness_check_arith : witnessSumUpper witnessGrid < target := by
  decide +kernel

theorem witnessNumerator_pos :
    ∀ i j : Fin 8, i ≠ j → 0 < witnessNumerator witnessGrid i j := by
  decide +kernel

theorem witness_collisionFree : CollisionFree (witnessPoint witnessGrid) := by
  intro i j hij
  rw [witness_sqDist]
  have hpos := witnessNumerator_pos i j hij
  have hq : (0 : ℝ) < (witnessNumerator witnessGrid i j : ℝ) := by exact_mod_cast hpos
  have hsc : (0 : ℝ) < (witnessScale : ℝ) ^ 2 := by
    have : (0 : ℝ) < (witnessScale : ℝ) := by norm_num [witnessScale]
    positivity
  exact div_pos hq hsc

theorem witness_upper : CollisionFree (witnessPoint witnessGrid) ∧
    energy (witnessPoint witnessGrid) < (target : ℝ) := by
  refine ⟨witness_collisionFree, ?_⟩
  have hsum : energy (witnessPoint witnessGrid) ≤ (witnessSumUpper witnessGrid : ℝ) := by
    rw [energy_eq_sum]
    have : (witnessSumUpper witnessGrid : ℝ) =
        ∑ e ∈ unorderedPairs 8, ((witnessPairInterval witnessGrid e.1 e.2).hi : ℝ) := by
      unfold witnessSumUpper
      push_cast
      rfl
    rw [this]
    apply Finset.sum_le_sum
    intro e _
    have h := witness_pair_mem witnessGrid e.1 e.2
    exact h.2
  have hlt : (witnessSumUpper witnessGrid : ℝ) < (target : ℝ) := by
    exact_mod_cast (Rat.cast_lt (K := ℝ)).mpr witness_check_arith
  exact lt_of_le_of_lt hsum hlt

/-- The energy ceiling is attained by an unrestricted configuration. -/
theorem exists_global_minimizer :
    ∃ X : Config, CollisionFree X ∧ ∀ Z : Config, CollisionFree Z → energy X ≤ energy Z := by
  obtain ⟨X, hX⟩ := cluster_minimum 8
  have hcap : energy X < (target : ℝ) :=
    lt_of_le_of_lt (hX (witnessPoint witnessGrid)) witness_upper.2
  have hfree : CollisionFree X := energy_cap_collisionFree X (by
    have : (target : ℝ) < -22 := by norm_num [target_eq]
    linarith)
  exact ⟨X, hfree, fun Z _ => hX Z⟩

end FormalChemResearch.Morse8GlobalMin
