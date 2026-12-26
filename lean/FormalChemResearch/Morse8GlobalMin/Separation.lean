module

public import FormalChemResearch.Morse8GlobalMin.Hessian

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Pair sums, deletion identities and separation bounds -/

def others {n : ℕ} (i j : Fin n) : Finset (Fin n) := (Finset.univ.erase i).erase j

theorem others_card {n : ℕ} {i j : Fin n} (h : i ≠ j) : (others i j).card = n - 2 := by
  rw [others, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Nat.sub_sub]

theorem dist_eq {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    morseDistance X i j = morseDistance X j i := morseDistance_symm X i j

theorem dist_sq {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    morseDistance X i j ^ 2 = sqDist X i j := morseDistance_sq X i j

theorem dist_triangle {n : ℕ} (X : ConfigN n) (i j k : Fin n) :
    morseDistance X i k ≤ morseDistance X i j + morseDistance X j k := by
  let u : Fin 3 → ℝ := fun a => X i a - X j a
  let v : Fin 3 → ℝ := fun a => X j a - X k a
  have he : sqDist X i k = sqDist X i j + sqDist X j k + 2 * ∑ a, u a * v a := by
    simp only [sqDist, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp [u, v]; ring
  have hc : (∑ a, u a * v a) ^ 2 ≤ sqDist X i j * sqDist X j k := by
    rw [sqDist_eq_sum, sqDist_eq_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ u v
  rw [← dist_sq, ← dist_sq, ← mul_pow] at hc
  have hm : ∑ a, u a * v a ≤ morseDistance X i j * morseDistance X j k :=
    le_of_sq_le_sq hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith only [he, hm, dist_sq X i j, dist_sq X j k]

noncomputable def kept {n : ℕ} (f : Fin n → Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ p ∈ retainedPairs s, f p.1 p.2

theorem kept_pairEnergy {n : ℕ} (X : ConfigN n) (s : Finset (Fin n)) :
    kept (fun a b => pairEnergy X (a, b)) s = retainedEnergy X s := rfl

private theorem remove_vertex {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ a b, f a b = f b a) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    kept f s = kept f (insert i s) + ∑ j ∈ sᶜ.erase i, f i j := by
  classical
  let P := fun e : Fin n × Fin n => e.1 ≠ i ∧ e.2 ≠ i
  have he : (retainedPairs s).filter P = retainedPairs (insert i s) := by
    ext e
    simp only [P, retainedPairs, Finset.mem_filter, Finset.mem_insert, not_or]
    tauto
  unfold kept
  rw [← Finset.sum_filter_add_sum_filter_not (retainedPairs s) P, he]
  congr 1
  symm
  let edge (j : Fin n) := if i < j then (i, j) else (j, i)
  let other (p : Fin n × Fin n) := if p.1 = i then p.2 else p.1
  have hmem (p : Fin n × Fin n) : p ∈ (retainedPairs s).filter (fun e => ¬ P e) ↔
      (p.1 < p.2 ∧ p.1 ∉ s ∧ p.2 ∉ s) ∧ (p.1 = i ∨ p.2 = i) := by
    simp [P, retainedPairs, unorderedPairs]
    tauto
  refine Finset.sum_bij' (fun j _ => edge j) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
    have hk := Finset.mem_compl.mp hm
    rcases lt_or_gt_of_ne hn with h | h
    · simp [edge, not_lt_of_gt h, hmem, h, hi, hk]
    · simp [edge, hmem, h, hi, hk]
  · intro p hp
    rcases (hmem p).mp hp with ⟨⟨hlt, h₁, h₂⟩, h | h⟩
    · simp [other, h, ne_of_gt (show i < p.2 from h ▸ hlt), h₂]
    · have hn : p.1 ≠ i := ne_of_lt (h ▸ hlt)
      simp [other, hn, h₁]
  · intro j hj
    have hn := Finset.ne_of_mem_erase hj
    by_cases h : i < j <;> simp [edge, other, h, hn]
  · rintro ⟨a, b⟩ hp
    rcases (hmem (a, b)).mp hp with ⟨⟨hlt, _, _⟩, h | h⟩
    · change a = i at h
      subst a
      simp [edge, other, hlt]
    · change b = i at h
      subst b
      change a < i at hlt
      simp [edge, other, not_lt_of_gt hlt, ne_of_lt hlt]
  · intro j _
    by_cases h : i < j <;> simp [edge, h, hs i j]

theorem split_retained {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ a b, f a b = f b a)
    {i j : Fin n} (hij : i ≠ j) :
    kept f {j} = kept f {i, j} + ∑ k ∈ others i j, f i k := by
  have he : ({j} : Finset (Fin n))ᶜ.erase i = others i j := by
    ext k
    simp [others, and_comm]
  rw [remove_vertex f hs {j} i (by simpa), he]

theorem split_all {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ a b, f a b = f b a)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ p ∈ unorderedPairs n, f p.1 p.2) =
      kept f {i, j} + f i j + ∑ k ∈ others i j, (f i k + f j k) := by
  have h := remove_vertex f hs ∅ j (by simp)
  have he : retainedPairs (∅ : Finset (Fin n)) = unorderedPairs n := by
    ext p; simp [retainedPairs]
  have h' : kept f ∅ = ∑ p ∈ unorderedPairs n, f p.1 p.2 := by rw [kept, he]
  rw [h', Finset.compl_empty, Finset.insert_empty, split_retained f hs hij,
    ← Finset.sum_erase_add _ (f j) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
    Finset.erase_right_comm, hs j i] at h
  rw [h, others, Finset.sum_add_distrib]
  ring

def SevenFloor : Prop := ∀ (X : Config) (_hf : CollisionFree X) (i : Fin 8),
  (-4388240251 : ℝ) / 250000000 ≤ retainedEnergy X {i}

/-- A rational enclosure of the Morse pair at a rational radius. -/
def morsePairInterval (a : ℚ) : QInterval :=
  QInterval.evalWell
    (((QInterval.point 3).mul ((QInterval.point 1).sub (QInterval.point a))).exp 18)

theorem mem_morsePairInterval (a : ℚ) :
    QInterval.mem (morsePair (a : ℝ)) (morsePairInterval a) := by
  have h3 : QInterval.mem (3 : ℝ) (QInterval.point 3) := by
    simpa using QInterval.mem_point (3 : ℚ)
  have h1 : QInterval.mem (1 : ℝ) (QInterval.point 1) := by
    simpa using QInterval.mem_point (1 : ℚ)
  have ha : QInterval.mem (a : ℝ) (QInterval.point a) := QInterval.mem_point a
  have h := QInterval.mem_evalWell
    (QInterval.mem_exp (QInterval.mem_mul h3 (QInterval.mem_sub h1 ha)) 18)
  have heq : morsePair (a : ℝ) = well (Real.exp (3 * (1 - (a : ℝ)))) := rfl
  rwa [heq]

theorem morse_sublevel_star_budget_rmin (X : ConfigN 8) (U Lprev : ℝ)
    (hU : energyN X ≤ U) (i j : Fin 8) (hij : i ≠ j)
    (hL : Lprev ≤ retainedEnergy X {i}) :
    pairEnergy X (i, j) ≤ 8 - 1 + U - Lprev - 1 := by
  let f (a b : Fin 8) := pairEnergy X (a, b)
  have hsymm (a b : Fin 8) : f a b = f b a := pairEnergy_symm X a b
  have hsplit : energyN X = retainedEnergy X {i} + ∑ k ∈ Finset.univ.erase i, f i k := by
    rw [energyN_eq_sum, ← kept_pairEnergy]
    change ∑ p ∈ unorderedPairs 8, pairEnergy X p = _
    have h := Finset.sum_filter_add_sum_filter_not (unorderedPairs 8)
      (fun p => p.1 ∉ ({i} : Finset (Fin 8)) ∧ p.2 ∉ ({i} : Finset (Fin 8)))
      (fun p => pairEnergy X p)
    have hret : (∑ p ∈ (unorderedPairs 8).filter
        (fun p => p.1 ∉ ({i} : Finset (Fin 8)) ∧ p.2 ∉ ({i} : Finset (Fin 8))),
        pairEnergy X p) = retainedEnergy X {i} := by
      unfold retainedEnergy retainedPairs
      rfl
    have hinc : (∑ p ∈ (unorderedPairs 8).filter
        (fun p => ¬ (p.1 ∉ ({i} : Finset (Fin 8)) ∧ p.2 ∉ ({i} : Finset (Fin 8)))),
        pairEnergy X p) = ∑ k ∈ Finset.univ.erase i, f i k := by
      let edge (k : Fin 8) := if i < k then (i, k) else (k, i)
      let other (p : Fin 8 × Fin 8) := if p.1 = i then p.2 else p.1
      have hmem (p : Fin 8 × Fin 8) : p ∈ (unorderedPairs 8).filter
          (fun p => ¬ (p.1 ∉ ({i} : Finset (Fin 8)) ∧ p.2 ∉ ({i} : Finset (Fin 8)))) ↔
          p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i) := by
        simp only [Finset.mem_filter, unorderedPairs, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_and_or, not_not]
      refine (Finset.sum_bij' (fun k _ => edge k) (fun p _ => other p) ?_ ?_ ?_ ?_ ?_).symm
      · intro k hk
        have hne := Finset.ne_of_mem_erase hk
        rcases lt_or_gt_of_ne hne with h | h
        · have he : edge k = (k, i) := by simp [edge, not_lt_of_gt h]
          rw [he]
          exact (hmem (k, i)).mpr ⟨h, Or.inr rfl⟩
        · have he : edge k = (i, k) := by simp [edge, h]
          rw [he]
          exact (hmem (i, k)).mpr ⟨h, Or.inl rfl⟩
      · intro p hp
        rcases (hmem p).mp hp with ⟨hlt, h | h⟩
        · have hp2 : p.2 ≠ i := by
            intro he; rw [h, he] at hlt; exact lt_irrefl i hlt
          have ho : other p = p.2 := by simp [other, h]
          rw [ho]
          exact Finset.mem_erase.mpr ⟨hp2, Finset.mem_univ _⟩
        · have hp1 : p.1 ≠ i := ne_of_lt (h ▸ hlt)
          have ho : other p = p.1 := by simp [other, hp1]
          rw [ho]
          exact Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ _⟩
      · intro k hk
        have hne := Finset.ne_of_mem_erase hk
        by_cases h : i < k
        · have he : edge k = (i, k) := by simp [edge, h]
          rw [he]
          simp [other]
        · have hki : k < i := lt_of_le_of_ne (le_of_not_gt h) hne
          have he : edge k = (k, i) := by simp [edge, not_lt_of_gt hki]
          rw [he]
          simp [other, hne]
      · rintro ⟨a, b⟩ hp
        rcases (hmem (a, b)).mp hp with ⟨hlt, h | h⟩
        · change a = i at h
          subst a
          have ho : other (i, b) = b := by simp [other]
          rw [ho]
          simp [edge, hlt]
        · change b = i at h
          subst b
          have hn : a ≠ i := ne_of_lt hlt
          have ho : other (a, i) = a := by simp [other, hn]
          rw [ho]
          simp [edge, not_lt_of_gt hlt]
      · intro k hk
        have hne := Finset.ne_of_mem_erase hk
        by_cases h : i < k
        · have he : edge k = (i, k) := by simp [edge, h]
          rw [he]
        · have hki : k < i := lt_of_le_of_ne (le_of_not_gt h) hne
          have he : edge k = (k, i) := by simp [edge, not_lt_of_gt hki]
          rw [he]
          exact hsymm i k
    rw [← h, hret, hinc, kept_pairEnergy]

  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  let rest := (Finset.univ.erase i).erase j
  have hcard : rest.card + 2 = 8 := by
    have hi' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hj' := Finset.card_erase_add_one hj
    rw [Finset.card_univ, Fintype.card_fin] at hi'
    dsimp [rest]
    omega
  have hcast : (rest.card : ℝ) + 2 = 8 := by exact_mod_cast hcard
  have hrest : -(rest.card : ℝ) ≤ ∑ k ∈ rest, f i k := by
    have := Finset.sum_le_sum (s := rest) (f := fun _ => (-1 : ℝ))
      (g := fun k => f i k) (fun k _ => morsePair_ge_neg_one (morseDistance X i k))
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [hsplit, ← Finset.sum_erase_add _ (f i) hj] at hU
  change f i j ≤ _
  linarith only [hU, hL, hrest, hcast]

theorem morsePair_bounds_arith :
    (6 + target + 4388240251 / 250000000 : ℚ) < (morsePairInterval (1367 / 2000)).lo ∧
    (morsePairInterval (3987 / 5000)).hi < -(3 / 10) ∧
    (morsePairInterval (160397 / 100000)).hi < -(3 / 10) ∧
    (-2412 / 100000 : ℚ) ≤ (morsePairInterval (1265 / 512)).lo := by
  decide +kernel

theorem initial_separation (X : Config) (_hf : CollisionFree X) (hu : energy X ≤ (target : ℝ))
    (h₇ : ∀ i, (-4388240251 : ℝ) / 250000000 ≤ retainedEnergy X {i})
    (i j : Fin 8) (hne : i ≠ j) : (1367 : ℝ) / 2000 < morseDistance X i j := by
  have h := morse_sublevel_star_budget_rmin X (target : ℝ) (-4388240251 / 250000000 : ℝ)
    (by simpa [energy, energyN] using hu) i j hne (h₇ i)
  have hbound : pairEnergy X (i, j) ≤
      (6 + target + 4388240251 / 250000000 : ℚ) := by
    have h' : pairEnergy X (i, j) ≤ (8 - 1 + (target : ℝ) - (-4388240251 / 250000000 : ℝ) - 1) := h
    have hq : ((6 + target + 4388240251 / 250000000 : ℚ) : ℝ) =
        8 - 1 + (target : ℝ) - (-4388240251 / 250000000 : ℝ) - 1 := by
      norm_num [target]
    rw [hq]
    exact h'
  have hq := morsePair_bounds_arith.1
  have hlt : ((6 + target + 4388240251 / 250000000 : ℚ) : ℝ) <
      ((morsePairInterval (1367 / 2000)).lo : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hq
  have hmem := (mem_morsePairInterval (1367 / 2000)).1
  have hpair : pairEnergy X (i, j) < morsePair (1367 / 2000 : ℝ) := by
    have h1 : pairEnergy X (i, j) ≤ ((6 + target + 4388240251 / 250000000 : ℚ) : ℝ) := hbound
    linarith only [h1, hlt, hmem]
  by_contra! hn
  have hpos : 0 < morseDistance X i j := by
    by_contra hz
    have h0 : morseDistance X i j = 0 := le_antisymm (le_of_not_gt hz) (morseDistance_nonneg X i j)
    have hpair0 : pairEnergy X (i, j) = morsePair 0 := by
      simp [pairEnergy, h0]
    have hdec : morsePair (1367 / 2000 : ℝ) < morsePair 0 := by
      have := morsePair_strictAntiOn
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
        (show (1367 / 2000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
        (by norm_num : (0 : ℝ) < 1367 / 2000)
      exact this
    linarith only [hpair0, hpair, hdec]
  have hle' : morsePair (1367 / 2000 : ℝ) ≤ morsePair (morseDistance X i j) := by
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact le_of_lt (morsePair_strictAntiOn
        (show morseDistance X i j ∈ Set.Icc (0 : ℝ) 1 from
          ⟨hpos.le, hlt.le.trans (by norm_num)⟩)
        (show (1367 / 2000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) hlt)
    · rw [heq]
  have hpair' : morsePair (morseDistance X i j) = pairEnergy X (i, j) := rfl
  linarith only [hle', hpair, hpair']

theorem long_weak {r : ℝ} (hr : (3987 : ℝ) / 5000 ≤ r) (hw : -(3 / 10 : ℝ) ≤ morsePair r) :
    (160397 : ℝ) / 100000 ≤ r := by
  have h1 : morsePair (3987 / 5000 : ℝ) < -(3 / 10) := by
    have hq := morsePair_bounds_arith.2.1
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hq
    have hmem := (mem_morsePairInterval (3987 / 5000)).2
    linarith only [hcast, hmem]
  have h2 : morsePair (160397 / 100000 : ℝ) < -(3 / 10) := by
    have hq := morsePair_bounds_arith.2.2.1
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hq
    have hmem := (mem_morsePairInterval (160397 / 100000)).2
    linarith only [hcast, hmem]
  by_contra! hr'
  rcases le_total r 1 with h | h
  · have hmono : morsePair r ≤ morsePair (3987 / 5000 : ℝ) := by
      rcases lt_or_eq_of_le hr with hlt | heq
      · exact le_of_lt (morsePair_strictAntiOn
          (show (3987 / 5000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
          (show r ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, h⟩) hlt)
      · rw [heq]
    linarith only [hmono, hw, h1]
  · have hmono : morsePair r ≤ morsePair (160397 / 100000 : ℝ) :=
      morsePair_strictMonoOn.monotoneOn
        (show r ∈ Set.Ici (1 : ℝ) from h)
        (show (160397 / 100000 : ℝ) ∈ Set.Ici (1 : ℝ) from by norm_num) hr'.le
    linarith only [hmono, hw, h2]

def Separated (X : Config) : Prop :=
  ∀ i j, i ≠ j → (3987 : ℝ) / 5000 ≤ morseDistance X i j

theorem pair_field_eight {a b : ℝ} (h : (1265 : ℝ) / 512 ≤ a + b) :
    (-14873 : ℝ) / 10000 ≤ morsePair a + morsePair b := by
  have hq : ((QInterval.point (3 * (2 - 1265 / 512))).exp 18).hi ≤ 4873 / 20000 := by
    decide +kernel
  have hm := QInterval.mem_exp (QInterval.mem_point (3 * (2 - 1265 / 512))) 18
  have hcast : ((3 * (2 - 1265 / 512) : ℚ) : ℝ) = 3 * (2 - (1265 : ℝ) / 512) := by
    push_cast
    ring
  have hupper : Real.exp (3 * (2 - (1265 : ℝ) / 512)) ≤ (4873 / 20000 : ℝ) := by
    have h := hm.2.trans (Rat.cast_le.mpr hq)
    rw [hcast] at h
    have hcast2 : ((4873 / 20000 : ℚ) : ℝ) = (4873 / 20000 : ℝ) := by norm_num
    rwa [hcast2] at h
  have ht : morseU a * morseU b ≤ 4873 / 20000 := by
    rw [morseU, morseU, ← Real.exp_add]
    have hexp : rho * (1 - a) + rho * (1 - b) = 3 * (2 - (a + b)) := by
      unfold rho; ring
    rw [hexp]
    exact (Real.exp_le_exp.mpr (by linarith only [h])).trans hupper
  unfold morsePair
  nlinarith only [ht, sq_nonneg (morseU a + morseU b - 1)]

theorem large_pair {r : ℝ} (d l : ℚ) (h : (d : ℝ) ≤ r)
    (hd : 1 ≤ d) (hl : l ≤ (morsePairInterval d).lo) :
    (l : ℝ) ≤ morsePair r := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm := (mem_morsePairInterval d).1
  have hl' : (l : ℝ) ≤ morsePair (d : ℝ) :=
    (Rat.cast_le.mpr hl).trans hm
  exact hl'.trans ((morsePair_strictMonoOn.monotoneOn hd' (hd'.trans h) h))

theorem field_sum {X : ConfigN 8} {i j : Fin 8} (hij : i ≠ j) {l : ℝ}
    (hh : ∀ a b, morseDistance X i j ≤ a + b → l ≤ morsePair a + morsePair b) :
    (6 : ℝ) * l ≤ ∑ k ∈ others i j, (pairEnergy X (i, k) + pairEnergy X (j, k)) := by
  have he (k : Fin 8) (_ : k ∈ others i j) :
      l ≤ pairEnergy X (i, k) + pairEnergy X (j, k) :=
    hh _ _ (by rw [dist_eq X j k]; exact dist_triangle X i k j)
  have hcard : (others i j).card = 6 := by
    rw [others_card hij]
  have := Finset.sum_le_sum he
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at this
  norm_num at this ⊢
  exact this

theorem diameter_eight (prior : SevenFloor) {X : Config} (hf : CollisionFree X)
    (hu : energy X ≤ (target : ℝ)) {i j : Fin 8} (hij : i ≠ j) :
    morseDistance X i j < (1265 : ℝ) / 512 := by
  by_contra! h
  let f := fun a b => pairEnergy X (a, b)
  have hs : ∀ a b, f a b = f b a := fun a b => pairEnergy_symm X a b
  have h₁0 : (-4388240251 : ℝ) / 250000000 ≤ retainedEnergy X {j} := prior X hf j
  have h₂0 : (-4388240251 : ℝ) / 250000000 ≤ retainedEnergy X {i} := prior X hf i
  have h₁ : (-4388240251 : ℝ) / 250000000 ≤ kept f {i, j} + ∑ k ∈ others i j, f i k := by
    have hh := h₁0
    rw [show retainedEnergy X {j} = kept f {j} from (kept_pairEnergy X {j}).symm,
      split_retained f hs hij] at hh
    exact hh
  have h₂ : (-4388240251 : ℝ) / 250000000 ≤ kept f {i, j} + ∑ k ∈ others i j, f j k := by
    have hh := h₂0
    rw [show retainedEnergy X {i} = kept f {i} from (kept_pairEnergy X {i}).symm,
      split_retained f hs hij.symm, Finset.pair_comm j i,
      show others j i = others i j from Finset.erase_right_comm] at hh
    exact hh
  have hc := field_sum (X := X) hij (fun _ _ hh => pair_field_eight (h.trans hh))
  have hp : (-603 / 25000 : ℝ) ≤ f i j := by
    have hq := morsePair_bounds_arith.2.2.2
    have hl := large_pair (1265 / 512) (-2412 / 100000) (by simpa using h) (by decide +kernel) hq
    have hl' : (-603 / 25000 : ℝ) ≤ morsePair (morseDistance X i j) := by
      norm_num at hl
      linarith only [hl]
    exact hl'
  have he : energy X = kept f {i, j} + f i j + ∑ k ∈ others i j, (f i k + f j k) := by
    rw [energy_eq_sum]
    change ∑ p ∈ unorderedPairs 8, f p.1 p.2 = _
    exact split_all f hs hij
  have hsum : (∑ k ∈ others i j, (f i k + f j k)) =
      (∑ k ∈ others i j, f i k) + ∑ k ∈ others i j, f j k := Finset.sum_add_distrib
  have htarget : (target : ℝ) = -2204290079 / 100000000 := by norm_num [target]
  norm_num [htarget] at hu
  norm_num at h₁ h₂ hc hp
  linarith only [hu, he, h₁, h₂, hc, hp, hsum]

theorem weak_budget (X : Config) (_hf : CollisionFree X) (hu : energy X ≤ (target : ℝ)) :
    (weak X).card ≤ 8 := by
  by_contra hle
  have hw : 9 ≤ (weak X).card := by omega
  let W := weak X
  let R := (unorderedPairs 8).filter fun p => ¬ (-(3 / 10 : ℝ) ≤ pairEnergy X p)
  have hsum : energy X = (∑ p ∈ W, pairEnergy X p) + (∑ p ∈ R, pairEnergy X p) := by
    rw [energy_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not (unorderedPairs 8)
      (fun p => -(3 / 10 : ℝ) ≤ pairEnergy X p) (pairEnergy X)).symm
  have hW : -(3 / 10 : ℝ) * (W.card : ℝ) ≤ ∑ p ∈ W, pairEnergy X p := by
    have := Finset.sum_le_sum (s := W) (f := fun _ => (-(3 / 10 : ℝ)))
      (g := fun p => pairEnergy X p) (fun p hp => (Finset.mem_filter.mp hp).2)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
  have hR : -(R.card : ℝ) ≤ ∑ p ∈ R, pairEnergy X p := by
    have := Finset.sum_le_sum (s := R) (f := fun _ => (-1 : ℝ))
      (g := fun p => pairEnergy X p) (fun p _ => morsePair_ge_neg_one (morseDistance X p.1 p.2))
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard : (W.card : ℝ) + (R.card : ℝ) = 28 := by
    have h := Finset.card_filter_add_card_filter_not (s := unorderedPairs 8)
      (p := fun p => -(3 / 10 : ℝ) ≤ pairEnergy X p)
    rw [unorderedPairs_card_eight] at h
    exact_mod_cast h
  have htarget : (target : ℝ) = -2204290079 / 100000000 := by norm_num [target]
  norm_num [htarget] at hu
  have hw' : (9 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hw
  linarith only [hsum, hW, hR, hcard, hw', hu]

end FormalChemResearch.Morse8GlobalMin
