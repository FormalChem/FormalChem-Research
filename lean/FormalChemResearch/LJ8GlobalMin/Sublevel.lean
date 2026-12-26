module

public import FormalChemResearch.LJ8GlobalMin.Witness

/-!
# Sublevel separation and diameter bounds

Two analytic sublevel bounds for the LJ8 energy ceiling `U8`:

* the energy-only separation estimate `r_min > 5/6` (and the sharper
  `8364/10000`, `83647/100000`), obtained from the `LJ7` floor by deleting one
  particle;
* the diameter bound `D8 < 24827/10000`, obtained from a rational two-centre
  partition of `[1, D8/2]` together with the `LJ6` floor.

Both statements take the corresponding subcluster lower bound as an explicit
hypothesis `hL7` / `hL6`; those floors are the certificate interface between the
subcluster layer and the LJ8 layer.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-! ### Relabelling and induced subclusters -/

theorem relabel_pair (a b : Fin 8) (hij : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 8), σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 8) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 8) ≠ 1) hn, τ]
  · simp [τ]

/-- The energy of a `(M+1)`-particle configuration restricted to the complement of `i`
equals the energy of the `M`-particle configuration obtained by deleting `i`. -/
theorem inducedEnergy_erase {M : ℕ} (X : Config 3 (M + 1)) (i : Fin (M + 1)) :
    inducedEnergy X (Finset.univ.erase i) =
      energy M (fun j => X (i.succAbove j)) := by
  classical
  rw [inducedEnergy, energy_eq_sum_unordered]
  symm
  let embed (p : Fin M × Fin M) := (i.succAbove p.1, i.succAbove p.2)
  have hlt (a b : Fin M) : i.succAbove a < i.succAbove b ↔ a < b :=
    (Fin.strictMono_succAbove i).lt_iff_lt
  have hmem (p : Fin (M + 1) × Fin (M + 1)) :
      p ∈ inducedPairs (Finset.univ.erase i) ↔ p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i := by
    simp [inducedPairs, unorderedPairs]
  refine Finset.sum_nbij embed ?_ ?_ ?_ ?_
  · intro p hp
    exact (hmem _).2 ⟨(hlt _ _).2 (Finset.mem_filter.mp hp).2,
      Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩
  · intro a _ b _ hab
    exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst hab))
      (Fin.succAbove_right_injective (congrArg Prod.snd hab))
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, ha, hb⟩ := (hmem (a, b)).1 hp
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hb
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt _ _).1 hab⟩, rfl⟩
  · intro p _
    rfl

/-! ### Energy-only separation from the `LJ7` floor -/

theorem lj8_sublevel_rmin_83647
    (hL7 : ∀ Y : Config 3 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ energy 7 Y)
    (X : Config 3 8) (hfree : CollisionFree X)
    (hE : energy 8 X ≤ U8)
    (i j : Fin 8) (hij : i ≠ j) : (83647 / 100000 : ℝ) ^ 2 < sqDist X i j := by
  let Y : Config 3 7 := fun k => X (i.succAbove k)
  have hY : CollisionFree Y := fun a b hab =>
    hfree _ _ (Fin.succAbove_right_injective.ne hab)
  have hcluster : -(165053841681 : ℝ) / 10000000000 ≤ inducedEnergy X (Finset.univ.erase i) := by
    rw [inducedEnergy_erase]
    exact hL7 Y hY
  rw [energy_eq_induced_add_star X i, ← Finset.sum_erase_add _
    (fun k => ljPair (sqDist X i k)) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at hE
  have hcard : ((Finset.univ.erase i).erase j).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  have hrest : -(6 : ℝ) ≤
      ∑ k ∈ (Finset.univ.erase i).erase j, ljPair (sqDist X i k) := by
    simpa [hcard] using Finset.sum_le_sum (s := (Finset.univ.erase i).erase j)
      (fun k _ => ljPair_ge_neg_one (sqDist X i k))
  have hpair : ljPair (sqDist X i j) < (26839 : ℝ) / 10000 := by
    unfold U8 at hE
    linarith only [hE, hcluster, hrest]
  have hcut : (2684 : ℝ) / 1000 < ljPair ((83647 / 100000 : ℝ) ^ 2) := by
    norm_num [ljPair_eq]
  by_contra! h
  have hmono := ljPair_strictAntiOn.antitoneOn
    (show sqDist X i j ∈ Set.Ioc (0 : ℝ) 1 from ⟨hfree i j hij, h.trans (by norm_num)⟩)
    (show ((83647 / 100000 : ℝ) ^ 2) ∈ Set.Ioc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) h
  linarith only [hpair, hcut, hmono]

theorem lj8_sublevel_rmin_8364
    (hL7 : ∀ Y : Config 3 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ energy 7 Y)
    (X : Config 3 8) (hfree : CollisionFree X)
    (hE : energy 8 X ≤ U8)
    (i j : Fin 8) (hij : i ≠ j) : (8364 / 10000 : ℝ) ^ 2 < sqDist X i j :=
  (show (8364 / 10000 : ℝ) ^ 2 < (83647 / 100000 : ℝ) ^ 2 by norm_num).trans
    (lj8_sublevel_rmin_83647 hL7 X hfree hE i j hij)

theorem lj8_sublevel_rmin_5_6
    (hL7 : ∀ Y : Config 3 7, CollisionFree Y → -(165053841681 : ℝ) / 10000000000 ≤ energy 7 Y)
    (X : Config 3 8) (hfree : CollisionFree X)
    (hE : energy 8 X ≤ U8)
    (i j : Fin 8) (hij : i ≠ j) : (5 / 6 : ℝ) ^ 2 < sqDist X i j :=
  (show (5 / 6 : ℝ) ^ 2 < (8364 / 10000 : ℝ) ^ 2 by norm_num).trans
    (lj8_sublevel_rmin_8364 hL7 X hfree hE i j hij)

/-! ### Energy-only diameter bound -/

/-- Unordered-pair energy sum. -/
abbrev pairSumU {N : ℕ} (f : ℝ → ℝ) (X : Config 3 N) : ℝ :=
  ∑ p ∈ unorderedPairs N, f (sqDist X p.1 p.2)

theorem pairSum_succ {n : ℕ} (f : ℝ → ℝ) (X : Config 3 (n + 1)) :
    pairSumU f X = (∑ i : Fin n, f (sqDist X 0 i.succ)) + pairSumU f (X ∘ Fin.succ) := by
  simp only [pairSumU, unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]
    rfl

theorem pairSum_eight (f : ℝ → ℝ) (X : Config 3 8) :
    pairSumU f X = f (sqDist X 0 1) +
      (∑ k : Fin 6, (f (sqDist X 0 k.succ.succ) + f (sqDist X 1 k.succ.succ))) +
      pairSumU f (fun k : Fin 6 => X k.succ.succ) := by
  rw [pairSum_succ, pairSum_succ, Fin.sum_univ_succ, Finset.sum_add_distrib]
  simp only [add_assoc]
  rfl

theorem energy_eq_pairSumU {N : ℕ} (X : Config 3 N) : energy N X = pairSumU ljPair X :=
  energy_eq_sum_unordered N X

private def radial (x : ℚ) : ℚ := (x ^ 2)⁻¹ ^ 6 - 2 * (x ^ 2)⁻¹ ^ 3

private def checkField (a : ℚ) : List ℚ → Bool
  | [] => decide (1 ≤ a ∧ -118348 / 100000 ≤ radial a + radial a)
  | b :: bs =>
    decide (1 ≤ a ∧ 1 ≤ 24827 / 10000 - b ∧
      -118348 / 100000 ≤ radial a + radial (24827 / 10000 - b)) && checkField b bs

private theorem radial_le {a : ℚ} {x : ℝ} (ha : 1 ≤ a) (h : (a : ℝ) ≤ x) :
    (radial a : ℝ) ≤ ljPair (x ^ 2) := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := one_le_pow₀ h1
  have h3 := pow_le_pow_left₀ (zero_le_one.trans h1) h 2
  unfold radial
  push_cast
  simp only [← ljPair_eq]
  exact ljPair_strictMonoOn.monotoneOn h2 (h2.trans h3) h3

private theorem checkField_sound (bs : List ℚ) (a : ℚ) (h : checkField a bs = true)
    (x y : ℝ) (ha : (a : ℝ) ≤ x) (hxy : x ≤ y) (hd : (24827 / 10000 : ℝ) ≤ x + y) :
    -118348 / 100000 ≤ ljPair (x ^ 2) + ljPair (y ^ 2) := by
  induction bs generalizing a with
  | nil =>
    simp only [checkField, decide_eq_true_eq] at h
    refine le_trans ?_ (add_le_add (radial_le h.1 ha) (radial_le h.1 (ha.trans hxy)))
    exact_mod_cast h.2
  | cons b bs ih =>
    simp only [checkField, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total (b : ℝ) x with hb | hb
    · exact ih b h.2 hb
    have hy : ((24827 / 10000 - b : ℚ) : ℝ) ≤ y := by
      push_cast
      linarith
    refine le_trans ?_ (add_le_add (radial_le h.1.1 ha) (radial_le h.1.2.1 hy))
    exact_mod_cast h.1.2.2

-- Endpoints in millionths. At the last endpoint both radii are bounded below.
private def grid : List ℚ :=
  ([1005865, 1007539, 1008593, 1009377, 1010019, 1010581, 1011098, 1011596,
    1012093, 1012608, 1013160, 1013773, 1014477, 1015317, 1016361, 1017721,
    1019590, 1022329, 1026665, 1034205, 1048812, 1079998, 1146284, 1241350] : List ℚ).map
    (· / 1000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem grid_ok : checkField 1 grid = true := by decide +kernel

theorem two_center_bound (x y : ℝ) (hd : (24827 / 10000 : ℝ) ≤ x + y) :
    -118348 / 100000 ≤ ljPair (x ^ 2) + ljPair (y ^ 2) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this y x (by linarith) (by linarith)
  have ht : ljPair ((max 1 x) ^ 2) ≤ ljPair (x ^ 2) := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]
    rw [max_eq_left h]
    rw [show ljPair ((1 : ℝ) ^ 2) = -1 by norm_num [ljPair_eq]]
    exact ljPair_ge_neg_one _
  apply le_trans _ (add_le_add_left ht _)
  apply checkField_sound grid 1 grid_ok
  · simp
  · exact max_le (by linarith) hxy
  · exact hd.trans (add_le_add_left (le_max_right _ _) _)

/-- Triangle inequality for the distance induced by `sqDist`. -/
theorem sqrt_sqDist_triangle {N : ℕ} (X : Config 3 N) (a b c : Fin N) :
    Real.sqrt (sqDist X a c) ≤ Real.sqrt (sqDist X a b) + Real.sqrt (sqDist X b c) := by
  have hq1 : 0 ≤ sqDist X a b := sqDist_nonneg X a b
  have hq2 : 0 ≤ sqDist X b c := sqDist_nonneg X b c
  have hq3 : 0 ≤ sqDist X a c := sqDist_nonneg X a c
  have hsplit : sqDist X a c = sqDist X a b + sqDist X b c +
      2 * ∑ k : Fin 3, (X a k - X b k) * (X b k - X c k) := by
    simp only [sqDist, dotProduct, Pi.sub_apply, Fin.sum_univ_three]
    ring
  have hcs : (∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ^ 2 ≤
      sqDist X a b * sqDist X b c := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 3)))
      (f := fun k => X a k - X b k) (g := fun k => X b k - X c k)
    have h' : (∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ^ 2 ≤
        (∑ k : Fin 3, (X a k - X b k) ^ 2) * (∑ k : Fin 3, (X b k - X c k) ^ 2) := by
      simpa [Fin.sum_univ_three] using h
    simpa [sqDist, dotProduct, pow_two] using h'
  have hsq1 := Real.sq_sqrt hq1
  have hsq2 := Real.sq_sqrt hq2
  have hcross : (∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ≤
      Real.sqrt (sqDist X a b) * Real.sqrt (sqDist X b c) := by
    have h1 : (∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ≤
        |∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)| := le_abs_self _
    have h2 : |∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)| =
        Real.sqrt ((∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]
    have h3 : Real.sqrt ((∑ k : Fin 3, (X a k - X b k) * (X b k - X c k)) ^ 2) ≤
        Real.sqrt (sqDist X a b * sqDist X b c) := Real.sqrt_le_sqrt hcs
    have h4 : Real.sqrt (sqDist X a b * sqDist X b c) =
        Real.sqrt (sqDist X a b) * Real.sqrt (sqDist X b c) :=
      Real.sqrt_mul hq1 _
    linarith only [h1, h2, h3, h4]
  have hsquare : sqDist X a c ≤
      (Real.sqrt (sqDist X a b) + Real.sqrt (sqDist X b c)) ^ 2 := by
    rw [hsplit]
    nlinarith [hcross, hsq1, hsq2]
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

private theorem diameter01
    (hL6 : ∀ Y : Config 3 6, CollisionFree Y → -(3267 : ℝ) / 257 ≤ energy 6 Y)
    (X : Config 3 8) (hf : CollisionFree X) (he : energy 8 X ≤ U8) :
    sqDist X 0 1 < (24827 / 10000 : ℝ) ^ 2 := by
  by_contra hnot
  have hge : (24827 / 10000 : ℝ) ^ 2 ≤ sqDist X 0 1 := le_of_not_gt hnot
  have hd : (24827 / 10000 : ℝ) ≤ Real.sqrt (sqDist X 0 1) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 24827 / 10000 by norm_num)]
    exact Real.sqrt_le_sqrt hge
  have htri (k : Fin 6) : (24827 / 10000 : ℝ) ≤
      Real.sqrt (sqDist X 0 k.succ.succ) + Real.sqrt (sqDist X 1 k.succ.succ) := by
    have h1 := sqrt_sqDist_triangle X 0 k.succ.succ 1
    rw [sqDist_comm X k.succ.succ 1] at h1
    linarith only [hd, h1]
  have hs (k : Fin 6) : -118348 / 100000 ≤
      ljPair (sqDist X 0 k.succ.succ) + ljPair (sqDist X 1 k.succ.succ) := by
    have h := two_center_bound (Real.sqrt (sqDist X 0 k.succ.succ))
      (Real.sqrt (sqDist X 1 k.succ.succ)) (by
        have := htri k; linarith)
    simpa only [Real.sq_sqrt (sqDist_nonneg X 0 k.succ.succ),
      Real.sq_sqrt (sqDist_nonneg X 1 k.succ.succ)] using h
  have hs6 := Finset.sum_le_sum (s := Finset.univ) (fun k (_ : k ∈ Finset.univ) => hs k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs6
  have hv := hL6 (fun k : Fin 6 => X k.succ.succ)
    (fun a b ne => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne ne)))
  have h1 : (1 : ℝ) ≤ (24827 / 10000 : ℝ) ^ 2 := by norm_num
  have hm := ljPair_strictMonoOn.monotoneOn h1 (h1.trans hge) hge
  have hu : -(854 : ℝ) / 100000 ≤ ljPair ((24827 / 10000 : ℝ) ^ 2) := by
    norm_num [ljPair_eq]
  have hu' : -(854 : ℝ) / 100000 ≤ ljPair (sqDist X 0 1) := hu.trans hm
  have he' : pairSumU ljPair X ≤ U8 := by rwa [energy_eq_pairSumU] at he
  rw [pairSum_eight] at he'
  have hv' : -(3267 : ℝ) / 257 ≤ pairSumU ljPair (fun k : Fin 6 => X k.succ.succ) := by
    rw [← energy_eq_pairSumU]; exact hv
  unfold U8 at he'
  norm_num at hs6 he'
  have ht := (add_le_add (add_le_add hu' hs6) hv').trans he'
  norm_num at ht

theorem lj8_sublevel_diameter_bound
    (hL6 : ∀ Y : Config 3 6, CollisionFree Y → -(3267 : ℝ) / 257 ≤ energy 6 Y)
    (X : Config 3 8) (hf : CollisionFree X) (he : energy 8 X ≤ U8) (i j : Fin 8) :
    sqDist X i j < (24827 / 10000 : ℝ) ^ 2 := by
  by_cases hij : i = j
  · subst hij
    simp [sqDist, dotProduct]
  obtain ⟨σ, ha, hb⟩ := relabel_pair i j hij
  have hfree : CollisionFree (permute X σ) := fun a b ne => hf _ _ (σ.injective.ne ne)
  have hE : energy 8 (permute X σ) ≤ U8 := by
    rw [energy_permute]; exact he
  have h := diameter01 hL6 (permute X σ) hfree hE
  have e0 : sqDist (permute X σ) 0 1 = sqDist X i j := by
    change sqDist X (σ 0) (σ 1) = sqDist X i j
    rw [ha, hb]
  rwa [e0] at h

end FormalChemResearch.LJ8GlobalMin
