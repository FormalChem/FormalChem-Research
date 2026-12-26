module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJA2ThetaPoisson.Part1

@[expose] public section




/-!
The two successive one-dimensional Poisson transformations below are adapted from
OpenAI, openai/math, family 090, OAI/Analysis/Triangular/Energy/Theta.lean
(Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1).
The quadratic form, covolume and potential conventions here are those of the LJ modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Filter Asymptotics MeasureTheory Set
open scoped Topology
open LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness

namespace LJA2ThetaPoisson


theorem ewald_aux (n : ℕ) :
    (((n + 1).factorial : ℝ) * Real.pi ^ (-((n + 2 : ℕ) : ℤ))) *
      (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ (n + 2)) =
    tStar ^ (n + 2) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) +
      ∑' p : A2Index, ewaldTerm (n + 2) (shellQ p) := by
  have hi := theta_integrable (n + 1) (by omega)
  have hlo := hi.mono_set (show Ioc (0 : ℝ) tStar ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hhi := hi.mono_set (Ioi_subset_Ioi tStar_pos.le)
  have hpoly : IntegrableOn (fun t => tStar * t ^ n - t ^ (n + 1)) (Ioc 0 tStar) :=
    ((show Continuous (fun t => tStar * t ^ n - t ^ (n + 1)) by fun_prop
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := invert_small_integral n
  rw [integral_sub hlo hpoly, elementary_correction] at h
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlo hhi
  rw [Ioc_union_Ioi_eq_Ioi tStar_pos.le, theta_mellin _ (by omega)] at hsplit
  rw [hsplit, (theta_upper (n + 1) (by omega)).tsum_eq]
  rw [← h]
  ring

theorem ewaldTerm_summable (s : ℕ) (hs : 2 ≤ s) :
    Summable (fun p : A2Index => ewaldTerm s (shellQ p)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (theta_upper (n + 1) (by omega)).summable

theorem ewald_identity (s : ℕ) (hs : 2 ≤ s) :
    ((s - 1).factorial : ℝ) * Real.pi ^ (-(s : ℤ)) *
      (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ s) =
    tStar ^ s / ((s : ℝ) * (s - 1 : ℝ)) +
      ∑' p : A2Index, ewaldTerm s (shellQ p) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 by push_cast; ring,
    show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; rfl]
  exact ewald_aux n

theorem Z_A2_6_ewald :
    2 * Real.pi ^ (-(3 : ℤ)) * Z_A2_6 = tStar ^ 3 / (3 * 2) +
      ∑' p : A2Index, (I1 3 (shellQ p) + tStar ^ 5 * I2 3 (shellQ p)) := by
  have h := ewald_identity 3 (by decide)
  norm_num [Nat.factorial, ewaldTerm, shellQ, Z_A2_6] at h ⊢
  exact h

theorem Z_A2_12_ewald :
    120 * Real.pi ^ (-(6 : ℤ)) * Z_A2_12 = tStar ^ 6 / (6 * 5) +
      ∑' p : A2Index, (I1 6 (shellQ p) + tStar ^ 11 * I2 6 (shellQ p)) := by
  have h := ewald_identity 6 (by decide)
  norm_num [Nat.factorial, ewaldTerm, shellQ, Z_A2_12] at h ⊢
  exact h


/-! Enumeration up to the last retained shell. -/
def ewaldShells : List (ℤ × ℕ) :=
  [(1,6), (3,6), (4,6), (7,12), (9,6), (12,6), (13,12), (16,6), (19,12), (21,12), (25,6)]

def smallPoints : Finset A2Index :=
  ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).subtype
    (fun p => p ≠ (0,0))).filter (fun p => shellQ p ≤ 25)

theorem coords_le_five (m n : ℤ) (h : a2QuadForm m n ≤ 25) :
    -5 ≤ m ∧ m ≤ 5 := by
  have hq : 3 * m ^ 2 ≤ 4 * a2QuadForm m n := by
    unfold a2QuadForm
    nlinarith [sq_nonneg (m + 2 * n)]
  constructor
  · by_contra! hm
    have : m ≤ -6 := by omega
    nlinarith
  · by_contra! hm
    have : 6 ≤ m := by omega
    nlinarith

theorem mem_smallPoints (p : A2Index) : p ∈ smallPoints ↔ shellQ p ≤ 25 := by
  simp only [smallPoints, Finset.mem_filter, Finset.mem_subtype, Finset.mem_product, Finset.mem_Icc]
  refine and_iff_right_of_imp ?_
  intro h
  refine ⟨coords_le_five _ _ h, coords_le_five p.1.2 p.1.1 ?_⟩
  rw [show a2QuadForm p.1.2 p.1.1 = shellQ p by unfold shellQ a2QuadForm; ring]
  exact h

theorem shellQ_ge_27 {p : A2Index} (hp : 25 < shellQ p) : 27 ≤ shellQ p := by
  have hm : shellQ p % 36 ∈ mod36Residues := a2QuadForm_mod_36 _ _
  by_contra! h
  rw [show shellQ p = 26 by omega] at hm
  exact (by decide : (26 : ℤ) % 36 ∉ mod36Residues) hm

theorem smallPoints_card : smallPoints.card = 90 := by decide +kernel

theorem ewaldShells_exact :
    (ewaldShells.map Prod.fst).Nodup ∧
    (∀ p ∈ smallPoints, shellQ p ∈ ewaldShells.map Prod.fst) ∧
    (∀ z ∈ ewaldShells, (smallPoints.filter (fun p => shellQ p = z.1)).card = z.2) := by
  decide +kernel

theorem sum_smallPoints (f : ℤ → ℝ) :
    ∑ p ∈ smallPoints, f (shellQ p) =
      (ewaldShells.map fun z => (z.2 : ℝ) * f z.1).sum := by
  obtain ⟨hn, hmem, hcard⟩ := ewaldShells_exact
  rw [← Finset.sum_fiberwise_of_maps_to (g := shellQ) (t := (ewaldShells.map Prod.fst).toFinset)
    (fun p hp => List.mem_toFinset.mpr (hmem _ hp)) (fun p => f (shellQ p)),
    List.sum_toFinset _ hn, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  dsimp only [Function.comp_apply]
  rw [← hcard z hz]
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2


/-! Normalized moments, in the variables used by the scaled exponential integral. -/
def normalizedEwaldTerm (s : ℕ) (q : ℤ) : ℝ :=
  Real.pi ^ s / ((s - 1).factorial : ℝ) * ewaldTerm s q

theorem dual_moment_scale (s : ℕ) (hs : 1 ≤ s) (q : ℤ) :
    tStar ^ (2 * s - 1) * I2 s q =
      tStar ^ s * Real.exp (-(cScale * q)) *
      ∫ u in Ioi (0 : ℝ), Real.exp (-(cScale * q) * u) / (1 + u) ^ s := by
  have h : tStar ^ (2 * s - 1) * tStar ^ (1 - (s : ℤ)) = tStar ^ s := by
    rw [← zpow_natCast, ← zpow_add₀ tStar_pos.ne',
      show ((2 * s - 1 : ℕ) : ℤ) + (1 - (s : ℤ)) = (s : ℤ) by omega, zpow_natCast]
  rw [I2_eq, ← mul_assoc, ← mul_assoc, h, neg_mul]

theorem normalizedEwaldTerm_eq (s : ℕ) (hs : 1 ≤ s) (q : ℤ) (hq : 0 < q) :
    normalizedEwaldTerm s q = Real.exp (-(cScale * q)) *
      ((∑ j ∈ Finset.range s, (cScale * q) ^ j / (j.factorial : ℝ)) / (q : ℝ) ^ s +
        cScale ^ s / ((s - 1).factorial : ℝ) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(cScale * q) * u) / (1 + u) ^ s) := by
  rw [normalizedEwaldTerm, ewaldTerm, I1_eq s hs q hq, dual_moment_scale s hs, neg_mul]
  unfold cScale
  rw [mul_pow, mul_pow]
  field_simp

theorem primal_moment_scale (s : ℕ) (hs : 1 ≤ s) (q : ℤ) :
    I1 s q = tStar ^ s * Real.exp (-(cScale * q)) *
      ∫ u in Ioi (0 : ℝ), (1 + u) ^ (s - 1) * Real.exp (-(cScale * q) * u) := by
  rw [I1, change_upper_variable, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [show -Real.pi * q * (tStar * (1 + u)) =
    -(cScale * q) + -(cScale * q) * u by unfold cScale; ring, Real.exp_add,
    mul_pow, show tStar ^ s = tStar * tStar ^ (s - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hs]]
  ring

theorem exp_integral_bound (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (h : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u ∧ f u ≤ Real.exp (-a * u)) :
    (∫ u in Ioi (0 : ℝ), f u) ≤ 1 / a := by
  have hn := neg_neg_of_pos ha
  refine (integral_mono_of_nonneg ?_ (integrableOn_exp_mul_Ioi hn 0) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (h u hu).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (h u hu).2
  · rw [integral_exp_mul_Ioi hn]
    simp

theorem normalizedEwaldTerm_nonneg (s : ℕ) (q : ℤ) : 0 ≤ normalizedEwaldTerm s q := by
  have ht := tStar_pos
  have h1 : 0 ≤ I1 s q := setIntegral_nonneg measurableSet_Ioi fun t h => by
    have := ht.trans h
    positivity
  have h2 : 0 ≤ I2 s q := setIntegral_nonneg measurableSet_Ioi fun t h => by
    have := ht.trans h
    positivity
  unfold normalizedEwaldTerm ewaldTerm
  positivity

theorem normalizedEwaldTerm_le (s : ℕ) (hs : 1 ≤ s) (q : ℤ)
    (h : ((s - 1 : ℕ) : ℝ) < cScale * q) :
    normalizedEwaldTerm s q ≤ cScale ^ s / ((s - 1).factorial : ℝ) * Real.exp (-(cScale * q)) *
      (1 / (cScale * q - ((s - 1 : ℕ) : ℝ)) + 1 / (cScale * q)) := by
  have hx := (Nat.cast_nonneg (α := ℝ) (s - 1)).trans_lt h
  have ht := tStar_pos
  rw [normalizedEwaldTerm, ewaldTerm, primal_moment_scale s hs, dual_moment_scale s hs,
    ← mul_add, ← mul_assoc, show Real.pi ^ s / ((s - 1).factorial : ℝ) *
      (tStar ^ s * Real.exp (-(cScale * q))) =
      cScale ^ s / ((s - 1).factorial : ℝ) * Real.exp (-(cScale * q)) by
        unfold cScale; rw [mul_pow]; ring]
  apply mul_le_mul_of_nonneg_left _ (by have := cScale_pos; positivity)
  apply add_le_add
  · apply exp_integral_bound _ (sub_pos.mpr h)
    intro u hu
    have hu' : 0 < u := hu
    refine ⟨by positivity, ?_⟩
    rw [show -(cScale * q - ((s - 1 : ℕ) : ℝ)) * u =
      ((s - 1 : ℕ) : ℝ) * u + -(cScale * q) * u by ring, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp u) _) (Real.exp_pos _).le
  · apply exp_integral_bound _ hx
    intro u hu
    have hu' : 0 < u := hu
    exact ⟨by positivity, div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith))⟩

theorem cScale_bounds : 18 / 5 < cScale ∧ cScale < 4 := by
  have h1 : 23 / 20 < tStar := by nlinarith [tStar_sq, tStar_pos]
  have h2 : tStar < 6 / 5 := by nlinarith [tStar_sq, tStar_pos]
  unfold cScale
  constructor
  · nlinarith [Real.pi_gt_d2]
  · nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem exp_cScale_ge : 36 ≤ Real.exp cScale := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18 / 5) 10
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr cScale_bounds.1.le))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_shell_le (n : ℕ) :
    Real.exp (-(cScale * ((n : ℝ) + 27))) ≤ (1 / 36 : ℝ) ^ 27 * (1 / 36 : ℝ) ^ n := by
  rw [Real.exp_neg, mul_comm cScale, show (n : ℝ) + 27 = ((n + 27 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, ← inv_pow, mul_comm, ← pow_add]
  exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) exp_cScale_ge) _


/-! The sign of the completed square distinguishes the two possible second coordinates. -/
abbrev EwaldTailIndex := {p : A2Index // p ∉ smallPoints}

theorem mem_ewaldTail_iff (p : A2Index) : p ∉ smallPoints ↔ 27 ≤ shellQ p := by
  rw [mem_smallPoints]
  exact ⟨fun h => shellQ_ge_27 (lt_of_not_ge h), by omega⟩

def tailOffset (p : EwaldTailIndex) := (shellQ p.1 - 27).toNat

theorem offset_eq (p : EwaldTailIndex) :
    shellQ p.1 = (tailOffset p : ℤ) + 27 := by
  have h := (mem_ewaldTail_iff _).mp p.2
  unfold tailOffset
  omega

theorem first_coord_bound (m n q : ℤ) (hq : 27 ≤ q) (he : a2QuadForm m n = q) :
    -(q / 3) ≤ m ∧ m ≤ q / 3 := by
  have h : m ^ 2 ≤ 2 * q := by
    have h' := a2QuadForm_ge_half_sum_sq m n
    rw [he] at h'
    exact_mod_cast (show (m : ℝ) ^ 2 ≤ 2 * (q : ℝ) by nlinarith [sq_nonneg (n : ℝ)])
  have hq' : 18 * q ≤ q ^ 2 := by nlinarith
  have h1 : -q ≤ 3 * m := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ -q - 3 * m by omega) (show 0 ≤ q - 3 * m by omega)]
  have h2 : 3 * m ≤ q := by
    by_contra! ht
    nlinarith [mul_nonneg (show 0 ≤ 3 * m - q by omega) (show 0 ≤ 3 * m + q by omega)]
  omega

theorem tail_shell_card_le (S : Finset EwaldTailIndex) (q : ℤ) (hq : 27 ≤ q)
    (hS : ∀ p ∈ S, shellQ p.1 = q) : S.card ≤ 2 * q.toNat := by
  let key (p : EwaldTailIndex) : ℤ × Bool :=
    (p.1.1.1, decide (0 ≤ p.1.1.1 + 2 * p.1.1.2))
  let T := Finset.Icc (-(q / 3)) (q / 3) ×ˢ (Finset.univ : Finset Bool)
  have hT : T.card ≤ 2 * q.toNat := by
    simp only [T, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    omega
  refine le_trans (Finset.card_le_card_of_injOn key ?_ ?_) hT
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      (first_coord_bound _ _ q hq (hS _ hp)), Finset.mem_univ _⟩
  · rintro ⟨⟨⟨m,n⟩, hn⟩, hp⟩ hp' ⟨⟨⟨a,b⟩, hb⟩, hr⟩ hr' h
    have hqeq := (hS _ hp').trans (hS _ hr').symm
    change a2QuadForm m n = a2QuadForm a b at hqeq
    have hm : m = a := congrArg Prod.fst h
    subst a
    have hsign : (0 ≤ m + 2 * n) ↔ (0 ≤ m + 2 * b) := by
      simpa only [key, decide_eq_decide] using congrArg Prod.snd h
    have hsq : (m + 2 * n)^2 = (m + 2 * b)^2 := by
      unfold a2QuadForm at hqeq
      linarith
    have hn' : n = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h' <;> omega
    subst b
    rfl

theorem coefficient_le {s : ℕ} (hs : s = 3 ∨ s = 6) :
    cScale ^ s / ((s - 1).factorial : ℝ) ≤ 35 := by
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ cScale_pos.le cScale_bounds.2.le s)
    (by positivity : (0 : ℝ) ≤ (s - 1).factorial)).trans ?_
  rcases hs with rfl | rfl <;> norm_num [Nat.factorial]

theorem tail_shell_le {s : ℕ} (hs : s = 3 ∨ s = 6) (n : ℕ) :
    2 * ((n : ℝ) + 27) * normalizedEwaldTerm s ((n : ℤ) + 27) ≤
      (140 / 3 * (1 / 36 : ℝ) ^ 27) * (1 / 36 : ℝ) ^ n := by
  let q : ℝ := n + 27
  have hq : 27 ≤ q := by unfold q; simp
  have hq' : 0 < q := by linarith
  have hs' : ((s - 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show s - 1 ≤ 5 by omega)
  have hd : 3 * q ≤ cScale * q - ((s - 1 : ℕ) : ℝ) := by nlinarith [cScale_bounds.1]
  have hd' : 3 * q ≤ cScale * q := by nlinarith [cScale_bounds.1]
  have hp : 0 < 3 * q := by positivity
  have hu := normalizedEwaldTerm_le s (by omega) ((n : ℤ) + 27)
  push_cast at hu
  have h := hu (by change _ < cScale * q; linarith)
  have hsum := add_le_add (one_div_le_one_div_of_le hp hd) (one_div_le_one_div_of_le hp hd')
  have hprod := mul_le_mul (coefficient_le hs) (exp_shell_le n) (Real.exp_pos _).le
    (by norm_num : (0 : ℝ) ≤ 35)
  have htot := h.trans (mul_le_mul hprod hsum
    (by have := hp.trans_le hd; have := hp.trans_le hd'; positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 * q by positivity)).trans_eq ?_
  field_simp
  ring

def normalizedEwaldTail (s : ℕ) : ℝ :=
  ∑' p : EwaldTailIndex, normalizedEwaldTerm s (shellQ p.1)

theorem finite_tail_le {s : ℕ} (hs : s = 3 ∨ s = 6) (S : Finset EwaldTailIndex) :
    (∑ p ∈ S, normalizedEwaldTerm s (shellQ p.1)) ≤
      (140 / 3 * (1 / 36 : ℝ) ^ 27) * (1 - 1 / 36)⁻¹ := by
  let r : ℝ := 1 / 36
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ r)
    (by norm_num : r < 1)).mul_left (140 / 3 * r ^ 27)
  rw [← Finset.sum_fiberwise_of_maps_to (g := tailOffset) (t := S.image tailOffset)
    (fun p hp => Finset.mem_image_of_mem tailOffset hp)
    (fun p => normalizedEwaldTerm s (shellQ p.1))]
  refine le_trans (b := ∑ n ∈ S.image tailOffset, 140 / 3 * r ^ 27 * r ^ n) ?_ ?_
  · apply Finset.sum_le_sum
    intro n _
    let T := S.filter (fun p => tailOffset p = n)
    have hT (p) (hp : p ∈ T) : shellQ p.1 = (n : ℤ) + 27 := by
      rw [offset_eq, (Finset.mem_filter.mp hp).2]
    have hcount := tail_shell_card_le T ((n : ℤ) + 27) (by omega) hT
    have hc : (T.card : ℝ) ≤ 2 * ((n : ℝ) + 27) := by
      exact_mod_cast (show T.card ≤ 2 * (n + 27) by omega)
    calc
      _ = ∑ _p ∈ T, normalizedEwaldTerm s ((n : ℤ) + 27) :=
        Finset.sum_congr rfl fun p hp => congrArg _ (hT p hp)
      _ = (T.card : ℝ) * normalizedEwaldTerm s ((n : ℤ) + 27) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (normalizedEwaldTerm_nonneg s _)).trans
        (tail_shell_le hs n)
  · rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum _ (fun i _ => by unfold r; positivity)

theorem normalizedEwaldTail_bounds (s : ℕ) (hs : s = 3 ∨ s = 6) :
    0 ≤ normalizedEwaldTail s ∧ normalizedEwaldTail s < 91 / 10 ^ 42 := by
  constructor
  · exact tsum_nonneg fun _ => normalizedEwaldTerm_nonneg _ _
  · exact lt_of_le_of_lt
      (Real.tsum_le_of_sum_le (fun _ => normalizedEwaldTerm_nonneg s _) (finite_tail_le hs))
      (by norm_num)

theorem Z_A2_6_tail_bound :
    0 ≤ normalizedEwaldTail 3 ∧ normalizedEwaldTail 3 ≤ 4 / 10 ^ 40 :=
  ⟨(normalizedEwaldTail_bounds 3 (Or.inl rfl)).1,
    (normalizedEwaldTail_bounds 3 (Or.inl rfl)).2.le.trans (by norm_num)⟩

theorem Z_A2_12_tail_bound :
    0 ≤ normalizedEwaldTail 6 ∧ normalizedEwaldTail 6 ≤ 4 / 10 ^ 40 :=
  ⟨(normalizedEwaldTail_bounds 6 (Or.inr rfl)).1,
    (normalizedEwaldTail_bounds 6 (Or.inr rfl)).2.le.trans (by norm_num)⟩

def ewaldFinite (s : ℕ) : ℝ :=
  cScale ^ s / (((s - 1).factorial : ℝ) * s * (s - 1 : ℝ)) +
    (ewaldShells.map fun z => (z.2 : ℝ) * normalizedEwaldTerm s z.1).sum

theorem ewald_finite_add_tail (s : ℕ) (hs : 2 ≤ s) :
    (∑' p : A2Index, (shellQ p : ℝ)⁻¹ ^ s) = ewaldFinite s + normalizedEwaldTail s := by
  let c := Real.pi ^ s / ((s - 1).factorial : ℝ)
  have hnorm : c * (((s - 1).factorial : ℝ) * Real.pi ^ (-(s : ℤ))) = 1 := by
    unfold c
    rw [zpow_neg, zpow_natCast]
    field_simp
  have ht : Summable (fun p => normalizedEwaldTerm s (shellQ p)) :=
    (ewaldTerm_summable s hs).mul_left c
  have h := congrArg (c * ·) (ewald_identity s hs)
  rw [← mul_assoc, hnorm, one_mul, mul_add, ← tsum_mul_left] at h
  rw [h]
  change c * _ + (∑' p, normalizedEwaldTerm s (shellQ p)) = _
  rw [← ht.sum_add_tsum_compl (s := smallPoints), sum_smallPoints, ← add_assoc]
  unfold ewaldFinite normalizedEwaldTail
  congr 2
  unfold c cScale
  rw [mul_pow, div_mul_div_comm, mul_assoc ((s - 1).factorial : ℝ)]

theorem Z_A2_6_ewald_finite : Z_A2_6 = ewaldFinite 3 + normalizedEwaldTail 3 :=
  ewald_finite_add_tail 3 (by decide)

theorem Z_A2_12_ewald_finite : Z_A2_12 = ewaldFinite 6 + normalizedEwaldTail 6 :=
  ewald_finite_add_tail 6 (by decide)

end LJA2ThetaPoisson
end
