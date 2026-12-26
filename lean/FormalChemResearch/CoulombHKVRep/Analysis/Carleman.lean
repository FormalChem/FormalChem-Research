module

public import FormalChemResearch.CoulombHKVRep.Analysis.Bregman
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Unconditional 3D Coulomb Carleman estimates

Monic-polynomial sublevel measure bounds by equal-volume interpolation, Almgren frequency
monotonicity, doubling solid-ball propagation, holomorphic ratio scale invariance, the
tube–Remez power law, the conditional Theorem 6B composition into Bregman and
Wasserstein-`W₂` exponents, and the polar Carleman weight identities and angular absorption.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace FormalChemResearch.CoulombHKVRep.Analysis.Carleman

private theorem distribution_increment {K : Set ℝ} (hK : IsCompact K)
    {x y : ℝ} (hxy : x ≤ y) :
    volume.real (K ∩ Set.Iic y) - volume.real (K ∩ Set.Iic x) ∈ Set.Icc 0 (y - x) := by
  have hsub : K ∩ Set.Iic x ⊆ K ∩ Set.Iic y :=
    Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hxy)
  rw [← measureReal_sdiff hsub (hK.measurableSet.inter measurableSet_Iic)
    (measure_ne_top_of_subset Set.inter_subset_left hK.measure_lt_top.ne)]
  refine ⟨measureReal_nonneg, ?_⟩
  have hdiff : (K ∩ Set.Iic y) \ (K ∩ Set.Iic x) ⊆ Set.Ioc x y := by
    rintro z ⟨⟨hz, hzy⟩, h⟩
    exact ⟨lt_of_not_ge fun hzx ↦ h ⟨hz, hzx⟩, hzy⟩
  exact (measureReal_mono hdiff (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq (Real.volume_real_Ioc_of_le hxy)

-- A level attained in a gap of `K` is also attained at its left endpoint.
private theorem distribution_quantile {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (u : ℝ) (hu : u ∈ Set.Icc 0 (volume.real K)) :
    ∃ x, IsLeast {x | x ∈ K ∧ volume.real (K ∩ Set.Iic x) = u} x := by
  let F (x : ℝ) := volume.real (K ∩ Set.Iic x)
  have hdist (x y : ℝ) (h : x ≤ y) : dist (F x) (F y) ≤ dist x y := by
    obtain ⟨h₁, h₂⟩ := distribution_increment hK h
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_nonneg h₁,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₂
  have hF : Continuous F := by
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rcases le_total x y with h | h
    · exact hdist x y h
    · rw [dist_comm, dist_comm x]
      exact hdist y x h
  obtain ⟨l, hl⟩ := hK.exists_isLeast hne
  obtain ⟨b, hb⟩ := hK.exists_isGreatest hne
  have hlo : F l = 0 := by
    have h : K ∩ Set.Iic l = {l} := by
      ext z
      exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (le_antisymm hz.2 (hl.2 hz.1)),
        fun hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact ⟨hl.1, Set.self_mem_Iic⟩⟩
    simp [F, h, measureReal_def]
  have hhi : F b = volume.real K := by
    unfold F
    rw [Set.inter_eq_self_of_subset_left (show K ⊆ Set.Iic b from fun _ hz ↦ hb.2 hz)]
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc (hl.2 hb.1) hF.continuousOn
    (show u ∈ Set.Icc (F l) (F b) by rwa [hlo, hhi])
  obtain ⟨z, hz⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest
    (show (K ∩ Set.Iic x).Nonempty from ⟨l, hl.1, hx.1⟩)
  have hzx : K ∩ Set.Iic z = K ∩ Set.Iic x :=
    Set.Subset.antisymm (fun _ hw ↦ ⟨hw.1, Set.Iic_subset_Iic.mpr hz.1.2 hw.2⟩)
      (fun _ hw ↦ ⟨hw.1, hz.2 hw⟩)
  have hzu : F z = u := by simpa only [F, hzx] using hxu
  exact (hK.inter_right (isClosed_eq hF continuous_const)).exists_isLeast ⟨z, hz.1.1, hzu⟩

private theorem partition_nodes {K : Set ℝ} (hK : IsCompact K) (hvol : 0 < volume.real K)
    {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ → ℝ, (∀ i ≤ n, a i ∈ K) ∧
      ∀ i j : ℕ, i < j → j ≤ n →
        ((j : ℝ) - i) * (volume.real K / n) ≤ a j - a i := by
  have hne : K.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hvol
  let s := volume.real K / n
  have hs : 0 < s := div_pos hvol (by positivity)
  have hns : n * s = volume.real K := mul_div_cancel₀ _ (by positivity)
  have hex (i : ℕ) := distribution_quantile hK hne ((min i n : ℕ) * s)
    ⟨by positivity, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_right i n)) hs.le).trans_eq hns⟩
  choose a ha using hex
  have heq (i : ℕ) (hi : i ≤ n) : volume.real (K ∩ Set.Iic (a i)) = i * s := by
    simpa only [min_eq_left hi] using (ha i).1.2
  refine ⟨a, fun i _ ↦ (ha i).1.1, ?_⟩
  intro i j hij hj
  have hi := hij.le.trans hj
  have hlt : a i < a j := by
    by_contra! h
    have hrev := (distribution_increment hK h).1
    rw [heq i hi, heq j hj] at hrev
    exact (not_lt_of_ge (sub_nonneg.mp hrev)) (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hs)
  have h := (distribution_increment hK hlt.le).2
  rwa [heq j hj, heq i hi, ← sub_mul] at h

open Finset in
private theorem nodal_product {a : ℕ → ℝ} {n i : ℕ} (hi : i ≤ n)
    {s : ℝ} (hs : 0 < s)
    (hgap : ∀ i j : ℕ, i < j → j ≤ n → ((j : ℝ) - i) * s ≤ a j - a i) :
    (i.factorial : ℝ) * (n - i).factorial * s ^ n ≤
      |∏ j ∈ (range (n + 1)).erase i, (a i - a j)| := by
  have hprod (m : ℕ) : (∏ j ∈ range m, ((j : ℝ) + 1) * s) = m.factorial * s ^ m := by
    rw [prod_mul_distrib, prod_const, card_range]
    congr 1
    exact_mod_cast prod_range_add_one_eq_factorial m
  have hleft : (i.factorial : ℝ) * s ^ i ≤ ∏ j ∈ range i, |a i - a j| := by
    rw [← hprod, ← prod_range_reflect (fun j ↦ |a i - a j|)]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
    intro j hj
    have hj' := mem_range.mp hj
    have h := hgap (i - 1 - j) i (by omega) hi
    rw [show i - 1 - j = i - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ i),
      Nat.cast_add, Nat.cast_one, sub_sub_cancel] at h
    rw [show i - 1 - j = i - (j + 1) by omega]
    exact h.trans (le_abs_self _)
  have hright : ((n - i).factorial : ℝ) * s ^ (n - i) ≤
      ∏ j ∈ Ico (i + 1) (n + 1), |a i - a j| := by
    rw [← hprod, prod_Ico_eq_prod_range, Nat.succ_sub_succ_eq_sub]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
    intro j hj
    have hj' := mem_range.mp hj
    have h := hgap i (i + 1 + j) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one,
      show (i : ℝ) + 1 + j - i = (j : ℝ) + 1 by ring] at h
    rw [abs_sub_comm]
    exact h.trans (le_abs_self _)
  have hsplit : (range (n + 1)).erase i = range i ∪ Ico (i + 1) (n + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdis : Disjoint (range i) (Ico (i + 1) (n + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [abs_prod, hsplit, prod_union hdis]
  refine le_trans ?_ (mul_le_mul hleft hright (by positivity) (by positivity))
  rw [mul_mul_mul_comm (i.factorial : ℝ) (s ^ i), ← pow_add, Nat.add_sub_of_le hi]

open Finset in
private theorem interpolation_bound (P : Polynomial ℝ) (hm : P.Monic)
    {n : ℕ} (hdeg : P.natDegree = n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (a : ℕ → ℝ) (hval : ∀ i ≤ n, |P.eval (a i)| ≤ t)
    (hgap : ∀ i j : ℕ, i < j → j ≤ n → ((j : ℝ) - i) * s ≤ a j - a i) :
    s ^ n * n.factorial ≤ t * 2 ^ n := by
  have hstrict : StrictMonoOn a (↑(range (n + 1)) : Set ℕ) := by
    intro i hi j hj hij
    have hpos : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
    exact sub_pos.mp ((mul_pos hpos hs).trans_le (hgap i j hij (Nat.le_of_lt_succ (mem_range.mp hj))))
  have hd : ↑(range (n + 1)).card = P.degree + 1 := by
    rw [card_range, Polynomial.degree_eq_natDegree hm.ne_zero, hdeg, Nat.cast_add, Nat.cast_one]
  have hsum := Lagrange.leadingCoeff_eq_sum hstrict.injOn hd
  rw [hm.leadingCoeff] at hsum
  let b (i : ℕ) := P.eval (a i) / ∏ j ∈ (range (n + 1)).erase i, (a i - a j)
  have htri : 1 ≤ ∑ i ∈ range (n + 1), |b i| := by
    simpa only [b, ← hsum, abs_one] using abs_sum_le_sum_abs b (range (n + 1))
  calc
    _ ≤ (∑ i ∈ range (n + 1), |b i|) * (s ^ n * n.factorial) :=
      le_mul_of_one_le_left (by positivity) htri
    _ ≤ ∑ i ∈ range (n + 1), t * (n.choose i : ℝ) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi ↦ ?_
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      let d := (i.factorial : ℝ) * (n - i).factorial * s ^ n
      have hdpos : 0 < d := by unfold d; positivity
      have hfact : s ^ n * n.factorial = d * n.choose i := by
        have h : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
        rw [← h]
        unfold d
        ring
      rw [hfact, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← le_div_iff₀ hdpos]
      unfold b
      rw [abs_div]
      exact div_le_div₀ ht.le (hval i hin) hdpos (nodal_product hin hs hgap)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

/-- Equal-volume interpolation on a compact subset of a monic polynomial sublevel set. -/
theorem monic_poly_sublevel_measure_bound (P : Polynomial ℝ) (hm : P.Monic)
    (n : ℕ) (hn : 1 ≤ n) (hdeg : P.natDegree = n) (t : ℝ) (ht : 0 < t)
    (K : Set ℝ) (hK : IsCompact K) (hsub : K ⊆ {x | |P.eval x| ≤ t}) :
    volume K < ⊤ ∧ (volume K).toReal ≤ 2 * Real.exp 1 * t ^ ((1 : ℝ) / n) := by
  refine ⟨hK.measure_lt_top, ?_⟩
  change volume.real K ≤ _
  rcases (measureReal_nonneg (μ := volume) (s := K)).eq_or_lt with hz | hv
  · rw [← hz]
    positivity
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨a, ha, hgap⟩ := partition_nodes hK hv hn
  have hbound := interpolation_bound P hm hdeg (div_pos hv hn') ht a
    (fun i hi ↦ hsub (ha i hi)) hgap
  have hfac := Real.pow_div_factorial_le_exp _ hn'.le n
  have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by simp
  rw [he, div_le_iff₀ (by positivity)] at hfac
  apply (pow_le_pow_iff_left₀ hv.le (by positivity) (show n ≠ 0 by omega)).mp
  rw [mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow ht.le (by omega)]
  calc
    volume.real K ^ n = (volume.real K / n) ^ n * (n : ℝ) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hn'.ne']
    _ ≤ (volume.real K / n) ^ n * (Real.exp 1 ^ n * n.factorial) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (volume.real K / n) ^ n * n.factorial * Real.exp 1 ^ n := by ring
    _ ≤ t * 2 ^ n * Real.exp 1 ^ n := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by ring

/-- Almgren frequency monotonicity bound. -/
theorem almgren_frequency_monotone_bound (C r₀ : ℝ) (N : ℝ → ℝ) (hC : 0 ≤ C)
    (hr₀ : 0 < r₀) (hN : ∀ r ∈ Set.Ioc 0 r₀, 0 ≤ N r)
    (hmono : MonotoneOn (fun r ↦ Real.exp (C * r) * N r) (Set.Ioc 0 r₀)) :
    ∀ r ∈ Set.Ioc 0 r₀, N r ≤ Real.exp (C * r₀) * N r₀ := by
  intro r hr
  exact (le_mul_of_one_le_left (hN r hr) (Real.one_le_exp (mul_nonneg hC hr.1.le))).trans
    (hmono hr ⟨hr₀, le_rfl⟩ hr.2)

/-- Integrate the spherical growth estimate after dilating the radial variable by `R / r`. -/
theorem doubling_solid_ball_propagation (H : ℝ → ℝ) (d N r R : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) (hH : IntegrableOn H (Set.Ioc 0 R))
    (hgrowth : ∀ t s : ℝ, 0 < t → t ≤ s → s ≤ R →
      H s ≤ (s / t) ^ (d - 1 + 2 * N) * H t) :
    (∫ s in Set.Ioc 0 R, H s) ≤ (R / r) ^ (d + 2 * N) * ∫ t in Set.Ioc 0 r, H t := by
  let c := R / r
  have hR := hr.trans_le hrR
  have hc : 0 < c := div_pos hR hr
  have hcr : c * r = R := div_mul_cancel₀ _ hr.ne'
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := r) H c
  rw [smul_eq_mul, mul_zero, hcr, intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_of_le hR.le] at hchange
  have hcomp : IntegrableOn (fun t ↦ H (c * t)) (Set.Ioc 0 r) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hH
    simpa only [zero_div, show R / c = r by rw [div_eq_iff hc.ne', mul_comm, hcr]]
      using hh.comp_mul_left (c := c)
  have hsmall : IntegrableOn H (Set.Ioc 0 r) := hH.mono_set (Set.Ioc_subset_Ioc_right hrR)
  have hle := setIntegral_mono_on hcomp (hsmall.const_mul (c ^ (d - 1 + 2 * N)))
    measurableSet_Ioc (by
      intro t ht
      have hct : t ≤ c * t :=
        le_mul_of_one_le_left ht.1.le ((one_le_div hr).mpr hrR)
      have h := hgrowth t (c * t) ht.1 hct ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hcr)
      rwa [mul_div_cancel_right₀ _ ht.1.ne'] at h)
  rw [integral_const_mul] at hle
  rw [← hchange, show d + 2 * N = 1 + (d - 1 + 2 * N) by ring, Real.rpow_add hc,
    Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hc.le

-- Undo the square on the ball norm and cancel the small ball's volume factor.
private theorem ball_scale_bound {d N ρ R m ω B b : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hω : 0 < ω) (hb : 0 ≤ b)
    (hm : (Real.sqrt ω)⁻¹ * ρ ^ (-(d / 2)) * b ≤ m)
    (hdbl : B ^ 2 ≤ (R / ρ) ^ (d + 2 * N) * b ^ 2) :
    |B| ≤ R ^ (d / 2) * (R / ρ) ^ N * Real.sqrt ω * m := by
  have hs : 0 < Real.sqrt ω := by positivity
  have hb' : b ≤ ρ ^ (d / 2) * Real.sqrt ω * m := by
    rw [Real.rpow_neg hρ.le] at hm
    field_simp at hm
    linarith only [hm]
  have hnorm : |B| ≤ (R / ρ) ^ (d / 2 + N) * b := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ R / ρ),
      show (d / 2 + N) * ((2 : ℕ) : ℝ) = d + 2 * N by push_cast; ring]
    exact hdbl
  refine hnorm.trans ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq ?_)
  rw [Real.rpow_add (div_pos hR hρ), Real.div_rpow hR.le hρ.le (d / 2)]
  field_simp

/-- `B` is the solid-ball `L²` norm. Both coefficients in the conclusion are independent of `δ`. -/
theorem holomorphic_ratio_scale_invariance (d N A ω cMin r₀ c η δ M m : ℝ) (B : ℝ → ℝ)
    (hA : 0 < A) (hω : 0 < ω) (hmin : 0 < cMin) (hc : 0 < c) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hδ : 0 < δ) (hr : 2 * c * δ ≤ r₀)
    (hbase : cMin ≤ B r₀ ^ 2)
    (hdbl : ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ r₀ →
      B R ^ 2 ≤ (R / r) ^ (d + 2 * N) * B r ^ 2)
    (hM : M ≤ A * (c * δ) ^ (-(d / 2)) * B (2 * c * δ))
    (hb : 0 ≤ B (η / 8 * c * δ))
    (hm : (Real.sqrt ω)⁻¹ * (η / 8 * c * δ) ^ (-(d / 2)) * B (η / 8 * c * δ) ≤ m) :
    Real.sqrt cMin / (Real.sqrt ω * r₀ ^ (d / 2)) * (η / 8 * c / r₀) ^ N * δ ^ N ≤ m ∧
      M / m ≤ A * Real.sqrt ω * (2 : ℝ) ^ (d / 2) * (16 / η) ^ N := by
  let ρ := η / 8 * c * δ
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ρ ≤ 2 * c * δ := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hη₁] : η / 8 ≤ 2) hc.le) hδ.le
  have hr₀ := hρ.trans_le (hsmall.trans hr)
  have hlo : Real.sqrt cMin / (Real.sqrt ω * r₀ ^ (d / 2)) *
      (η / 8 * c / r₀) ^ N * δ ^ N ≤ m := by
    have h := Real.sqrt_le_sqrt hbase
    rw [Real.sqrt_sq_eq_abs] at h
    replace h := h.trans (ball_scale_bound hρ hr₀ hω hb hm
      (hdbl ρ r₀ hρ (hsmall.trans hr) le_rfl))
    rw [mul_assoc _ ((η / 8 * c / r₀) ^ N), ← Real.mul_rpow (by positivity) hδ.le,
      show η / 8 * c / r₀ * δ = (r₀ / ρ)⁻¹ by rw [inv_div, div_mul_eq_mul_div],
      Real.inv_rpow (by positivity)]
    field_simp
    linarith only [h]
  have hmp : 0 < m := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hlo, (div_le_iff₀ hmp).mpr (hM.trans ?_)⟩
  have hhi := (le_abs_self _).trans (ball_scale_bound hρ (hρ.trans_le hsmall) hω hb hm
    (hdbl ρ (2 * c * δ) hρ hsmall hr))
  refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq ?_
  rw [show 2 * c * δ / ρ = 16 / η by unfold ρ; field_simp; ring,
    mul_assoc (2 : ℝ) c δ, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    Real.rpow_neg (by positivity)]
  field_simp

/-- Balance the tube and Remez terms up to the geometric cutoff, then use the volume cap. -/
theorem tube_remez_optimal_power_law (μ : ℝ → ℝ) (C₁ C₂ V δ₀ γ N : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ : 0 < δ₀) (hγ : 0 < γ) (hN : 0 ≤ N)
    (hcap : ∀ ε : ℝ, 0 < ε → μ ε ≤ V)
    (htube : ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ δ₀ →
      μ ε ≤ C₁ * δ ^ 3 + C₂ * ε ^ γ * δ ^ (-N * γ)) :
    let α := 3 * γ / (3 + N * γ)
    0 < α ∧ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → μ ε ≤ C * ε ^ α := by
  intro α
  let p := γ / (3 + N * γ)
  let ε₀ := δ₀ ^ p⁻¹
  have hp : 0 < p := by unfold p; positivity
  have hα : 0 < α := by unfold α; positivity
  have he : 0 < ε₀ := by unfold ε₀; positivity
  let C := max (C₁ + C₂) (V / ε₀ ^ α)
  have hpos : 0 < C := (add_pos hC₁ hC₂).trans_le (le_max_left _ _)
  refine ⟨hα, C, hpos, ?_⟩
  intro ε hε
  rcases le_total ε ε₀ with h | h
  · have hscale : ε ^ p ≤ δ₀ :=
      (Real.rpow_le_rpow hε.le h hp.le).trans_eq (Real.rpow_inv_rpow hδ.le hp.ne')
    have hcube : (ε ^ p) ^ (3 : ℕ) = ε ^ α := by
      rw [← Real.rpow_mul_natCast hε.le]
      congr 1
      unfold p α
      push_cast
      ring
    have hbal : ε ^ γ * (ε ^ p) ^ (-N * γ) = ε ^ α := by
      rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
      congr 1
      unfold p α
      field_simp
      ring
    refine (htube ε (ε ^ p) hε (by positivity) hscale).trans ?_
    rw [hcube, mul_assoc C₂, hbal, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact (hcap ε hε).trans (((div_le_iff₀ (by positivity : 0 < ε₀ ^ α)).mp
      (le_max_right (C₁ + C₂) (V / ε₀ ^ α))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le h hα.le) hpos.le))

open Bregman in
/-- Conditional Theorem 6B. The PDE sublevel estimate in tube-Remez form, the
interpolation/splitting inequality and the transport estimate are input hypotheses.
The constant obtained from the sublevel estimate is uniform in `D` and `W₂`. -/
theorem conditional_theorem6b_bregman_and_w2_composition
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) (n : ℕ) (hn : 0 < n) (Ψ : (Fin n → Ω) → ℝ)
    (C₁ C₂ δ₀ γ N : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ : 0 < δ₀)
    (hγ : 0 < γ) (hN : 0 ≤ N) :
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    let sublevel := fun ε ↦ ν.real {X | |Ψ X| ≤ ε}
    let α := 3 * γ / (3 + N * γ)
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ δ₀ →
      sublevel ε ≤ C₁ * δ ^ 3 + C₂ * ε ^ γ * δ ^ (-N * γ)) →
    ∃ C : ℝ, 0 < C ∧ (∀ ε : ℝ, 0 < ε → sublevel ε ≤ C * ε ^ α) ∧
      ∀ (f : Ω → ℝ) (a A B D L W₂ : ℝ), MemLp f 2 μ → (∫ x, f x ∂μ) = 0 →
        0 < A → 0 < B → 0 ≤ D → 0 ≤ L → 0 ≤ W₂ → D ≤ n * L * W₂ →
        (∀ ε : ℝ, 0 < ε →
          (∫ X, ((∑ i : Fin n, f (X i)) + a) ^ 2 ∂ν) ≤
            A * ε ^ (-2 : ℝ) * D ^ ((1 : ℝ) / 2) + B ^ 2 * sublevel ε) →
        let K := 2 * A ^ (α / (2 + α)) * (B ^ 2 * C) ^ (2 / (2 + α)) /
          (n * μ.real Set.univ ^ (n - 1))
        (∫ x, f x ^ 2 ∂μ) ≤ K * D ^ (α / (2 * (2 + α))) ∧
          Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤
            Real.sqrt (K * (n * L) ^ (α / (2 * (2 + α)))) * W₂ ^ (α / (4 * (2 + α))) := by
  intro ν sublevel α htube
  obtain ⟨hα, C, hC, hsub⟩ := tube_remez_optimal_power_law sublevel C₁ C₂
    (ν.real Set.univ) δ₀ γ N hC₁ hC₂ hδ hγ hN
    (fun _ _ ↦ measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)) htube
  change 0 < α at hα
  refine ⟨C, hC, hsub, ?_⟩
  intro f a A B D L W₂ hf hmean hA hB hD hL hW htrans hsplit K
  let I := ∫ X, ((∑ i : Fin n, f (X i)) + a) ^ 2 ∂ν
  let p := α / (2 * (2 + α))
  have hp : 0 < p := by unfold p; positivity
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hbc : 0 < B ^ 2 * C := by positivity
  have hb (ε : ℝ) (hε : 0 < ε) :
      I ≤ A * ε ^ (-2 : ℝ) * D ^ ((1 : ℝ) / 2) + B ^ 2 * C * ε ^ α := by
    rw [mul_assoc (B ^ 2)]
    exact (hsplit ε hε).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hsub ε hε) (sq_nonneg B)) _)
  have hi : I ≤ 2 * A ^ (α / (2 + α)) * (B ^ 2 * C) ^ (2 / (2 + α)) * D ^ p := by
    rcases hD.eq_or_lt with hz | hpos
    · have hzero := carleman_sublevel_holder_zero I _ α hI hbc hα (fun ε hε ↦ by
        simpa only [← hz, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero,
          zero_add] using hb ε hε)
      rw [hzero]
      positivity
    · exact carleman_sublevel_holder_opt I D A _ α hI hpos hA hbc hα hb
  have hvar := n_particle_variance_lower_bound μ n f hf hmean a
  have hD₂ : (∫ x, f x ^ 2 ∂μ) ≤ K * D ^ p := by
    unfold K
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hvar.trans hi
  refine ⟨hD₂, ?_⟩
  have hw := hD₂.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD htrans hp.le)
    (show 0 ≤ K by unfold K; positivity))
  rw [Real.mul_rpow (by positivity) hW, ← mul_assoc] at hw
  refine (Real.sqrt_le_sqrt hw).trans_eq ?_
  rw [Real.sqrt_mul (by unfold K; positivity), Real.sqrt_eq_rpow (W₂ ^ p),
    ← Real.rpow_mul hW, show p * (1 / 2 : ℝ) = α / (4 * (2 + α)) by unfold p; field_simp; norm_num]

/-- Exact derivatives of the polar Carleman weight `φ(x) = x + x²/10`. -/
theorem polar_carleman_weight_exact_derivatives (t : ℝ) (ht : 0 ≤ t) :
    let φ := fun x : ℝ ↦ x + (1 / 10) * x ^ 2
    HasDerivAt φ (1 + t / 5) t ∧ HasDerivAt (deriv φ) (1 / 5) t ∧
      HasDerivAt (deriv (deriv φ)) 0 t ∧ HasDerivAt (deriv (deriv (deriv φ))) 0 t ∧
      1 ≤ deriv φ t := by
  intro φ
  have h₁ (x : ℝ) : HasDerivAt φ (1 + x / 5) x := by
    convert (hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).const_mul (1 / 10)) using 1
    norm_num
    ring
  have hφ : deriv φ = fun x ↦ 1 + x / 5 := funext fun x ↦ (h₁ x).deriv
  have h₂ (x : ℝ) : HasDerivAt (deriv φ) (1 / 5) x := by
    rw [hφ]
    exact ((hasDerivAt_id' x).div_const 5).const_add 1
  have hφ₂ : deriv (deriv φ) = fun _ ↦ 1 / 5 := funext fun x ↦ (h₂ x).deriv
  refine ⟨h₁ t, h₂ t, ?_, ?_, ?_⟩
  · rw [hφ₂]
    exact hasDerivAt_const _ _
  · rw [hφ₂, deriv_const']
    exact hasDerivAt_const _ _
  · rw [(h₁ t).deriv]
    linarith

/-- The commutator energy controls both the angular and weighted terms for every `τ ≥ 1`. -/
theorem polar_carleman_angular_absorption (τ S A P Q W G innerS : ℝ)
    (hτ : 1 ≤ τ) (_hS : 0 ≤ S) (_hA : 0 ≤ A) (hP : 0 ≤ P)
    (hW : 0 ≤ W) (hQW : W ≤ Q) (_hG : 0 ≤ G)
    (hgrad : G = τ ^ 2 * Q + innerS) (hinner : |innerS| ≤ S * Real.sqrt Q) :
    (1 / 5) * τ * G + (1 / 2) * τ ^ 3 * Q ≤
      S ^ 2 + A ^ 2 + (4 / 5) * τ * P + (4 / 5) * τ ^ 3 * Q := by
  have ht := zero_le_one.trans hτ
  have hQ := hW.trans hQW
  have hy := sq_nonneg (S - τ * Real.sqrt Q)
  rw [sub_sq, mul_pow, Real.sq_sqrt hQ] at hy
  rw [hgrad]
  linarith only [hy, sq_nonneg S, sq_nonneg A, mul_nonneg ht hP,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hinner) ht,
    mul_nonneg (mul_nonneg (sq_nonneg τ) (sub_nonneg.mpr hτ)) hQ]

end FormalChemResearch.CoulombHKVRep.Analysis.Carleman
