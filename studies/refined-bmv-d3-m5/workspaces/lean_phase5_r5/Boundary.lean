import BinaryEdge
import Donors
import CompositionVariance

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section
set_option maxHeartbeats 2000000

private theorem composition_geom_mean (n m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    (∏ c ∈ compositions n m, (∏ j, x j ^ c j) ^ (((compositions n m).card : ℝ)⁻¹)) =
    (∏ j, x j) ^ ((n : ℝ) / m) := by
  classical
  let C := compositions n m
  have hC : 0 < C.card := by
    dsimp [C]; rw [card_compositions n m hm]; exact Nat.choose_pos (by omega)
  have hconst (j k : Fin m) : ∑ c ∈ C, c j = ∑ c ∈ C, c k := by
    simpa [Function.comp_def] using
      composition_perm_sum n (Equiv.swap j k) (fun c => c k)
  have hsum (j : Fin m) : m * (∑ c ∈ C, c j) = C.card * n := by
    calc m * (∑ c ∈ C, c j) = ∑ _k : Fin m, ∑ c ∈ C, c j := by simp
         _ = ∑ k : Fin m, ∑ c ∈ C, c k := Finset.sum_congr rfl (fun k _ => hconst j k)
         _ = _ := by
           rw [Finset.sum_comm]
           simp [Finset.sum_congr rfl (fun c (hc : c ∈ C) => mem_compositions.mp hc)]
  have he (j : Fin m) : (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹ = x j ^ ((n : ℝ) / m) := by
    rw [← Real.rpow_natCast_mul (hx j)]
    congr 1
    have hh : (m : ℝ) * (∑ c ∈ C, c j : ℕ) = (C.card : ℝ) * n := by exact_mod_cast hsum j
    field_simp
    linarith
  rw [Real.finsetProd_rpow _ _ (fun c _ => Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)),
    Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (hx j) _) _]
  change (∏ j, (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹) = _
  simp_rw [he]
  exact Real.finsetProd_rpow _ _ (fun j _ => hx j) _

private theorem composition_weight_sum (n m : ℕ) (hm : 1 ≤ m) :
    (∑ _c ∈ compositions n m, ((compositions n m).card : ℝ)⁻¹) = 1 := by
  have hc : ((compositions n m).card : ℝ) ≠ 0 := by
    rw [card_compositions n m hm]; exact_mod_cast Nat.choose_ne_zero (by omega)
  simp [hc]

private theorem deltaKernel_nonneg (n m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ deltaKernel n m x := by
  have h := Real.geom_mean_le_arith_mean_weighted (compositions n m)
    (fun _ => ((compositions n m).card : ℝ)⁻¹) (fun c => ∏ j, x j ^ c j)
    (fun _ _ => by positivity) (composition_weight_sum n m hm)
    (fun c _ => Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
  rw [composition_geom_mean n m hm x hx, ← Finset.mul_sum] at h
  exact sub_nonneg.mpr h




private theorem boundary_of_minors (W : W4) (hw : ∀ i j k l, 0 ≤ W i j k l)
    (d01 : 0 < 4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2)
    (d02 : 0 < 4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2)
    (d12 : 0 < 4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2)
    : Boundary W := by
  have w0001 := hw 0 0 0 1
  have w0002 := hw 0 0 0 2
  have w0011 := hw 0 0 1 1
  have w0012 := hw 0 0 1 2
  have w0022 := hw 0 0 2 2
  have w0111 := hw 0 1 1 1
  have w0112 := hw 0 1 1 2
  have w0122 := hw 0 1 2 2
  have w0222 := hw 0 2 2 2
  have w1112 := hw 1 1 1 2
  have w1122 := hw 1 1 2 2
  have w1222 := hw 1 2 2 2
  constructor
  · rw [show q014 W = 2 * (W 0 0 0 2) * (W 1 1 2 2) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) by
      unfold q014; ring]
    positivity
  · rw [show q023 W = 4 * (W 0 0 0 2) * (W 0 1 2 2) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) +
        2 * (W 1 1 1 2) * (W 1 1 2 2) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q023; ring]
    positivity
  · rw [show q032 W = 2 * (W 0 0 0 2) * (W 0 0 2 2) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) +
        4 * (W 0 1 2 2) * (W 1 1 1 2) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q032; ring]
    positivity
  · rw [show q041 W = 2 * (W 0 0 2 2) * (W 1 1 1 2) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q041; ring]
    positivity
  · rw [show q104 W = 2 * (W 0 0 0 1) * (W 1 1 2 2) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) by
      unfold q104; ring]
    positivity
  · rw [show q140 W = 2 * (W 0 0 2 2) * (W 0 1 1 1) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q140; ring]
    positivity
  · rw [show q203 W = 4 * (W 0 0 0 1) * (W 0 1 1 2) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) +
        2 * (W 1 1 2 2) * (W 1 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) by
      unfold q203; ring]
    positivity
  · rw [show q230 W = 2 * (W 0 0 2 2) * (W 0 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) +
        4 * (W 0 0 1 2) * (W 0 1 1 1) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q230; ring]
    positivity
  · rw [show q302 W = 2 * (W 0 0 0 1) * (W 0 0 1 1) * (4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2) +
        4 * (W 0 1 1 2) * (W 1 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) by
      unfold q302; ring]
    positivity
  · rw [show q320 W = 4 * (W 0 0 1 2) * (W 0 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) +
        2 * (W 0 0 1 1) * (W 0 1 1 1) * (4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2) by
      unfold q320; ring]
    positivity
  · rw [show q401 W = 2 * (W 0 0 1 1) * (W 1 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) by
      unfold q401; ring]
    positivity
  · rw [show q410 W = 2 * (W 0 0 1 1) * (W 0 2 2 2) * (4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2) by
      unfold q410; ring]
    positivity


theorem binary_boundary {n : ℕ} (hn : 1 ≤ n) {a : V} (ha : ∀ i, 0 < a i)
    (hi : Function.Injective a) : Boundary (slots n a) := by
  let W := slots n a
  have hw (i j k l : Idx) : 0 ≤ W i j k l := by
    apply deltaKernel_nonneg _ _ (by decide)
    intro r
    fin_cases r <;> simp <;> exact (ha _).le
  have d01 : 0 < 4 * (W 0 0 0 1) * (W 0 1 1 1) - (W 0 0 1 1)^2 :=
    (binary_pair n hn (ha 0) (ha 1) (hi.ne (by decide))).2
  have d02 : 0 < 4 * (W 0 0 0 2) * (W 0 2 2 2) - (W 0 0 2 2)^2 :=
    (binary_pair n hn (ha 0) (ha 2) (hi.ne (by decide))).2
  have d12 : 0 < 4 * (W 1 1 1 2) * (W 1 2 2 2) - (W 1 1 2 2)^2 :=
    (binary_pair n hn (ha 1) (ha 2) (hi.ne (by decide))).2
  exact boundary_of_minors W hw d01 d02 d12

end
end RefinedBMV.Phase5R5
