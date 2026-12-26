module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Stress

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

def loss (x : ℝ) := (1 - x⁻¹ ^ 3)^2

theorem loss_sum (X : Config 5) :
    ∑ p ∈ unorderedPairs 5, loss (q X p) = ljEnergy X + 10 := by
  have h (p : Pair) : loss (q X p) = ljPair (q X p) + 1 := by
    rw [ljPair_eq_square]; unfold loss; ring
  simp_rw [h]
  simp only [sum_add_distrib, ljEnergy, q, sum_const, nsmul_eq_mul,
    show (unorderedPairs 5).card = 10 by decide]
  norm_num

theorem loss_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : loss a ≤ loss b := by
  have hp : 0 < a := by linarith
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ ha))) (sub_le_sub_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hab)) (inv_anti₀ hp hab) 3) _) _

theorem loss_scale {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hk : k ≤ (b⁻¹ + b⁻¹ ^ 2 + b⁻¹ ^ 3)^2) :
    k * (a-1)^2 ≤ loss a := by
  have hb := ha.trans_le hab
  have hi : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  have he : loss a = (a⁻¹ + a⁻¹ ^ 2 + a⁻¹ ^ 3)^2 * (a-1)^2 := by
    unfold loss; field_simp; ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact hk.trans (pow_le_pow_left₀ (by positivity) (add_le_add
    (add_le_add hi (pow_le_pow_left₀ (by positivity) hi 2))
    (pow_le_pow_left₀ (by positivity) hi 3)) 2)

theorem rest_pos {X : Config 5} (hx : CollisionFree X) {p : Pair} (hp : p ∈ rest) :
    0 < q X p := hx _ _ (mem_filter.mp (mem_of_mem_erase hp)).2.ne

theorem rest_bound {X : Config 5} {b : ℝ} (hb : 1 ≤ b)
    (h : (∑ p ∈ rest, loss (q X p)) < loss b) (p : Pair) (hp : p ∈ rest) :
    q X p < b := by
  by_contra! hq
  exact h.not_ge ((loss_mono hb hq).trans
    (single_le_sum (f := fun i => loss (q X i)) (fun _ _ => sq_nonneg _) hp))

theorem moment {X : Config 5} {z : Weights} (hs : Stress X z) :
    (∑ p ∈ unorderedPairs 5, (w z p)^2) ≤ 1/2 ∧
    (∑ p ∈ unorderedPairs 5, (q X p - 1) * w z p) = 1/2 ∧ w z tip ≤ 3/10 := by
  have hu := hs.unit
  have h0 := hs.zero
  have h := hs.null
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hu h0
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) = 0 at h0
  change (z 0)^2 + ((z 1)^2 + ((z 2)^2 + ((z 3)^2 + (z 4)^2))) = 1 at hu
  have hs' : 2 * (∑ p ∈ unorderedPairs 5, w z p) =
      (z 0 + (z 1 + (z 2 + (z 3 + z 4))))^2 - 1 := by
    rw [split, rest_sum, ← hu]
    simp only [w, tip]; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : 2 * (∑ p ∈ unorderedPairs 5, (w z p)^2) +
        ((z 0)^4 + (z 1)^4 + (z 2)^4 + (z 3)^4 + (z 4)^4) = 1^2 := by
      rw [split, rest_sum, ← hu]
      simp only [w,tip]; ring
    linarith [show 0 ≤ (z 0)^4 + (z 1)^4 + (z 2)^4 + (z 3)^4 + (z 4)^4 by positivity]
  · rw [h0] at hs'
    simp only [sub_mul, one_mul, sum_sub_distrib,h]
    linarith
  · change z 0 * z 1 ≤ _
    have ez : (z 2 + z 3 + z 4)^2 = (z 0 + z 1)^2 := by
      rw [show z 2 + z 3 + z 4 = -(z 0 + z 1) by linarith]; ring
    linarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 2 - z 3), sq_nonneg (z 3 - z 4),
      sq_nonneg (z 2 - z 4)]

theorem first_range {X : Config 5} (hx : CollisionFree X)
    (hmax : ∀ p ∈ unorderedPairs 5, q X p ≤ q X tip)
    (hl : ∑ p ∈ unorderedPairs 5, loss (q X p) ≤ 896148/1000000) :
    14/10 ≤ q X tip := by
  obtain ⟨z,hs⟩ := stress_exists X
  obtain ⟨hw,he,_⟩ := moment hs
  by_contra! h
  have hh := sum_le_sum (s := unorderedPairs 5) (f := fun p => 2 * (q X p - 1)^2)
    (g := fun p => loss (q X p)) (fun p hp =>
      loss_scale (hx _ _ (mem_filter.mp hp).2.ne) ((hmax p hp).trans h.le) (by norm_num))
  rw [← mul_sum] at hh
  have hc := sum_mul_sq_le_sq_mul_sq (unorderedPairs 5) (fun p => q X p - 1) (w z)
  rw [he] at hc
  linarith [mul_le_mul_of_nonneg_left hw
    (show 0 ≤ ∑ p ∈ unorderedPairs 5, (q X p - 1)^2 by positivity)]

theorem advance {X : Config 5} (hx : CollisionFree X)
    (hl : (∑ p ∈ rest, loss (q X p)) + loss (q X tip) ≤ 896148/1000000)
    (a b k c : ℝ) (ha : a ≤ q X tip) (h1 : 1 ≤ a) (h2 : 1 ≤ b)
    (hk : 0 < k) (hc : 0 < 1/2 - (c-1)*(3/10))
    (hb : 896148/1000000 - loss a < loss b)
    (hscale : k ≤ (b⁻¹ + b⁻¹ ^ 2 + b⁻¹ ^ 3)^2)
    (hclose : 896148/1000000 - loss a < 2*k*(1/2 - (c-1)*(3/10))^2) :
    c ≤ q X tip := by
  obtain ⟨z,hs⟩ := stress_exists X
  obtain ⟨hw,he,ht⟩ := moment hs
  rw [split] at hw he
  have hh : (∑ p ∈ rest, loss (q X p)) < loss b := by linarith [loss_mono h1 ha]
  have hm := sum_le_sum (s := rest) (f := fun p => k * (q X p - 1)^2)
    (g := fun p => loss (q X p)) (fun p hp =>
      loss_scale (rest_pos hx hp) (rest_bound h2 hh p hp).le hscale)
  rw [← mul_sum] at hm
  by_contra! h
  have hlin : 1/2 - (c-1)*(3/10) ≤ ∑ p ∈ rest, (q X p - 1) * w z p := by
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ q X tip - 1 by linarith)]
  have hw' : (∑ p ∈ rest, w z p ^ 2) ≤ 1/2 := by linarith [sq_nonneg (w z tip)]
  have hc' := (pow_le_pow_left₀ hc.le hlin 2).trans
    ((sum_mul_sq_le_sq_mul_sq rest (fun p => q X p - 1) (w z)).trans
      (mul_le_mul_of_nonneg_left hw' (by positivity)))
  linarith [loss_mono h1 ha, mul_le_mul_of_nonneg_left hc' hk.le]

theorem diameter_lower {X : Config 5} (hx : CollisionFree X)
    (hmax : ∀ p ∈ unorderedPairs 5, q X p ≤ q X tip)
    (hl : ∑ p ∈ unorderedPairs 5, loss (q X p) ≤ 896148/1000000) :
    24/10 ≤ q X tip := by
  have h := first_range hx hmax hl
  rw [split] at hl
  have h := advance hx hl _ (1497/1000) (199/100) (149/100) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [loss]) (by norm_num) (by norm_num [loss])
  have h := advance hx hl _ (1406/1000) (248/100) (170/100) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [loss]) (by norm_num) (by norm_num [loss])
  have h := advance hx hl _ (1270/1000) (359/100) (203/100) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [loss]) (by norm_num) (by norm_num [loss])
  have h := advance hx hl _ (1154/1000) (514/100) (230/100) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [loss]) (by norm_num) (by norm_num [loss])
  have h := advance hx hl _ (1092/1000) (636/100) (240/100) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [loss]) (by norm_num) (by norm_num [loss])
  linarith

end
end Pure3DSubclusters
