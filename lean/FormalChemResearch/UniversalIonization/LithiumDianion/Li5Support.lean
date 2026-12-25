module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tail
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Harmonics
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Support

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

private theorem cubeRoot_exists (a b : ℝ) :
    ∃ p : ℝ, 0 < p ∧ p^3 = 5/2 + a^2 + b^2 := by
  let w := 5/2+a^2+b^2
  have hw : 0 < w := by dsimp [w]; positivity
  refine ⟨w ^ (1/3 : ℝ), Real.rpow_pos_of_pos hw _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]
  norm_num [w]

private theorem gram_support_exact (r s d a b c p : ℝ) (hd : 0 < d)
    (hc : 0 ≤ c) (hp : 0 < p) (hpc : p^3 = 5/2 + a^2 + b^2) :
    3/2*c*p^2 + (2*c/p)*(a*(r-a)+b*(s-b)) ≤ (5/2+r^2+s^2)/d + c^3*d^2/2 := by
  have h : 0 ≤
      ((r-c*d*a/p)^2 + (s-c*d*b/p)^2)/d +
      c/2*(c*d-p)^2 + (5/2)/d*(1-c*d/p)^2 := by positivity
  have eq : (5/2+r^2+s^2)/d + c^3*d^2/2 -
      (3/2*c*p^2 + (2*c/p)*(a*(r-a)+b*(s-b))) =
      ((r-c*d*a/p)^2 + (s-c*d*b/p)^2)/d +
      c/2*(c*d-p)^2 + (5/2)/d*(1-c*d/p)^2 := by
    apply sub_eq_zero.mp
    calc
      _ = (c*(2*p-c*d)/p^2)*((5/2+a^2+b^2)-p^3) := by
        field_simp
        ring
      _ = 0 := by rw [hpc, sub_self, mul_zero]
  exact sub_nonneg.mp (eq.symm ▸ h)

/-- The rounded PSD pair support used by the box certificates. The negative
    part of the slope rounding error is bounded using the lower box faces. -/
theorem li5Gram_tangent (r s d a b lo₁ lo₂ k c p q : ℝ)
    (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl₁ : lo₁ ≤ r) (hl₂ : lo₂ ≤ s) (hla : lo₁ ≤ a) (hlb : lo₂ ≤ b)
    (hc : 0 ≤ c) (hck : c^3 ≤ k)
    (hp : 0 < p) (hq : 0 < q)
    (hplo : p^3 ≤ 5/2+a^2+b^2) (hqhi : 5/2+a^2+b^2 ≤ q^3) :
    3/2*c*p^2 + (2*c/q)*(a*(r-a)+b*(s-b)) -
      2*c*(1/p-1/q)*(a*(a-lo₁)+b*(b-lo₂)) ≤
        (5/2+r^2+s^2)/d + k*d^2/2 := by
  obtain ⟨t, ht, htc⟩ := cubeRoot_exists a b
  have htlo : p ≤ t := by
    rw [← htc] at hplo
    exact (pow_le_pow_iff_left₀ hp.le ht.le (by decide : 3 ≠ 0)).mp hplo
  have hthi : t ≤ q := by
    rw [← htc] at hqhi
    exact (pow_le_pow_iff_left₀ ht.le hq.le (by decide : 3 ≠ 0)).mp hqhi
  have hsquare := pow_le_pow_left₀ hp.le htlo 2
  have hconst := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 3/2*c by positivity)
  have hlo := one_div_le_one_div_of_le hp htlo
  have hhi := one_div_le_one_div_of_le ht hthi
  have slope1 : 0 ≤ 1/t - 1/q := sub_nonneg.mpr hhi
  have slope2 : 0 ≤ 1/p - 1/t := sub_nonneg.mpr hlo
  have hfaces := add_nonneg (mul_nonneg ha (sub_nonneg.mpr hl₁))
    (mul_nonneg hb (sub_nonneg.mpr hl₂))
  have hcenter := add_nonneg (mul_nonneg ha (sub_nonneg.mpr hla))
    (mul_nonneg hb (sub_nonneg.mpr hlb))
  have hround := add_nonneg (mul_nonneg slope1 hfaces) (mul_nonneg slope2 hcenter)
  have hh := mul_nonneg (show 0 ≤ 2*c by positivity) hround
  have hslope : (2*c/q)*(a*(r-a)+b*(s-b)) -
      2*c*(1/p-1/q)*(a*(a-lo₁)+b*(b-lo₂)) ≤ (2*c/t)*(a*(r-a)+b*(s-b)) := by
    apply sub_nonneg.mp
    convert hh using 1
    ring
  calc
    _ ≤ 3/2*c*t^2 + (2*c/t)*(a*(r-a)+b*(s-b)) := by
      convert add_le_add hconst hslope using 1
      ring
    _ ≤ (5/2+r^2+s^2)/d + c^3*d^2/2 := gram_support_exact r s d a b c t hd hc ht htc
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hck (sq_nonneg d)) (show (0 : ℝ) ≤ 2 by norm_num))

open scoped RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- For a Gram matrix made from factor rows, its weighted distance sum is
    bounded by the weighted squared radii using the squared norm of each
    row's linear combination. The diagonal entries are included on the right. -/
theorem li5Gram_eliminate (x : Li5Config) (rows : List (Fin 5 → ℝ)) :
    (li5Pairs.map fun (i,j) =>
      ((rows.map fun v => v i * v j).sum * ‖x i-x j‖^2 / 2)).sum ≤
    ∑ i, ((∑ j, (rows.map fun v => v i * v j).sum) / 2) * li5Radius x i ^ 2 := by
  simp only [li5Pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, Fin.succ_zero_eq_one, li5Radius]
  induction rows with
  | nil => simp
  | cons v rows ih =>
    have hGram := sq_nonneg ‖v 0 • x 0 + v 1 • x 1 + v 2 • x 2 + v 3 • x 3 + v 4 • x 4‖
    simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hGram
    simp only [List.map_cons, List.sum_cons, norm_sub_sq_real] at ih ⊢
    norm_num [Fin.reduceFinMk] at ih hGram ⊢
    nlinarith only [ih, hGram]


def gramEntry (rows : List (Fin 5 → ℚ)) (i j : Fin 5) : ℚ :=
  (rows.map fun v => v i * v j).sum

theorem li5Gram_distance (x : Li5Config) (rows : List (Fin 5 → ℚ)) :
    (li5Pairs.map fun (i,j) => (gramEntry rows i j:ℝ)*‖x i-x j‖^2/2).sum ≤
    ∑ i, ((∑ j, (gramEntry rows i j:ℝ))/2)*li5Radius x i^2 := by
  let vs := rows.map (fun v i => (v i : ℝ))
  have he (i j : Fin 5) : (gramEntry rows i j:ℝ) = (vs.map fun v => v i*v j).sum := by
    simp [gramEntry, vs, List.map_map, Function.comp_def, Rat.cast_list_sum]
  simpa only [he] using li5Gram_eliminate x vs

private theorem legendre_row (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1)
    (v : Fin 5 → ℚ) (useP2 : Bool) :
    0 ≤ (∑ i, ((v i:ℝ)*v i)) + (li5Pairs.map fun (i,j) =>
      2*(v i:ℝ)*v j*(if useP2 then (3*⟪x i,x j⟫^2-1)/2 else ⟪x i,x j⟫)).sum := by
  cases useP2
  · have h := li5_dipole_psd x (k := 1) (fun _ i => (v i:ℝ))
    norm_num [Fin.sum_univ_succ, li5Pairs, hx] at h ⊢
    simp only [real_inner_comm (x 1) (x 0), real_inner_comm (x 2) (x 0), real_inner_comm (x 3) (x 0), real_inner_comm (x 4) (x 0), real_inner_comm (x 2) (x 1), real_inner_comm (x 3) (x 1), real_inner_comm (x 4) (x 1), real_inner_comm (x 3) (x 2), real_inner_comm (x 4) (x 2), real_inner_comm (x 4) (x 3)] at h ⊢
    linarith only [h]
  · have h := li5_quadrupole_psd x hx (k := 1) (fun _ i => (v i:ℝ))
    norm_num [Fin.sum_univ_succ, li5Pairs, hx] at h ⊢
    simp only [real_inner_comm (x 1) (x 0), real_inner_comm (x 2) (x 0), real_inner_comm (x 3) (x 0), real_inner_comm (x 4) (x 0), real_inner_comm (x 2) (x 1), real_inner_comm (x 3) (x 1), real_inner_comm (x 4) (x 1), real_inner_comm (x 3) (x 2), real_inner_comm (x 4) (x 2), real_inner_comm (x 4) (x 3)] at h ⊢
    linarith only [h]

set_option maxHeartbeats 2000000 in
theorem li5Gram_angular (x : Fin 5 → Direction) (hx : ∀ i, ‖x i‖ = 1)
    (rows : List (Fin 5 → ℚ)) (useP2 : Bool) :
    0 ≤ (∑ i, (gramEntry rows i i:ℝ)) + (li5Pairs.map fun (i,j) =>
      2*(gramEntry rows i j:ℝ)*(if useP2 then (3*⟪x i,x j⟫^2-1)/2 else ⟪x i,x j⟫)).sum := by
  induction rows with
  | nil => simp [gramEntry, li5Pairs]
  | cons v vs ih =>
    have h := legendre_row x hx v useP2
    simp only [li5Pairs, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Fin.sum_univ_succ, gramEntry, Rat.cast_add, Rat.cast_mul, Fin.succ_zero_eq_one] at ih h ⊢
    linarith only [ih,h]

end AtomicIonization.LithiumDianion
