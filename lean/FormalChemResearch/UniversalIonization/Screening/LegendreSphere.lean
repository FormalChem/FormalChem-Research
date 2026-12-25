module

public import FormalChemResearch.UniversalIonization.Screening.LegendreSphere.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal
open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal
/-- Generating function of the Legendre polynomials: ∑ r^l P_l(t) = (1 - 2rt + r²)^(-1/2). -/
theorem hasSum_legendre_generating {r t : ℝ} (hr : |r| < 1) (ht : |t| ≤ 1) :
    HasSum (fun l => r^l * legendre l t) (1 / Real.sqrt (1 - 2 * r * t + r^2)) := by
  have hsummable (y : ℝ) (hy : |y| < 1) : Summable (fun l => y^l * legendre l t) := by
    refine Summable.of_norm_bounded (g := fun l => |y|^l)
      (summable_geometric_of_lt_one (abs_nonneg y) hy) ?_
    intro l
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg y) l) (abs_legendre_le_one l ht)
  let F (y : ℝ) : ℝ := ∑' l : ℕ, y^l * legendre l t
  have hquad_pos (y : ℝ) (hy : |y| < 1) : 0 < 1 - 2 * y * t + y^2 := by
    have h1 : |y * t| ≤ |y| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) ht
    have h2 : y * t ≤ |y| := (le_abs_self _).trans h1
    nlinarith [sq_nonneg (1 - |y|), sq_abs y, abs_nonneg y]
  have hderiv (y : ℝ) (hy : |y| < 1) :
      HasDerivAt F (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) y := by
    let ρ : ℝ := (|y| + 1) / 2
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [abs_nonneg y]
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hyρ : y ∈ Set.Ioo (-ρ) ρ := by
      have : |y| < ρ := by dsimp [ρ]; linarith
      exact abs_lt.mp this
    have h0ρ : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := by
      have : 0 < ρ := by dsimp [ρ]; linarith [abs_nonneg y]
      exact ⟨by linarith, this⟩
    have hu : Summable (fun l : ℕ => (l : ℝ) * ρ^(l - 1)) := by
      have hshift : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) * ρ^l) := by
        simpa [Nat.cast_add, Nat.cast_one] using summable_nat_add_one_mul_pow hρ0 hρ1
      rw [← summable_nat_add_iff 1]
      exact hshift
    have hts := hasDerivAt_tsum_of_isPreconnected (u := fun l : ℕ => (l : ℝ) * ρ^(l - 1))
      (g := fun l z => z^l * legendre l t)
      (g' := fun l z => (l : ℝ) * z^(l - 1) * legendre l t)
      hu isOpen_Ioo isPreconnected_Ioo
      (fun l z _ => by
        rcases l with _ | l
        · simp [hasDerivAt_const]
        · simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (l + 1) z).mul_const (legendre (l + 1) t))
      (fun l z hz => by
        rcases l with _ | l
        · simp
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
            abs_of_nonneg (by positivity : (0:ℝ) ≤ (l + 1 : ℕ))]
          have hzρ : |z| ≤ ρ := (abs_lt.mpr hz).le
          calc ((l + 1 : ℕ) : ℝ) * |z|^l * |legendre (l + 1) t|
              ≤ ((l + 1 : ℕ) : ℝ) * |z|^l * 1 :=
                mul_le_mul_of_nonneg_left (abs_legendre_le_one (l + 1) ht) (by positivity)
            _ ≤ ((l + 1 : ℕ) : ℝ) * ρ^l := by
                rw [mul_one]; gcongr)
      h0ρ (hsummable 0 (by simp)) hyρ
    have hsu_y : Summable (fun l : ℕ => (l : ℝ) * y^(l - 1) * legendre l t) := by
      refine Summable.of_norm_bounded (g := fun l => (l : ℝ) * ρ^(l - 1)) hu ?_
      intro l
      rcases l with _ | l
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ (l + 1 : ℕ))]
        have hyρ' : |y| ≤ ρ := (abs_lt.mpr hyρ).le
        calc ((l + 1 : ℕ) : ℝ) * |y|^l * |legendre (l + 1) t|
            ≤ ((l + 1 : ℕ) : ℝ) * |y|^l * 1 :=
              mul_le_mul_of_nonneg_left (abs_legendre_le_one (l + 1) ht) (by positivity)
          _ ≤ ((l + 1 : ℕ) : ℝ) * ρ^l := by rw [mul_one]; gcongr
    have hshift_sum : (∑' l : ℕ, (l : ℝ) * y^(l - 1) * legendre l t) =
        ∑' l : ℕ, ((l : ℝ) + 1) * y^l * legendre (l + 1) t := by
      rw [hsu_y.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    rwa [hshift_sum] at hts
  have hode (y : ℝ) (hy : |y| < 1) :
      (1 - 2 * y * t + y^2) * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) + (y - t) * F y = 0 := by
    have hsf := hsummable y hy
    have hsd : Summable (fun l : ℕ => ((l:ℝ) + 1) * y^l * legendre (l + 1) t) := by
      refine Summable.of_norm_bounded (summable_nat_add_one_mul_pow (abs_nonneg y) hy) ?_
      intro l
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (l:ℝ) + 1)]
      exact mul_le_of_le_one_right (by positivity) (abs_legendre_le_one (l + 1) ht)
    let D := ∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t
    have h1 : D = legendre 1 t + ∑' l : ℕ, ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t := by
      dsimp [D]
      rw [hsd.tsum_eq_zero_add]
      simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one, one_mul, Nat.cast_add, Nat.cast_one]
      congr 1; apply tsum_congr; intro l; ring
    have h2 : (-2 * y * t) * D = ∑' l : ℕ, (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t := by
      dsimp [D]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ]; ring
    have h3 : y^2 * D = ∑' l : ℕ, ((l:ℝ) + 1) * y^(l + 2) * legendre (l + 1) t := by
      dsimp [D]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ, pow_succ]; ring
    have hsC : Summable (fun l : ℕ => (l : ℝ) * y^(l + 1) * legendre l t) := by
      have hs : Summable (fun l : ℕ => ((l:ℝ) + 1) * y^(l + 2) * legendre (l + 1) t) := by
        have := hsd.mul_left (y^2)
        convert this using 1; funext l; rw [pow_succ, pow_succ]; ring
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hs
    have h3' : y^2 * D = ∑' l : ℕ, (l : ℝ) * y^(l + 1) * legendre l t := by
      rw [h3, hsC.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    have h4 : (-t) * F y = (-t) * legendre 0 t + ∑' l : ℕ, (-t) * y^(l + 1) * legendre (l + 1) t := by
      dsimp [F]
      rw [hsf.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
      simp only [pow_zero, one_mul]
      congr 1; apply tsum_congr; intro l; ring
    have h5 : y * F y = ∑' l : ℕ, y^(l + 1) * legendre l t := by
      dsimp [F]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ]; ring
    have hsA : Summable (fun l : ℕ => ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t) := by
      have := (summable_nat_add_iff 1).mpr hsd
      convert this using 1; funext l; push_cast; ring
    have hsB : Summable (fun l : ℕ => (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t) := by
      have := hsd.mul_left (-2 * y * t)
      convert this using 1; funext l; rw [pow_succ]; ring
    have hsD : Summable (fun l : ℕ => (-t) * y^(l + 1) * legendre (l + 1) t) := by
      have := ((summable_nat_add_iff 1).mpr hsf).mul_left (-t)
      convert this using 1; funext l; ring
    have hsE : Summable (fun l : ℕ => y^(l + 1) * legendre l t) := by
      have := hsf.mul_left y
      convert this using 1; funext l; rw [pow_succ]; ring
    have hcomb : (1 - 2 * y * t + y^2) * D + (y - t) * F y =
        (legendre 1 t - t * legendre 0 t) +
        ∑' l : ℕ, y^(l + 1) * (((l:ℝ) + 2) * legendre (l + 2) t -
          (2 * (l:ℝ) + 3) * t * legendre (l + 1) t + ((l:ℝ) + 1) * legendre l t) := by
      have hlhs : (1 - 2 * y * t + y^2) * D + (y - t) * F y =
          D + (-2 * y * t) * D + y^2 * D + (-t) * F y + y * F y := by ring
      rw [hlhs, h2, h3', h1, h4, h5]
      have htsum_eq :
          (∑' l : ℕ, ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t) +
          (∑' l : ℕ, (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t) +
          (∑' l : ℕ, (l : ℝ) * y^(l + 1) * legendre l t) +
          (∑' l : ℕ, (-t) * y^(l + 1) * legendre (l + 1) t) +
          (∑' l : ℕ, y^(l + 1) * legendre l t) =
          ∑' l : ℕ, y^(l + 1) * (((l:ℝ) + 2) * legendre (l + 2) t -
            (2 * (l:ℝ) + 3) * t * legendre (l + 1) t + ((l:ℝ) + 1) * legendre l t) := by
        rw [← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC,
          ← ((hsA.add hsB).add hsC).tsum_add hsD,
          ← (((hsA.add hsB).add hsC).add hsD).tsum_add hsE]
        apply tsum_congr; intro l; ring
      linarith
    rw [hcomb, legendre_one, legendre_zero]
    simp_rw [legendre_recurrence, mul_zero, tsum_zero]
    ring
  let g (y : ℝ) : ℝ := Real.sqrt (1 - 2 * y * t + y^2) * F y
  have hg_deriv (y : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt g 0 y := by
    have hy' : |y| < 1 := abs_lt.mpr hy
    have hqpos := hquad_pos y hy'
    have hq_deriv : HasDerivAt (fun z : ℝ => 1 - 2 * z * t + z^2) (2 * (y - t)) y := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - 2 * z * t) (-2 * t) y := by
        have hlin : HasDerivAt (fun z : ℝ => 2 * z * t) (2 * 1 * t) y :=
          ((hasDerivAt_id y).const_mul 2).mul_const t
        have hsub : HasDerivAt (fun z : ℝ => (1:ℝ) - 2 * z * t) (0 - 2 * 1 * t) y :=
          (hasDerivAt_const y (1:ℝ)).sub hlin
        convert hsub using 1; ring
      have h2 : HasDerivAt (fun z : ℝ => z^2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert h1.add h2 using 1; ring
    have hsq_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (1 - 2 * z * t + z^2))
        ((y - t) / Real.sqrt (1 - 2 * y * t + y^2)) y := by
      convert hq_deriv.sqrt hqpos.ne' using 1
      have hne : Real.sqrt (1 - 2 * y * t + y^2) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      field_simp
    have hprod := hsq_deriv.mul (hderiv y hy')
    convert hprod using 1
    have hne : Real.sqrt (1 - 2 * y * t + y^2) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hsq : Real.sqrt (1 - 2 * y * t + y^2)^2 = 1 - 2 * y * t + y^2 := Real.sq_sqrt hqpos.le
    have ho := hode y hy'
    symm
    calc (y - t) / Real.sqrt (1 - 2 * y * t + y^2) * F y +
          Real.sqrt (1 - 2 * y * t + y^2) * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t)
        = (Real.sqrt (1 - 2 * y * t + y^2)^2 * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) +
            (y - t) * F y) / Real.sqrt (1 - 2 * y * t + y^2) := by
          field_simp; ring
      _ = 0 := by rw [hsq, ho, zero_div]
  have hg_const : g r = g 0 := by
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have hsub : Set.Icc r 0 ⊆ Set.Ioo (-1:ℝ) 1 := by
        intro y ⟨hy1, hy2⟩
        have hr' := abs_lt.mp hr
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
        (fun y hy => (hg_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg_deriv y (hsub ⟨hy.1.le, hy.2.le⟩))
      have hne : (0 : ℝ) - r ≠ 0 := by linarith
      rw [eq_comm, div_eq_zero_iff] at hc
      linarith [hc.resolve_right hne]
    · rfl
    · have hsub : Set.Icc 0 r ⊆ Set.Ioo (-1:ℝ) 1 := by
        intro y ⟨hy1, hy2⟩
        have hr' := abs_lt.mp hr
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hgt
        (fun y hy => (hg_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg_deriv y (hsub ⟨hy.1.le, hy.2.le⟩))
      have hne : r - 0 ≠ 0 := by linarith
      rw [eq_comm, div_eq_zero_iff] at hc
      linarith [hc.resolve_right hne]
  have hg0 : g 0 = 1 := by
    dsimp [g, F]
    rw [tsum_eq_single 0]
    · simp [legendre_zero]
    · intro l hl; simp [zero_pow hl]
  rw [hg0] at hg_const
  have hqpos := hquad_pos r hr
  have hFr : F r = 1 / Real.sqrt (1 - 2 * r * t + r^2) := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hqpos).ne').mpr
    dsimp [g] at hg_const
    linarith
  rw [← hFr]
  exact (hsummable r hr).hasSum

end AtomicIonization.Universal
