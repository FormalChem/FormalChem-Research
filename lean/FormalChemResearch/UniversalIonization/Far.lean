module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


open Filter

/-- Preserve the original positive level along the inward sequence, even for β = 0. -/
theorem tower {D : ℝ → ℝ} {P : ℝ → ℝ → Prop} {R z β r w : ℝ}
    (cap : ∀ u, 0 < u → u ≤ R → 0 ≤ D u ∧ D u ≤ z)
    (cost : ∀ u s, 0 < u → u ≤ R → P u s →
      s * u ^ 3 ≤ 82 * β ^ 2 + 13 / 60 * (D u * u) ^ 2)
    (step : ∀ u s, 0 < u → u ≤ R → P u s →
      P (19 / 20 * u) (s + D u ^ 2 * (20 / (19 * u) - 1 / u)))
    (hr : 0 < r) (hR : r ≤ R) (hp : P r w) : w * r ^ 3 ≤ 360 * β ^ 2 := by
  by_contra! h
  let v := fun j : ℕ => (19 / 20 : ℝ) ^ j * r
  have pos (j : ℕ) : 0 < v j := by unfold v; positivity
  have le (j : ℕ) : v j ≤ R :=
    (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hR
  have seq (j : ℕ) : ∃ s, P (v j) s ∧ w * r ^ 3 ≤ s * v j ^ 3 := by
    induction j with
    | zero => exact ⟨w, by simpa [v], by simp [v]⟩
    | succ j ih =>
      obtain ⟨s, hs, hw⟩ := ih
      have hj : v (j+1) = 19 / 20 * v j := by unfold v; rw [pow_succ]; ring
      rw [hj]
      refine ⟨_, step _ _ (pos j) (le j) hs, hw.trans ?_⟩
      have hv := pos j
      rw [show (s + D (v j) ^ 2 * (20 / (19 * v j) - 1 / v j)) *
          (19 / 20 * v j) ^ 3 =
          (19 / 20) ^ 3 * (s * v j ^ 3 + (D (v j) * v j) ^ 2 / 19) by field_simp; ring]
      linarith only [cost _ _ hv (le j) hs, h, hw, sq_nonneg β]
  have lim : Tendsto v atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 19 / 20 by norm_num) (by norm_num)).mul_const r
  have lim' := tendsto_const_nhds (x := 82 * β ^ 2) |>.add
    (((lim.const_mul z).pow 2).const_mul (13 / 60 : ℝ))
  have hu : w * r ^ 3 ≤ 82 * β ^ 2 + 13 / 60 * (z * 0) ^ 2 := by
    apply ge_of_tendsto lim'
    filter_upwards with j
    obtain ⟨s, hs, hw⟩ := seq j
    obtain ⟨hd, hz⟩ := cap _ (pos j) (le j)
    have hv := pos j
    refine (hw.trans (cost _ _ hv (le j) hs)).trans ?_
    gcongr
  linarith only [hu, h, sq_nonneg β]

theorem far_tail {R D y : ℝ} (hr : 0 < R) (hy : 0 ≤ y)
    (h : D ^ 2 * (1 / (2 * R / 3) - 1 / R) * (2 * R / 3) ^ 3 ≤
      360 * (R * y) ^ 2) : D ≤ 50 * y := by
  rw [show D ^ 2 * (1 / (2 * R / 3) - 1 / R) * (2 * R / 3) ^ 3 =
    4 / 27 * D ^ 2 * R ^ 2 by field_simp; ring] at h
  have hs : D ^ 2 ≤ 2430 * y ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    linarith only [h]
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < D + 50 * y by linarith)]

theorem far_cost {x r d : ℝ} (hx : 1 ≤ x) (hx3 : 50 ≤ x ^ 3)
    (hr : 0 < r) (hrx : r ≤ 2 / x ^ 5) (hd : 0 ≤ d) :
    (2 * (8*x^77 + (25000*x^42 + 154*x^28*d)/r^2) + d^2/(6*r))*r^3 ≤
      82*(2*x^31)^2 + 13/60*(d*r)^2 := by
  have hp : 0 < x := by linarith
  have hc := (le_div_iff₀ (by positivity : 0 < x^5)).mp hrx
  have h₁ : 16*x^77*r^3 ≤ 32*(2*x^31)^2 := by
    have h := pow_le_pow_left₀ (by positivity) hc 3
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^62)]
  have h₂ : 50000*x^42*r ≤ (2*x^31)^2 := by
    have hg : 125000 ≤ x ^ 25 := calc
      (125000 : ℝ) = 50 ^ 3 := by norm_num
      _ ≤ (x^3)^3 := by gcongr
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hx (by decide)
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ x^37),
      mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ x^37), pow_pos hp 37]
  have h₃ : 308*x^28*(d*r) ≤ 31/10*(2*x^31)*(d*r) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx3 (by positivity : 0 ≤ x^28), pow_pos hp 28]
  rw [show (2 * (8*x^77 + (25000*x^42 + 154*x^28*d)/r^2) + d^2/(6*r))*r^3 =
    16*x^77*r^3 + 50000*x^42*r + 308*x^28*(d*r) + (d*r)^2/6 by field_simp; ring]
  linarith only [h₁, h₂, h₃, sq_nonneg (d*r - 31*(2*x^31)), sq_nonneg (2*x^31)]

end UniversalIonization
