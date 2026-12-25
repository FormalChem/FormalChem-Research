module

public import FormalChemResearch.LowerEndotacticPersistence.Classical

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter MeasureTheory LowerEndotacticPersistence.Affine
variable {n : ℕ} {R : Type*} [Fintype R] (N : Network (Fin n) R)

theorem integral_iff (k : ℝ → R → ℝ) (x : ℝ → Vec n) :
    N.Solution k x ↔ (∀ t ≥ 0, Chemlib.Kinetics.IsPos (x t)) ∧
      ∀ T ≥ 0, ∀ i, IntervalIntegrable (fun t => N.field (k t) (x t) i) volume 0 T ∧
        x T i = x 0 i + ∫ t in (0:ℝ)..T, N.field (k t) (x t) i := by
  let v (i : Fin n) (t : ℝ) := N.field (k t) (x t) i
  constructor
  · intro hx
    refine ⟨hx.pos,?_⟩
    intro T ht i
    have eq : ∀ᵐ t : ℝ, t ∈ uIoc 0 T → deriv (fun s => x s i) t = v i t := by
      rw [uIoc_of_le ht]
      filter_upwards [hx.ode] with t hd h
      exact (hasDerivAt_pi.mp (hd h.1) i).deriv
    have ac := hx.ac T ht i
    refine ⟨ac.intervalIntegrable_deriv.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr eq),?_⟩
    change x T i = x 0 i + ∫ t in (0:ℝ)..T, v i t
    rw [← intervalIntegral.integral_congr_ae eq,ac.integral_deriv_eq_sub]
    ring
  rintro ⟨pos,h⟩
  refine ⟨pos,?_,?_⟩
  · intro T ht i
    have ac := (h T ht i).1.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    apply (ac.add (show AbsolutelyContinuousOnInterval (fun _ : ℝ => x 0 i) 0 T from
      contDiffOn_const.absolutelyContinuousOnInterval)).congr
    intro s hs
    exact (add_comm _ _).trans (h s (uIcc_of_le ht ▸ hs).1 i).2.symm
  have all := ae_all_iff.mpr fun m : ℕ => ae_all_iff.mpr fun i : Fin n =>
    (h m (Nat.cast_nonneg _) i).1.ae_hasDerivAt_integral
  filter_upwards [all] with t ht h0
  obtain ⟨m,hm⟩ := exists_nat_gt t
  apply hasDerivAt_pi.mpr
  intro i
  have hd := ht m i (by rw [uIcc_of_le (Nat.cast_nonneg _)]; exact ⟨h0.le,hm.le⟩) 0 (by simp)
  apply (hd.const_add (x 0 i)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds h0] with s hs
  exact (h s hs i).2

def scaleRate (S : ℝ) (e : R) := S ^ ((∑ i, N.src e i) - 1)

theorem scaled_rate_box {a b S : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < S) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ k, RateBox a b k →
      RateBox l u (fun t e => k t e * scaleRate N S e) := by
  have pos (e) : 0 < scaleRate N S e := Real.rpow_pos_of_pos hs _
  obtain ⟨m,B,hm,hB,bd⟩ := finite_box _ pos
  refine ⟨a*m,b*B,mul_pos ha hm,mul_le_mul hab hB hm.le (ha.le.trans hab),
    fun k hk => ⟨fun e => (hk.1 e).mul_const _,?_⟩⟩
  filter_upwards [hk.2] with t ht h0 e
  exact ⟨mul_le_mul (ht h0 e).1 (bd e).1 hm.le (ha.le.trans (ht h0 e).1),
    mul_le_mul (ht h0 e).2 (bd e).2 (pos e).le (ha.le.trans hab)⟩

theorem scaled_solution {S : ℝ} (hs : 0 < S) {k : ℝ → R → ℝ} {x : ℝ → Vec n}
    (hx : N.Solution k x) :
    N.Solution (fun t e => k t e * scaleRate N S e) (fun t i => x t i / S) := by
  refine ⟨fun t ht i => div_pos (hx.pos t ht i) hs,?_,?_⟩
  · intro T ht i
    simpa only [div_eq_inv_mul] using (hx.ac T ht i).const_mul S⁻¹
  filter_upwards [hx.ode] with t ht h0
  apply hasDerivAt_pi.mpr
  intro i
  convert (hasDerivAt_pi.mp (ht h0) i).div_const S using 1
  simp only [Network.field,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have hn := (Real.rpow_pos_of_pos hs (∑ j, N.src e j)).ne'
  simp only [mon,scaleRate,Real.div_rpow (hx.pos t h0.le _).le hs.le,
    Finset.prod_div_distrib,← Real.rpow_sum_of_pos hs,Real.rpow_sub hs,Real.rpow_one]
  field_simp

theorem normalized_persistence (hn : N.IsLowerEndotactic) {a b δ : ℝ} (ha : 0 < a)
    (hd : 0 < δ) : ∃ h ∈ Ioo (0:ℝ) 1, ∀ (k : ℝ → R → ℝ) (x : ℝ → Vec n),
    RateBox a b k → N.Solution k x → (∀ i, δ ≤ x 0 i) → (∀ t ≥ 0, ∀ i, x t i ≤ 1/2) →
    ∀ t ≥ 0, ∀ i, h < x t i := by
  obtain ⟨ε,he,h⟩ := uniform_persistence_of_lowerEndotactic_caratheodory N hn (b := b) ha
    (by norm_num : (0:ℝ)<1/2) hd
  exact ⟨min (ε/2) (1/2),⟨lt_min (half_pos he) (by norm_num),min_lt_of_right_lt (by norm_num)⟩,
    fun k x hk hx hi hu t ht i => (min_le_left ..).trans_lt
      ((half_lt_self he).trans_le (h k x hk hx hi hu t ht i))⟩

end LowerEndotacticPersistence
