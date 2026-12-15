import PerdewSunSchurPSD6.S6Assembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace PerdewSunSchurPSD6

/-- Squaring converts the half-integer power and the half-rate exponential
to the integer monomial with degree `2*j+1`. -/
theorem s7_half_power_antitone (j : ℕ) :
    AntitoneOn (fun x : ℝ => x ^ ((j : ℝ) + 1 / 2) * Real.exp (-(x / 2)))
      (Set.Ici (2 * (j : ℝ) + 1)) := by
  intro x hx y _ hxy
  have hx' : ((2 * j + 1 : ℕ) : ℝ) ≤ x := by push_cast; exact hx
  have hx0 := (Nat.cast_nonneg (2 * j + 1) : (0 : ℝ) ≤ _).trans hx'
  have hy0 := hx0.trans hxy
  have sq (z : ℝ) (hz : 0 ≤ z) :
      (z ^ ((j : ℝ) + 1 / 2) * Real.exp (-(z / 2))) ^ 2 =
        z ^ (2 * j + 1) * Real.exp (-z) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hz, ← Real.exp_nat_mul,
      show ((j : ℝ) + 1 / 2) * (↑(2 : ℕ) : ℝ) = ↑(2 * j + 1 : ℕ) by push_cast; ring,
      Real.rpow_natCast, show (↑(2 : ℕ) : ℝ) * -(z / 2) = -z by push_cast; ring]
  dsimp only
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sq x hx0, sq y hy0]
  exact pow_mul_exp_antitoneOn (2 * j + 1) hx' (hx'.trans hxy) hxy

/-- With `x = p u²`, the extra factor `u` is exactly `√x / √p`. -/
theorem s7_radial_monomial_le (j : ℕ) {p U u : ℝ} (hp : 0 < p) (hU : 0 < U)
    (hu : U ≤ u) (hwide : 2 * (j : ℝ) + 1 ≤ p * U ^ 2) :
    u * (p * u ^ 2) ^ j * Real.exp (-(p * u ^ 2 / 2)) ≤
      U * (p * U ^ 2) ^ j * Real.exp (-(p * U ^ 2 / 2)) := by
  have hpu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le hu 2) hp.le
  have he (r : ℝ) (hr : 0 < r) :
      (p * r ^ 2) ^ ((j : ℝ) + 1 / 2) * Real.exp (-(p * r ^ 2 / 2)) =
        Real.sqrt p * (r * (p * r ^ 2) ^ j * Real.exp (-(p * r ^ 2 / 2))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hp.le, Real.sqrt_sq hr.le]
    ring
  have h := s7_half_power_antitone j hwide (hwide.trans hpu) hpu
  dsimp only at h
  rw [he u (hU.trans_le hu), he U hU] at h
  exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.mpr hp)).mp h

/-- The complete contact estimate in units of the slow Yukawa exponential. -/
theorem s7_hermiteSingle6_direct_le {p a U u : ℝ} (hp : 0 < p) (k : ℕ)
    (hU : 0 < U) (hu : U ≤ u) (hhalf : a ≤ p * U / 2)
    (hwide : 2 * (k : ℝ) + 1 ≤ p * U ^ 2) :
    u * |hermiteSingle6 p k u| ≤ Real.exp (-a * u) *
      (U * s6Pi32 p * lagAbsPoly k (p * U ^ 2) * Real.exp (-(p * U ^ 2 / 2))) := by
  have hu0 := hU.trans_le hu
  have hx : 0 ≤ p * u ^ 2 := by positivity
  have hpoly : u * lagAbsPoly k (p * u ^ 2) * Real.exp (-(p * u ^ 2 / 2)) ≤
      U * lagAbsPoly k (p * U ^ 2) * Real.exp (-(p * U ^ 2 / 2)) := by
    simp only [lagAbsPoly, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_left_comm u, mul_left_comm U,
      mul_assoc _ (u * _) _, mul_assoc _ (U * _) _]
    exact mul_le_mul_of_nonneg_left
      (s7_radial_monomial_le j hp hU hu (by linarith)) (abs_nonneg _)
  have he : Real.exp (-(p * u ^ 2)) ≤ Real.exp (-a * u) * Real.exp (-(p * u ^ 2 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have ha : a ≤ p * u / 2 := hhalf.trans (by gcongr)
    linarith [mul_le_mul_of_nonneg_right ha hu0.le]
  have hp32 := s6Pi32_nonneg hp.le
  change u * |s6Pi32 p * (lag k).eval (p * u ^ 2) * Real.exp (-(p * u ^ 2))| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hp32, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ u * (s6Pi32 p * lagAbsPoly k (p * u ^ 2) *
        (Real.exp (-a * u) * Real.exp (-(p * u ^ 2 / 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (lag_eval_abs_le_lagAbsPoly k hx) hp32) he
        (Real.exp_pos _).le (mul_nonneg hp32 (lagAbsPoly_nonneg _ hx))) hu0.le
    _ = Real.exp (-a * u) * s6Pi32 p *
        (u * lagAbsPoly k (p * u ^ 2) * Real.exp (-(p * u ^ 2 / 2))) := by ring
    _ ≤ Real.exp (-a * u) * s6Pi32 p *
        (U * lagAbsPoly k (p * U ^ 2) * Real.exp (-(p * U ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

/-- Gaussian direct charge at the slab cutoff, with the residual half-decay retained. -/
def s7DirectHermCharge (cs : ComplexCertSpec) (U : ℝ) : ℝ :=
  4 * Real.pi * U * (∑ b : Fin cs.nBE, ∑ i : Fin cs.nE, ∑ k : Fin 7,
    cBlockAbsWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i) *
      lagAbsPoly k.val (cs.p i * U ^ 2) * Real.exp (-(cs.p i * U ^ 2 / 2)))

/-- Either all direct products vanish, or the signed slowest rate absorbs
both the faster rates and the Gaussian charge. -/
def S7DirectTailSignOK (cs : ComplexCertSpec) (U : ℝ) : Prop :=
  ((∀ (b : Fin cs.nBE) (l : Fin (cs.E b).rank) (i : Fin cs.nE × Fin 7),
        (cs.E b).v l i = 0 ∨ (cs.E b).v0 l = 0)
    ∧ ∀ (b : Fin cs.nBY) (l : Fin (cs.Y b).rank) (i : Fin cs.nY),
        (cs.Y b).v l i = 0 ∨ (cs.Y b).v0 l = 0)
  ∨ ∃ i0 : Fin cs.nY,
      (∀ i, cs.y i0 ≤ cs.y i) ∧ (∀ i, cs.y i0 ≤ cs.p i * U / 2) ∧
      (∀ i, 13 ≤ cs.p i * U ^ 2) ∧
      s7DirectHermCharge cs U + s6DirectSlowest cs i0 + s6DirectFaster cs i0 U ≤ 0

theorem s7_direct_hermite_sum_le (cs : ComplexCertSpec) {a t U u : ℝ}
    (ht : 0 < t) (hU : 0 < U) (hu : U ≤ u)
    (hhalf : ∀ i, a ≤ cs.p i * U / 2) (hwide : ∀ i, 13 ≤ cs.p i * U ^ 2) :
    (∑ b, t * cBlockRealDirect (cs.E b) (hermiteEntry6 cs.p) 1 t u) ≤
      Real.exp (-a * u) / (4 * Real.pi * u) * s7DirectHermCharge cs U := by
  have hu0 := hU.trans_le hu
  rw [s7DirectHermCharge, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_cBlockRealDirect_le (cs.E b) (hermiteEntry6 cs.p) ht)) ht.le).trans ?_
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, ← Finset.univ_product_univ,
    Finset.sum_product]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  have hk : (k.val : ℝ) ≤ 6 := by exact_mod_cast (show k.val ≤ 6 by omega)
  have hs := s7_hermiteSingle6_direct_le (cs.p_pos i) k.val hU hu (hhalf i)
    (by linarith [hwide i])
  simp only [hermiteEntry6, one_pow, mul_one]
  apply (mul_le_mul_iff_of_pos_left hu0).mp
  rw [mul_left_comm u]
  refine (mul_le_mul_of_nonneg_left hs (cBlockAbsWeight_nonneg _ _ _)).trans_eq ?_
  field_simp

/-- The repaired finite charge check implies the original continuous
zero-endpoint slab obligation, uniformly in its temporal cutoff. -/
theorem s7_directTailNonpos_of_signOK (cs : ComplexCertSpec) {U thi : ℝ}
    (hU : 0 < U) (hSign : S7DirectTailSignOK cs U) : DirectTailNonpos cs U thi := by
  rcases hSign with hzero | ⟨i0, hslow, hhalf, hwide, hcharge⟩
  · exact directTailNonpos_of_signOK cs hU (.inl hzero)
  intro t u ht _ hu
  have hu0 := hU.trans_le hu
  have hY : (∑ b, t * cBlockRealDirect (cs.Y b) (yukawaEntry6 cs.y) 1 t u) ≤
      Real.exp (-cs.y i0 * u) / (4 * Real.pi * u) *
        (s6DirectSlowest cs i0 + s6DirectFaster cs i0 U) := by
    refine (Finset.sum_le_sum fun b _ =>
      cBlockRealDirect_yukawa_le (cs.Y b) cs.y cs.y_pos ht hU hu i0 hslow).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_ite_mul_sum i0 (fun i => cs.y i ^ 2 * Real.exp (-(cs.y i - cs.y i0) * U))
        (fun b i => cBlockAbsWeight (cs.Y b) (some i) none)]
    rfl
  apply (mul_le_mul_iff_of_pos_left ht).mp
  rw [mul_zero, complexDirectCol, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (add_le_add (s7_direct_hermite_sum_le cs ht hU hu hhalf hwide) hY).trans ?_
  rw [← mul_add, ← add_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcharge

end PerdewSunSchurPSD6
