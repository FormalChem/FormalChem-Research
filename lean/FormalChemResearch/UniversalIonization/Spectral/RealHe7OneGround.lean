module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGap

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

namespace OrbGround

variable {Z : ℝ}

def slater (hZ : 0 < Z) : OrbH :=
  graphOf spaceDirections (slater_memLp 0 hZ) (slaterGradient_memLp 0 hZ) (slater_weakDerivative 0 hZ)

def state (hZ : 0 < Z) : OrbH := (Real.sqrt (Z^3/Real.pi) : ℂ) • slater hZ

theorem state_val (hZ : 0 < Z) : v1 (state hZ) = hyd1s Z := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Z^3/Real.pi) : ℂ) (v1 (slater hZ)),
    (slater_memLp 0 hZ).coeFn_toLp, hyd1s_ae hZ] with x hx hy hz
  refine hx.trans (Eq.trans ?_ hz.symm)
  change (Real.sqrt (Z^3/Real.pi) : ℂ) * (slater_memLp 0 hZ).toLp _ x = _
  rw [hy]
  simp [hydFn,slaterOrbital,radialPrimitive]

theorem state_grad (hZ : 0 < Z) : gradSq (state hZ) = Z^2 := by
  have hd (i : Fin 3) : ∀ᵐ x, (state hZ).val (some i) x =
      hydFn Z x * ((-Z * (x i / ‖x‖) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (Z^3/Real.pi) : ℂ) ((slater hZ).val (some i)),
      (slaterGradient_memLp 0 hZ i).coeFn_toLp] with x hx hy
    refine hx.trans ?_
    change (Real.sqrt (Z^3/Real.pi) : ℂ) * (slaterGradient_memLp 0 hZ i).toLp _ x = _
    rw [hy]
    simp [slaterGradient, radialSlope, radialPrimitive, hydFn]
    ring
  unfold gradSq
  simp_rw [lp_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp ((state hZ).val (some i))).norm.integrable_sq)]
  calc
    _ = ∫ x, ‖hydFn Z x‖ ^ 2 * Z^2 := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hd, Measure.ae_ne (volume : Measure Space) 0] with x hx hn
      have he := EuclideanSpace.norm_sq_eq x
      simp only [Real.norm_eq_abs, sq_abs] at he
      simp only [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        neg_sq, div_pow, ← Finset.mul_sum, ← Finset.sum_div, ← he,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)), mul_one]
    _ = _ := by rw [integral_mul_const,hydFn_mass hZ,one_mul]

theorem state_nuc (hZ : 0 < Z) : nuc1 (hyd1s Z) = Z := by
  have hm := space_moment_div_norm 0 (show 0 < 2*Z by positivity)
  norm_num [Nat.factorial] at hm
  calc
    _ = Z ^ 3 / Real.pi * ∫ x : Space, Real.exp (-(2 * Z * ‖x‖)) / ‖x‖ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hyd1s_ae hZ] with x hx
      rw [hx, hydFn_sq hZ, neg_mul, mul_div_assoc]
    _ = _ := by rw [hm]; field_simp; ring

def shifted (Z : ℝ) (u v : OrbH) : ℂ :=
  hPairZ Z u v + ((Z^2/2 : ℝ) : ℂ) * ⟪v1 u, v1 v⟫_ℂ

theorem diag (Z : ℝ) (f : OrbH) :
    shifted Z f f = ((h1Z Z f + Z^2/2 * ‖v1 f‖^2 : ℝ) : ℂ) := by
  rw [shifted,hPairZ_self,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add]

theorem nonneg (hZ : 0 < Z) (f : OrbH) : 0 ≤ (shifted Z f f).re := by
  rw [diag, Complex.ofReal_re]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (hyd1s Z) (v1 f)) 2
  rw [mul_pow,hyd1s_norm_sq hZ,one_mul] at h
  linarith only [orb_gap_Z hZ f, mul_le_mul_of_nonneg_left h (sq_nonneg Z)]

theorem herm (u v : OrbH) : conj (shifted Z u v) = shifted Z v u := by
  simp only [shifted,hPairZ,map_add,map_sub,map_mul,map_div₀,map_sum,
    inner_conj_symm,Complex.conj_ofReal,map_ofNat]

theorem linear (u v w : OrbH) (z : ℂ) :
    shifted Z u (v + z • w) = shifted Z u v + z * shifted Z u w := by
  have hv : v1 (v + z • w) = v1 v + z • v1 w := rfl
  have hd (i : Fin 3) : (v + z • w).val (some i) = v.val (some i) + z • w.val (some i) := rfl
  simp only [shifted,hPairZ,hv,hd,map_add,map_smul,inner_add_right,inner_smul_right,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem zero_slope (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hb
  have ht := h (-(a+1)/b)
  rw [div_mul_cancel₀ _ hb] at ht
  linarith

theorem vanish (hZ : 0 < Z) {u : OrbH} (hu : shifted Z u u = 0) (f : OrbH) :
    shifted Z u f = 0 := by
  have aux (v : OrbH) : (shifted Z u v).re = 0 := by
    have ht (t : ℝ) := nonneg hZ (v + (t : ℂ) • u)
    have he (t : ℝ) :
        shifted Z (v + (t:ℂ) • u) (v + (t:ℂ) • u) =
        shifted Z v v + t * shifted Z u v + t * conj (shifted Z u v) := by
      rw [linear, ← herm v (v + (t:ℂ) • u), ← herm u (v + (t:ℂ) • u),
        linear, linear, hu, mul_zero, add_zero, map_add,map_mul,Complex.conj_ofReal,herm,herm]
    have ha := zero_slope (shifted Z v v).re (2 * (shifted Z u v).re) (fun t => by
      have h := ht t
      rw [he, Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
        Complex.conj_re] at h
      linarith only [h])
    linarith only [ha]
  have hz : shifted Z u 0 = 0 := by
    have h := linear (Z := Z) u 0 0 1
    simpa using h
  have hi := aux (0 + Complex.I • f)
  rw [linear,hz,zero_add,Complex.I_mul_re] at hi
  exact Complex.ext (aux f) (neg_eq_zero.mp hi)

end OrbGround

open OrbGround in
theorem orb_1s_weak_Z {Z : ℝ} (hZ : 0 < Z) :
    ∃ u : OrbH, v1 u = hyd1s Z ∧ ∀ f : OrbH,
      hPairZ Z u f = -(Z^2/2) * ⟪hyd1s Z, v1 f⟫_ℂ := by
  refine ⟨state hZ,state_val hZ,fun f => ?_⟩
  have hu : shifted Z (state hZ) (state hZ) = 0 := by
    rw [diag,h1Z,state_val,state_nuc hZ,state_grad hZ,hyd1s_norm_sq hZ]
    push_cast
    ring
  have h := vanish hZ hu f
  rw [shifted,state_val] at h
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  push_cast at h
  exact h

theorem orb_1s_weak :
    ∃ u : OrbH, v1 u = e0 ∧ ∀ f : OrbH, hPairZ 2 u f = -2 * ⟪e0,v1 f⟫_ℂ := by
  simpa [hyd1s_two, show (2:ℂ)^2/2 = 2 by norm_num] using
    orb_1s_weak_Z (by norm_num : (0:ℝ) < 2)

theorem orb_1s_weak_nat (Z : ℕ) (hZ : 1 ≤ Z) :
    ∃ u : OrbH, v1 u = hyd1s Z ∧ ∀ f : OrbH,
      hPairZ Z u f = -((Z:ℂ)^2/2) * ⟪hyd1s Z, v1 f⟫_ℂ := by
  simpa only [Complex.ofReal_natCast] using orb_1s_weak_Z (Z := Z) (by exact_mod_cast hZ)

end
end AtomicIonization.Unconditional
