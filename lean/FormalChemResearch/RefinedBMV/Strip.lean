module

public import FormalChemResearch.RefinedBMV.Words

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Strip
open Matrix NormedSpace Complex.HadamardThreeLines
open scoped Matrix.Norms.Frobenius ComplexConjugate
noncomputable section
variable {d : ℕ} {H K L : Mat d}

def flow (H : Mat d) (z : ℂ) := exp (z • H)

theorem flow_add (H : Mat d) (z w : ℂ) :
    flow H (z+w) = flow H z * flow H w := by
  rw [flow,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left z).smul_right w)]
  rfl

@[simp] theorem flow_zero (H : Mat d) : flow H 0 = 1 := by simp [flow]
@[simp] theorem flow_one (H : Mat d) : flow H 1 = exp H := by simp [flow]

theorem flow_star (h : H.IsHermitian) (z : ℂ) : (flow H z)ᴴ = flow H (conj z) := by
  rw [flow,← Matrix.exp_conjTranspose,conjTranspose_smul,h.eq]
  rfl

theorem flow_pow (H : Mat d) (z : ℂ) (n : ℕ) :
    flow H ((n:ℂ)*z) = (flow H z)^n := by
  rw [flow,mul_smul,Nat.cast_smul_eq_nsmul,Matrix.exp_nsmul]
  rfl

theorem energy (A : Mat d) : ‖A‖^2 = (Aᴴ*A).trace.re := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),Matrix.trace,
    Complex.re_sum, Finset.sum_comm]
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.re_sum,
    Real.rpow_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem flow_bound (h : H.IsHermitian) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Set.Icc a b → ‖flow H z‖ ≤ C := by
  have hf : Continuous (fun t : ℝ => ‖flow H (t:ℂ)‖) :=
    ((differentiable_exp_smul_const ℂ H).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hf).bddAbove
  refine ⟨max 0 C, le_max_left _ _,fun z hz => ?_⟩
  have e : ‖flow H z‖ = ‖flow H (z.re:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy,energy,flow_star h,flow_star h,← flow_add,← flow_add]
    rw [show conj z + z = conj (z.re:ℂ) + z.re by apply Complex.ext <;> simp]
  rw [e]
  exact (hC (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)

def path (H K L : Mat d) (m : ℕ) (z : ℂ) :=
  flow H z * flow K z * flow L ((m:ℂ)-z)

theorem interpolation (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) {u : ℝ} (hu : 1 ≤ u) {a b : ℝ}
    (left : ∀ z : ℂ, z.re = 0 → ‖path H K L m z‖ ≤ a)
    (right : ∀ z : ℂ, z.re = u → ‖path H K L m z‖ ≤ b)
    (mid : ‖path H K L m 1‖ = a) (hb : 0 ≤ b) : a ≤ b := by
  have hp : Differentiable ℂ (path H K L m) :=
    ((differentiable_exp_smul_const ℂ H).mul (differentiable_exp_smul_const ℂ K)).mul
      ((differentiable_exp_smul_const ℂ L).comp ((differentiable_const (m:ℂ)).sub differentiable_id))
  obtain ⟨A,hA,eA⟩ := flow_bound hH 0 u
  obtain ⟨B,hB,eB⟩ := flow_bound hK 0 u
  obtain ⟨C,hC,eC⟩ := flow_bound hL (m-u) m
  have bound : BddAbove ((norm ∘ path H K L m) '' verticalClosedStrip 0 u) := by
    refine ⟨A*B*C, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change z.re ∈ Set.Icc 0 u at hz
    have hc : ((m:ℂ)-z).re ∈ Set.Icc ((m:ℝ)-u) m := by
      simp only [Complex.sub_re,Complex.natCast_re, Set.mem_Icc]
      constructor <;> linarith [hz.1,hz.2]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (eA z hz) (eB z hz) (norm_nonneg _) hA))
      (eC _ hc) (norm_nonneg _) (mul_nonneg hA hB))
  have hpos : 0 < u := by linarith
  have h := norm_le_interp_of_mem_verticalClosedStrip' (z := 1) hpos
    (show (1:ℂ).re ∈ Set.Icc 0 u by simp [hu]) hp.diffContOnCl bound left right
  rw [mid,Complex.one_re,sub_zero,sub_zero] at h
  by_contra! hba
  have ha := hb.trans_lt hba
  have e := Real.rpow_lt_rpow hb hba (show 0 < 1/u by positivity)
  have hh := h.trans_lt (mul_lt_mul_of_pos_left e (Real.rpow_pos_of_pos ha _))
  rw [← Real.rpow_add ha,sub_add_cancel,Real.rpow_one] at hh
  exact (lt_irrefl _) hh

theorem path_energy (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) (z : ℂ) :
    ‖path H K L m z‖^2 =
      (flow K (conj z) * flow H (2*z.re) * flow K z * flow L (2*(m-z.re))).trace.re := by
  have hz : conj z + z = 2*(z.re : ℂ) := by apply Complex.ext <;> simp; ring
  have he : (m-z) + conj ((m:ℂ)-z) = 2*((m:ℂ)-z.re) := by
    apply Complex.ext <;> simp; ring
  rw [energy,path,conjTranspose_mul,conjTranspose_mul,flow_star hH,flow_star hK,flow_star hL,
    Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc,← hz,← he,flow_add]

theorem left_energy (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖path H K L m z‖^2 = (flow L 2 ^ m).trace.re := by
  rw [path_energy hH hK hL,hz,Complex.ofReal_zero,mul_zero,flow_zero,mul_one,
    ← flow_add,show conj z + z = 0 by apply Complex.ext <;> simp [hz],flow_zero,
    one_mul,sub_zero,mul_comm,flow_pow]

theorem middle_energy (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) (h : flow L 2 = exp K * flow H 2 * exp K) :
    ‖path H K L m 1‖^2 = (flow L 2 ^ m).trace.re := by
  rw [path_energy hH hK hL,Complex.one_re,Complex.ofReal_one,map_one,mul_one,flow_one,
    ← h,← flow_add,show (2:ℂ)+2*(m-1) = m*2 by ring,flow_pow]

theorem right_energy (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) {z : ℂ} (hz : z.re = m) :
    ‖path H K L m z‖^2 = (flow H 2 ^ m * flow K 2 ^ m).trace.re := by
  rw [path_energy hH hK hL,hz,Complex.ofReal_natCast,sub_self,mul_zero,flow_zero,
    mul_one,Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,← flow_add,
    show z + conj z = 2*(m:ℂ) by apply Complex.ext <;> simp [hz]; ring,
    mul_comm (2:ℂ),flow_pow,flow_pow]

theorem trace_interpolation (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (m : ℕ) (hm : 0 < m) (h : flow L 2 = exp K * flow H 2 * exp K) :
    (flow L 2 ^ m).trace.re ≤ (flow H 2 ^ m * flow K 2 ^ m).trace.re := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have e : (m:ℂ).re = m := by simp
  have hs : ‖path H K L m 1‖ ≤ ‖path H K L m m‖ := by
    apply interpolation hH hK hL m hm' _ _ rfl (norm_nonneg _)
    · intro z hz
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [left_energy hH hK hL m hz,middle_energy hH hK hL m h]
    · intro z hz
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [right_energy hH hK hL m hz,right_energy hH hK hL m e]
  rw [← middle_energy hH hK hL m h,← right_energy hH hK hL m e]
  exact pow_le_pow_left₀ (norm_nonneg _) hs 2

end
end FormalChemResearch.RefinedBMV.Strip
