module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

namespace HeShell
open HydrogenAngular

variable {n : ℕ}

def radialW (n l : ℕ) (r : ℝ) : ℂ :=
  ((r * Real.sqrt 2 * hydrogenRadial n l (2*r) : ℝ) : ℂ)

private theorem radialW_sq (n l : ℕ) (r : ℝ) :
    ‖radialW n l r‖^2 = r^2 * 2 * (hydrogenRadial n l (2*r))^2 := by
  rw [radialW,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num)]

theorem radialW_mem (hn : n ≤ 3) (a : Idx n) :
    MemLp (orbital a.val (radialW n a.val.1)) 2 := by
  have hd := deg a
  apply orbital_mem
  · have hc := hydrogenRadial_continuous hd
    unfold radialW
    fun_prop
  simp_rw [radialW_sq]
  apply Integrable.of_integral_ne_zero
  change rOrb n a.val.1 ≠ 0
  rw [radial_second _ _ (by omega) hn hd]
  have hi : (a.val.1 : ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hd
  have hh : 0 < 5*(n:ℝ)^2+1-3*(a.val.1:ℝ)*((a.val.1:ℝ)+1) := by
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ a.val.1 + 1)
      (by positivity : (0:ℝ) ≤ n) |>.mpr hi]
  have : 0 < n := by omega
  positivity

def weighted (hn : n ≤ 3) (a : Idx n) : Orb := (radialW_mem hn a).toLp _

private theorem weighted_ae (hn : n ≤ 3) (a : Idx n) :
    ∀ᵐ x, weighted hn a x = ‖x‖ • basisOrb n a x := by
  filter_upwards [(radialW_mem hn a).coeFn_toLp,basis_ae a] with x hx hy
  refine hx.trans ?_
  rw [hy,scaledHydrogenOrbital,hydrogenOrbital,HydrogenAngular.orbital,HydrogenAngular.orbital,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have he : (2*‖x‖)⁻¹ • ((2:ℝ) • x) = ‖x‖⁻¹ • x := by
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by norm_num),mul_one]
  rw [he,show Real.sqrt (2^3) = 2 * Real.sqrt 2 by
    rw [show (2:ℝ)^3 = 2^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]]
  simp only [radialW,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

private theorem weighted_inner (hn : n ≤ 3) (a b : Idx n) :
    ⟪weighted hn a,weighted hn b⟫_ℂ =
      if a = b then (rOrb n a.val.1 : ℂ) else 0 := by
  rw [weighted,weighted,OAI.Coulomb.inner_toLp_complex]
  simp only [Complex.star_def]
  rw [orbital_pair _ _ (radialW_mem hn a) (radialW_mem hn b)]
  by_cases h : a = b
  · subst b
    simp only [ite_true,Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal,
      radialW_sq,dr,rOrb]
  rw [ite_eq_right (show a.val ≠ b.val from fun e => h (Subtype.ext e)),ite_eq_right h]

def weightedSum (hn : n ≤ 3) (f : Orb) : Orb :=
  ∑ a : Idx n, ⟪basisOrb n a,f⟫_ℂ • weighted hn a

private theorem weightedSum_ae (hn : n ≤ 3) {f : Orb} (hf : pN n f = f) :
    ∀ᵐ x, weightedSum hn f x = ‖x‖ • f x := by
  have he := Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : Idx n => ⟪basisOrb n a,f⟫_ℂ • basisOrb n a)
  rw [← pN_eq,hf] at he
  filter_upwards [he, Lp.coeFn_fun_finsetSum Finset.univ
      (fun a : Idx n => ⟪basisOrb n a,f⟫_ℂ • weighted hn a),
    ae_all_iff.mpr fun a : Idx n => Lp.coeFn_smul ⟪basisOrb n a,f⟫_ℂ (basisOrb n a),
    ae_all_iff.mpr fun a : Idx n => Lp.coeFn_smul ⟪basisOrb n a,f⟫_ℂ (weighted hn a),
    ae_all_iff.mpr (weighted_ae hn)] with x he' hw hb ha hx
  rw [weightedSum,hw,he',Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ha,hb,Pi.smul_apply,Pi.smul_apply,hx,smul_comm]

theorem shell_wt (hn : n ≤ 3) {f : Orb} (hf : pN n f = f) : wt f :=
  (Lp.memLp (weightedSum hn f)).ae_eq (weightedSum_ae hn hf)

theorem angular_diag (hn : n ≤ 3) {f : Orb} (hf : pN n f = f) :
    rSq f = ∑ a : Idx n, rOrb n a.val.1 * ‖⟪basisOrb n a,f⟫_ℂ‖^2 := by
  have he : rSq f = ‖weightedSum hn f‖^2 := by
    rw [lp_norm_sq,rSq]
    apply integral_congr_ae
    filter_upwards [weightedSum_ae hn hf] with x hx
    rw [hx,norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)]
  rw [he]
  apply Complex.ofReal_injective
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (weightedSum hn f)
  rw [Complex.ofReal_pow,← show ⟪weightedSum hn f,weightedSum hn f⟫_ℂ =
    (‖weightedSum hn f‖:ℂ)^2 from h,weightedSum,sum_inner,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [inner_smul_left,inner_sum,inner_smul_right,weighted_inner,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]

def sOrb (n : ℕ) (hn : 0 < n) := basisOrb n (sIdx n hn)
def tail (n : ℕ) (hn : 0 < n) (f : Orb) := f - ⟪sOrb n hn,f⟫_ℂ • sOrb n hn

theorem tail_sq (hn : 0 < n) (f : Orb) :
    ‖tail n hn f‖^2 = ‖f‖^2 - ‖⟪sOrb n hn,f⟫_ℂ‖^2 := by
  rw [tail,norm_sub_sq (𝕜 := ℂ),inner_re_symm,inner_smul_left,Complex.conj_mul',
    ← Complex.ofReal_pow,norm_smul,mul_pow,sOrb,basis_norm]
  simp only [RCLike.re_to_complex,Complex.ofReal_re]
  ring

theorem angular_bound (hn : 0 < n) (hn' : n ≤ 3) {f : Orb} (hf : pN n f = f) :
    rSq f + 3*‖tail n hn f‖^2 ≤ rOrb n 0 * ‖f‖^2 := by
  have he : ‖f‖^2 = ∑ a : Idx n, ‖⟪basisOrb n a,f⟫_ℂ‖^2 := by
    rw [← pN_sq,hf]
  have hu : ‖⟪sOrb n hn,f⟫_ℂ‖^2 = ∑ a : Idx n,
      if a = sIdx n hn then ‖⟪basisOrb n a,f⟫_ℂ‖^2 else 0 := by simp [sOrb]
  rw [angular_diag hn' hf,tail_sq,hu,he,← Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · subst a
    simp [sIdx,sLab]
  have hd := deg a
  have h0 : 1 ≤ a.val.1 := Nat.one_le_iff_ne_zero.mpr fun h0 => h (s_unique hn a h0)
  have h1 : rOrb n a.val.1 + 3 ≤ rOrb n 0 := by
    rw [radial_second n _ hn hn' hd,radial_second n _ hn hn' hn]
    have h2 : 2 ≤ n := by omega
    have hm : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith [show (2:ℝ) ≤ n by exact_mod_cast h2]
    have hl : (2:ℝ) ≤ (a.val.1:ℝ)*((a.val.1:ℝ)+1) := by
      nlinarith [show (1:ℝ) ≤ a.val.1 by exact_mod_cast h0]
    push_cast
    nlinarith [mul_le_mul hm hl (by norm_num) (by positivity)]
  rw [sub_zero,← add_mul]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end HeShell
open HeShell

theorem shell_moment (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 3) (u : Orb) (hu : pN n u = u) :
    rSq u ≤ rOrb n 0 * ‖u‖^2 :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))).trans
    (angular_bound (by omega) hn' hu)

namespace HeShell

open HydrogenAngular MvPolynomial

theorem neg_mp : MeasurePreserving (fun x : Space => -x) := Measure.measurePreserving_neg _

theorem basis_parity {n : ℕ} (a : Idx n) :
    ∀ᵐ x, basisOrb n a (-x) = (-1:ℂ)^a.val.1 * basisOrb n a x := by
  have hp (x : Space) : wave a.val (-x) = (-1:ℂ)^a.val.1 * wave a.val x := by
    have hd := (solid_spec a.val).1
    simp only [wave,HydrogenAngular.value,eval_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have he : m.degree = a.val.1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hd (mem_support_iff.mp hm)
    have hh (i : Fin 3) : ((-x) i : ℂ) = (-1:ℂ) * x i := by simp
    simp only [hh,
      mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [← he,Finsupp.degree_apply]
    ring
  filter_upwards [basis_ae a,neg_mp.quasiMeasurePreserving.ae (basis_ae a)] with x hx hy
  rw [hx,hy]
  simp only [scaledHydrogenOrbital,hydrogenOrbital,HydrogenAngular.orbital,smul_neg,norm_neg,hp,Complex.real_smul]
  ring

theorem e_even : ∀ᵐ x, e0 (-x) = e0 x := by
  have he : (e0 : Space → ℂ) =ᵐ[volume] he1sOrbital := he1sOrbital_mem.coeFn_toLp
  filter_upwards [he,neg_mp.quasiMeasurePreserving.ae he] with x hx hy
  rw [hx,hy,he1sOrbital,he1sOrbital,norm_neg]

theorem s_even {n : ℕ} (hn : 0 < n) : ∀ᵐ x, sOrb n hn (-x) = sOrb n hn x := by
  simpa only [sOrb,sIdx,sLab,pow_zero,one_mul] using basis_parity (sIdx n hn)

theorem e_wt : wt e0 := by
  apply shell_wt (by decide : 1 ≤ 3)
  rw [pN_one,he_inner_one e_norm,one_smul]

theorem e_rSq : rSq e0 = 3/4 := by
  have he : pN 1 e0 = e0 := by rw [pN_one,he_inner_one e_norm,one_smul]
  have h := pN_sq 1 e0
  rw [he,e_norm,one_univ,Finset.sum_singleton] at h
  rw [angular_diag (by decide : 1 ≤ 3) he,one_univ,Finset.sum_singleton,← h,
    radial_second 1 _ (by decide) (by decide) (deg _)]
  norm_num [sLab,sIdx]

theorem s_fixed {n : ℕ} (hn : 0 < n) : pN n (sOrb n hn) = sOrb n hn := by
  simp [sOrb,pN_eq,basis_same,ite_smul]

theorem tail_fixed {n : ℕ} (hn : 0 < n) {f : Orb} (hf : pN n f = f) :
    pN n (tail n hn f) = tail n hn f := by rw [tail,map_sub,map_smul,hf,s_fixed]

theorem tail_perp {n : ℕ} (hn : 0 < n) (f : Orb) :
    ⟪sOrb n hn,tail n hn f⟫_ℂ = 0 := by
  rw [tail,inner_sub_right,inner_smul_right,sOrb,he_inner_one (basis_norm _),mul_one,sub_self]

theorem odd_two {f : Orb} (hf : pN 2 f = f) (ho : ⟪sOrb 2 (by decide),f⟫_ℂ = 0) :
    ∀ᵐ x, f (-x) = -f x := by
  let c (a : Idx 2) := ⟪basisOrb 2 a,f⟫_ℂ
  have he : ∀ᵐ x, f x = ∑ a : Idx 2, c a * basisOrb 2 a x := by
    have h := Lp.coeFn_fun_finsetSum Finset.univ (fun a : Idx 2 => c a • basisOrb 2 a)
    rw [show (∑ a : Idx 2, c a • basisOrb 2 a) = f from (pN_eq 2 f).symm.trans hf] at h
    filter_upwards [h,ae_all_iff.mpr fun a : Idx 2 =>
      Lp.coeFn_smul (c a) (basisOrb 2 a)] with x hx ha
    rw [hx]
    exact Finset.sum_congr rfl fun a _ => ha a
  filter_upwards [he,neg_mp.quasiMeasurePreserving.ae he,
    ae_all_iff.mpr (basis_parity (n := 2))] with x hx hy hp
  rw [hx,hy,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.val.1 = 0
  · have hc : c a = 0 := by rw [s_unique (by decide) a h]; exact ho
    simp [hc]
  have hd := deg a
  rw [hp,show a.val.1 = 1 by omega,pow_one,neg_one_mul,mul_neg]

end HeShell

end
end AtomicIonization.Unconditional
