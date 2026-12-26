module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open AtomicIonization.Universal AtomicIonization.Unconditional MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace AtomicIonization.Unconditional.SublinearCoulomb
set_option maxHeartbeats 2500000

theorem laplace {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (1/2-1 : ℝ) * Real.exp (-(r^2*t))) /
      Real.sqrt Real.pi = 1/r := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
      Real.Gamma_one_half_eq, mul_div_cancel_right₀ _ (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hr.le]

theorem gaussian (x y : Position) {s : ℝ} (hs : 0 < s) :
    Real.exp (-s * ‖x-y‖^2) =
      (4*s/Real.pi)^((3:ℝ)/2) * ∫ z : Position,
        Real.exp (-(2*s) * ‖x-z‖^2) * Real.exp (-(2*s) * ‖y-z‖^2) := by
  let c := (1/2:ℝ) • (x+y)
  have point (z : Position) :
      Real.exp (-(2*s) * ‖x-z‖^2) * Real.exp (-(2*s) * ‖y-z‖^2) =
      Real.exp (-s * ‖x-y‖^2) * Real.exp (-(4*s)*‖z-c‖^2) := by
    have hh := parallelogram_law_with_norm ℝ (x-z) (y-z)
    rw [show x-z+(y-z) = (-2:ℝ) • (z-c) by unfold c; module,
        show x-z-(y-z) = x-y by abel, norm_smul, Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num)] at hh
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination s * hh
  simp_rw [point]
  rw [integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun z : Position => Real.exp (-(4*s)*‖z‖^2)) c,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [Position,finrank_euclideanSpace, Fintype.card_fin,Nat.cast_ofNat]
  rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
    show 4*s/Real.pi*(Real.pi/(4*s)) = 1 by field_simp, Real.one_rpow, mul_one]

def cross (μ ν : Measure Position) := ∫ p : Position × Position, 1/‖p.1-p.2‖ ∂μ.prod ν
def D (μ ν : Measure Position) := (cross μ μ + cross ν ν - 2*cross μ ν)/2
def finite (μ ν : Measure Position) : Prop :=
  let ρ := μ + ν
  (∀ᵐ p : Position × Position ∂ρ.prod ρ, p.1 ≠ p.2) ∧
    Integrable (fun p : Position × Position => 1/‖p.1-p.2‖) (ρ.prod ρ)
def Positive : Prop := ∀ (μ ν : Measure Position) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
  finite μ ν → 0 ≤ D μ ν

abbrev Param := ℝ × Position
def τ := (volume.restrict (Set.Ioi (0:ℝ))).prod (volume : Measure Position)
instance : SFinite τ := by unfold τ; infer_instance
def weight (t : ℝ) := |t| ^ (1/2-1 : ℝ) / Real.sqrt Real.pi * (4*|t|/Real.pi)^((3:ℝ)/2)
def blob (q : Param) (x : Position) := Real.exp (-(2*q.1)*‖x-q.2‖^2)
def kern (p : Position × Position) (q : Param) := weight q.1 * (blob q p.1 * blob q p.2)
theorem kpos (p : Position × Position) (q : Param) : 0 ≤ kern p q := by
  unfold kern weight blob
  positivity
theorem nonzeroIntegrable {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hx
  exact h.ne (integral_undef hx).symm

theorem feature (p : Position × Position) (hp : p.1 ≠ p.2) :
    ∫ q, kern p q ∂τ = 1/‖p.1-p.2‖ := by
  have hr := norm_sub_pos_iff.mpr hp
  let g (s : ℝ) := s ^ (1/2-1 : ℝ) * Real.exp (-(‖p.1-p.2‖^2*s))/Real.sqrt Real.pi
  have hv : ∫ s in Set.Ioi (0:ℝ), g s = 1/‖p.1-p.2‖ := by
    unfold g
    rw [integral_div,laplace hr]
  have hs (s : ℝ) (h : 0 < s) : ∫ z, kern p (s,z) = g s := by
    unfold kern blob weight g
    simp only [abs_of_pos h]
    rw [integral_const_mul,mul_assoc,← gaussian _ _ h]
    rw [show -s * ‖p.1-p.2‖^2 = -(‖p.1-p.2‖^2*s) by ring]
    ring
  have hI : Integrable (kern p) τ := by
    unfold τ
    refine (integrable_prod_iff (by unfold kern weight blob; fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s h
      apply nonzeroIntegrable
      rw [hs s h]
      change 0 < s at h
      unfold g; positivity
    · have hg := nonzeroIntegrable (show 0 < ∫ s in Set.Ioi (0:ℝ), g s by rw [hv]; positivity)
      refine hg.congr ?_
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s h
      simp only [Real.norm_eq_abs, abs_of_nonneg (kpos _ _), hs s h]
  unfold τ at *
  rw [integral_prod _ hI,← hv]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s h using hs s h

def profile (μ : Measure Position) (q : Param) := ∫ x, blob q x ∂μ
def pairing (μ ν : Measure Position) (q : Param) := weight q.1 * (profile μ q * profile ν q)
theorem represent (μ ν : Measure Position) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hd : ∀ᵐ p : Position × Position ∂μ.prod ν, p.1 ≠ p.2)
    (hi : Integrable (fun p : Position × Position => 1/‖p.1-p.2‖) (μ.prod ν)) :
    Integrable (pairing μ ν) τ ∧ cross μ ν = ∫ q, pairing μ ν q ∂τ := by
  have hh : Integrable (Function.uncurry kern) ((μ.prod ν).prod τ) := by
    refine (integrable_prod_iff (by unfold Function.uncurry kern weight blob; fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards [hd] with p hp
      apply nonzeroIntegrable
      simp only [Function.uncurry_apply_pair,feature p hp]
      exact one_div_pos.mpr (norm_sub_pos_iff.mpr hp)
    · refine hi.congr ?_
      filter_upwards [hd] with p hp
      simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (kpos _ _),feature p hp]
  have he : pairing μ ν = fun q => ∫ p, kern p q ∂μ.prod ν := by
    funext q
    unfold kern pairing profile
    rw [integral_const_mul,integral_prod_mul]
  rw [he]
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_integral_swap hh]
  exact integral_congr_ae (hd.mono fun p hp => (feature p hp).symm)

theorem positive : Positive := by
  intro μ ν _ _ hf
  have hm : μ ≤ μ + ν := by intro s; rw [add_apply]; exact le_self_add
  have hn : ν ≤ μ + ν := by intro s; rw [add_apply]; exact le_add_self
  have get (ρ σ : Measure Position) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
      (hρ : ρ ≤ μ + ν) (hσ : σ ≤ μ + ν) :=
    represent ρ σ (ae_mono (Measure.prod_mono hρ hσ) hf.1)
      (hf.2.mono_measure (Measure.prod_mono hρ hσ))
  obtain ⟨aa,ha⟩ := get μ μ hm hm
  obtain ⟨bb,hb⟩ := get ν ν hn hn
  obtain ⟨ab,hc⟩ := get μ ν hm hn
  unfold D
  rw [ha,hb,hc,← integral_add aa bb,← integral_const_mul]
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  refine integral_mono (ab.const_mul 2) (show Integrable (fun q => pairing μ μ q + pairing ν ν q) τ from aa.add bb) ?_
  intro q
  have hw : 0 ≤ weight q.1 := by unfold weight; positivity
  unfold pairing
  linarith only [mul_nonneg hw (sq_nonneg (profile μ q-profile ν q))]

theorem signed_positive {μ ν : Measure Position} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : finite μ ν) : 0 ≤ D μ ν := positive μ ν h

end AtomicIonization.Unconditional.SublinearCoulomb
end
