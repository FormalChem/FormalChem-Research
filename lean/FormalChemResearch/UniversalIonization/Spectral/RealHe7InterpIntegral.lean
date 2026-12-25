module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InterpInput
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7InterpOutput

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

open Parity

theorem interpWeight_integral {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (fun s => interpWeight s d) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), interpWeight s d) = Real.pi/2 * d := by
  rcases hd.eq_or_lt with rfl|hd
  · simp [interpWeight]
  have he : (∫ s in Set.Ioi (0:ℝ), interpWeight s d) = Real.pi/2 * d := by
    have h := integral_comp_mul_left_Ioi (fun s => (1 + s^2)⁻¹) 0 (inv_pos.mpr hd)
    rw [mul_zero,inv_inv,smul_eq_mul,integral_Ioi_inv_one_add_sq,Real.arctan_zero,
      sub_zero,mul_comm d] at h
    refine Eq.trans ?_ h
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    unfold interpWeight
    field_simp
    ring
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),he⟩

theorem integrated_weight {α : Type} [MeasureSpace α] [SFinite (volume : Measure α)]
    (d m : α → ℝ) (hd : Measurable d) (hd' : ∀ x, 0 ≤ d x)
    (hm : AEStronglyMeasurable m) (hm' : ∀ x, 0 ≤ m x)
    (hi : Integrable (fun x => d x * m x)) :
    IntegrableOn (fun s => ∫ x, interpWeight s (d x) * m x) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), ∫ x, interpWeight s (d x) * m x) =
      Real.pi/2 * ∫ x, d x * m x := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let F (p : α × ℝ) := interpWeight p.2 (d p.1) * m p.1
  have hv (x) : ∫ s, F (x,s) ∂μ = Real.pi/2 * (d x * m x) := by
    change (∫ s in Set.Ioi (0:ℝ), interpWeight s (d x) * m x) = _
    rw [integral_mul_const,(interpWeight_integral (hd' x)).2,mul_assoc]
  have ht : Integrable F (volume.prod μ) := by
    have ha : AEStronglyMeasurable F (volume.prod μ) := by
      have ha : Measurable (fun p : α × ℝ => interpWeight p.2 (d p.1)) := by
        unfold interpWeight
        fun_prop
      exact ha.aestronglyMeasurable.mul
        (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    refine (integrable_prod_iff ha).mpr ⟨ae_of_all _ fun x =>
      ((interpWeight_integral (hd' x)).1.integrable).mul_const (m x), ?_⟩
    have hn (x s) : ‖F (x,s)‖ = F (x,s) :=
      Real.norm_of_nonneg (mul_nonneg (interpWeight_bounds _ _).1 (hm' x))
    simp_rw [hn,hv]
    exact hi.const_mul _
  refine ⟨ht.integral_prod_right,?_⟩
  change (∫ s, ∫ x, F (x,s) ∂volume ∂μ) = _
  rw [← integral_prod_symm _ ht,integral_prod _ ht]
  simp_rw [hv,integral_const_mul]

theorem interpChannel_integral {φ : Wave} (hm : MemLp (waveFn φ) 2) (hp : wtPair φ)
    {w : Orb} (hw : wt w) :
    IntegrableOn (fun s => interpChannel s φ w) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), interpChannel s φ w) = Real.pi/2 * channelMom 1 φ w := by
  have hi := channel_integrable hm hp hw 1 (by decide)
  simp only [pow_one] at hi
  have hm' : Integrable (channelDensity φ w) :=
    (Lp.memLp (Lχ φ w)).norm.integrable_sq.add (Lp.memLp (Jχ φ w)).norm.integrable_sq
  simp only [channelMom,pow_one]
  exact integrated_weight dxy (channelDensity φ w) (by unfold dxy; fun_prop)
    (fun _ => norm_nonneg _) hm'.aestronglyMeasurable
    (by intro x; unfold channelDensity; positivity) hi

theorem interp_output_integral (φ : Wave) (h : Good φ) (w : Orb) (hw : wt w) :
    IntegrableOn (fun s => interp s φ w) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), interp s φ w) = Real.pi/2 * Ucost 1 2 φ w := by
  obtain ⟨hi,he⟩ := interpChannel_integral (φ := φ) h.1.mem h.1.radius_integrable hw
  obtain ⟨hj,hf⟩ := interpChannel_integral (residualZ_mem 2 h.1.mem) (HeWeight.residual_wt h.1) hw
  obtain ⟨hk,hg⟩ := interpWeight_integral (d := 10/9) (by norm_num)
  have hb := hj.integrable.div_const 2
  have hc := hk.integrable.mul_const (Cnorm 2 φ w)
  refine ⟨(hi.integrable.add hb).add hc, ?_⟩
  unfold interp
  have hd : Integrable (fun s => interpChannel s φ w + interpChannel s (residualZ 2 φ) w / 2)
      (volume.restrict (Set.Ioi (0:ℝ))) := hi.integrable.add hb
  rw [integral_add hd hc,integral_add hi.integrable hb,
    integral_div,integral_mul_const,he,hf,hg,Ucost,Nat.cast_ofNat,pow_one]
  ring

theorem interp_input_integral (w : Orb) (hw : wt w) :
    IntegrableOn (fun s => interpIn s w) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), interpIn s w) = Real.pi/2 * (⟪w,rootB w⟫_ℂ).re := by
  have h (i : Bool) := integrated_weight (root i) (fun x => ‖part i w x‖^2)
    (root_cont i).measurable (fun x => (root_pos i x).le)
    (Lp.memLp _).norm.integrable_sq.aestronglyMeasurable (fun x => sq_nonneg _)
    ((valid_root hw).integrable i)
  refine ⟨(h false).1.integrable.add (h true).1.integrable,?_⟩
  unfold interpIn rootB
  rw [integral_add (h false).1.integrable (h true).1.integrable,
    (h false).2,(h true).2,(valid_root hw).form,mul_add]

theorem interpolation_integrals (φ : Wave) (h : Good φ) (w : Orb) (hw : wt w) :
    (∫ s in Set.Ioi (0:ℝ), interp s φ w) = Real.pi/2 * Ucost 1 2 φ w ∧
    (∫ s in Set.Ioi (0:ℝ), interpIn s w) = Real.pi/2 * (⟪w,rootB w⟫_ℂ).re :=
  ⟨(interp_output_integral φ h w hw).2,(interp_input_integral w hw).2⟩

theorem interpolation_of_square (φ : Wave) (h : Good φ)
    (hsq : ∀ v : Orb, wt v → wt (Q₀Z 2 v) ∧ Ucost 2 2 φ (Q₀Z 2 v) ≤ 2*Tφ 2 φ * B2 v)
    (w : Orb) (hw : wt w) : Ucost 1 2 φ (Q₀Z 2 w) ≤ 2*Tφ 2 φ * (⟪w,rootB w⟫_ℂ).re := by
  obtain ⟨u,hu⟩ := h.1.coreBound
  have ht : 0 ≤ 2*Tφ 2 φ := by
    have hm : 0 ≤ waveMass (residualZ (2:ℕ) φ) := integral_nonneg fun _ => sq_nonneg _
    unfold Tφ
    positivity
  have hb (s : ℝ) (hs : 0 < s) : interp s φ (Q₀Z 2 w) ≤ 2*Tφ 2 φ * interpIn s w := by
    obtain ⟨ha,hb,hc⟩ := interpolation_input w hw s hs
    obtain ⟨hq,h2⟩ := hsq _ ha
    have hk := interpolation_output φ h _ _ hq (hsq _ hb).1 s hs
    rw [← map_add,add_sub_cancel,channel_norm 2 (by decide) hu] at hk
    refine hk.trans ?_
    rw [← hc,mul_add,← mul_div_assoc]
    exact add_le_add (div_le_div_of_nonneg_right h2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Q₀Z_le (by norm_num) _) 2) ht)
  obtain ⟨hi,he⟩ := interp_output_integral φ h _ (hsq w hw).1
  obtain ⟨hj,hf⟩ := interp_input_integral w hw
  have hn := integral_mono_ae hi.integrable (hj.integrable.const_mul (2*Tφ 2 φ))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hb s hs)
  rw [he,integral_const_mul,hf,mul_left_comm] at hn
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < Real.pi/2)).mp hn

end
end AtomicIonization.Unconditional
