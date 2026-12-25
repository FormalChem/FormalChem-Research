module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Rotation
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ContractCost
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

namespace HeNewton
open Universal

def potential (φ : Wave) (x : Space) := ∫ p : P, ‖waveFn φ p‖^2 * (1 / ‖x-p.1‖)

theorem radial {φ : Wave} (h : RotationInvariant φ) {x y : Space} (he : ‖x‖ = ‖y‖) :
    potential φ x = potential φ y := by
  let O := (ℝ ∙ (x-y))ᗮ.reflection
  have ho : O x = y := Submodule.reflection_sub he
  have mp : MeasurePreserving (Prod.map O O) (volume : Measure P) volume :=
    O.measurePreserving.prod O.measurePreserving
  unfold potential
  conv_rhs => rw [← mp.integral_comp
    (O.toHomeomorph.prodCongr O.toHomeomorph).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [h O] with p hp
  simp only [waveFn,Prod.map_fst,Prod.map_snd,hp,← ho,← map_sub,O.norm_map]

theorem shell {φ : Wave} (hm : MemLp (waveFn φ) 2) (h : RotationInvariant φ)
    {x : Space} (hx : x ≠ 0) : potential φ x ≤ waveMass φ / ‖x‖ ∧
    Integrable (fun p : P => ‖waveFn φ p‖^2 * (1 / ‖x-p.1‖)) := by
  let μ := hpsSphere 0 ‖x‖
  let F (p : P × Space) := ‖waveFn φ p.1‖^2 * (1 / ‖p.2-p.1.1‖)
  have hr := norm_pos_iff.mpr hx
  have hb (p : P) : ∫ y, F (p,y) ∂μ = ‖waveFn φ p‖^2 * (1 / max ‖x‖ ‖p.1‖) := by
    dsimp only [F, μ]
    rw [integral_const_mul,hpsSphere_newton _ _ hr,sub_zero]
  have hi : Integrable F (volume.prod μ) := by
    have ha : AEStronglyMeasurable F (volume.prod μ) := by
      exact (hm.norm.integrable_sq.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (show Measurable (fun p : P × Space => 1 / ‖p.2-p.1.1‖) by fun_prop).aestronglyMeasurable
    refine (integrable_prod_iff ha).mpr ⟨ae_of_all _ fun p =>
      (hpsSphere_potential_integrable 0 p.1 hr).const_mul (‖waveFn φ p‖^2), ?_⟩
    have hn (p : P) (y : Space) : ‖F (p,y)‖ = F (p,y) :=
      Real.norm_of_nonneg (by unfold F; positivity)
    simp_rw [hn,hb]
    refine (hm.norm.integrable_sq.mul_const (1/‖x‖)).mono_nonneg
      (hm.norm.integrable_sq.aestronglyMeasurable.mul
        (show Measurable (fun p : P => 1 / max ‖x‖ ‖p.1‖) by fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun p => ?_)
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr (le_max_left _ _)) (sq_nonneg _)
  have hy : ∀ᵐ y ∂μ, ‖y‖ = ‖x‖ := by
    unfold μ hpsSphere
    rw [ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_norm measurable_const)]
    filter_upwards [sphereLaw_unit] with y hy
    simp [norm_smul,hy]
  constructor
  · have he : (∫ y, ∫ p, F (p,y) ∂volume ∂μ) = potential φ x := by
      refine (integral_congr_ae (g := fun _ => potential φ x)
        (hy.mono fun _ hn => radial h hn)).trans ?_
      simp [μ]
    rw [← he,← integral_prod_symm _ hi, integral_prod _ hi,waveMass,← integral_div]
    refine integral_mono hi.integral_prod_left (hm.norm.integrable_sq.div_const _) fun p => ?_
    rw [hb,show ‖waveFn φ p‖^2 / ‖x‖ = ‖waveFn φ p‖^2 * (1/‖x‖) by ring]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr (le_max_left _ _)) (sq_nonneg _)
  obtain ⟨y,hny,hiy⟩ := (hy.and hi.prod_left_ae).exists
  let O := (ℝ ∙ (x-y))ᗮ.reflection
  have ho : O x = y := Submodule.reflection_sub hny.symm
  have mp : MeasurePreserving (Prod.map O O) (volume : Measure P) volume :=
    O.measurePreserving.prod O.measurePreserving
  refine (mp.integrable_comp_of_integrable hiy).congr ?_
  filter_upwards [h O] with p hp
  simp only [Function.comp_apply,F,waveFn,Prod.map_fst,Prod.map_snd,hp,← ho,← map_sub,O.norm_map]

def join : Space × P ≃ᵐ Configuration 3 :=
  ((MeasurableEquiv.refl Space).prodCongr pairJoin.toHomeomorph.toMeasurableEquiv).trans
    triJoin.toHomeomorph.toMeasurableEquiv

theorem join_mp : MeasurePreserving join :=
  triJoin_mp.comp ((MeasurePreserving.id _).prod pairJoin_mp)

theorem direct {φ : Wave} (hm : MemLp (waveFn φ) 2) (h : RotationInvariant φ) (f : OrbH) :
    Integrable (fun x => ‖Lχ φ (v1 f) x‖^2 / dxy x) ∧
    Dcost φ (v1 f) ≤ waveMass φ * nuc1 (v1 f) := by
  let F (p : Space × P) := ‖v1 f p.1‖^2 * (‖waveFn φ p.2‖^2 * (1/‖p.1-p.2.1‖))
  have he : ((fun x => ‖Lχ φ (v1 f) x‖^2 / dxy x) ∘ join) =ᵐ[volume] F := by
    filter_upwards [join_mp.quasiMeasurePreserving.ae (Lχ_ae hm (v1 f))] with p hp
    rw [Function.comp_apply,hp,norm_mul,mul_pow]
    change ‖v1 f p.1‖^2 * ‖waveFn φ p.2‖^2 / ‖p.1-p.2.1‖ = _
    unfold F
    ring
  have hc : Integrable (fun x => ‖v1 f x‖^2 / ‖x‖) :=
    linear_coulomb_integrable (ContinuousLinearMap.id ℝ Space) spaceDirections (fun _ => rfl)
      (Lp.memLp (v1 f)) (fun a => Lp.memLp (f.val (some a))) ((mem_weakGraph _ _).mp f.property)
  have hb : ∀ᵐ x, (∫ p, F (x,p)) ≤ waveMass φ * (‖v1 f x‖^2 / ‖x‖) := by
    filter_upwards [volume.ae_ne 0] with x hx
    dsimp only [F]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (shell hm h hx).1 (sq_nonneg _)).trans_eq (by ring)
  have hi : Integrable F (volume.prod volume) := by
    have ha : AEStronglyMeasurable F (volume.prod volume) := by
      have hmeas : Measurable (fun x => ‖Lχ φ (v1 f) x‖^2 / dxy x) := by
        have hl := (Lp.stronglyMeasurable (Lχ φ (v1 f))).measurable
        unfold dxy
        fun_prop
      exact (hmeas.aestronglyMeasurable.comp_quasiMeasurePreserving
        join_mp.quasiMeasurePreserving).congr he
    refine (integrable_prod_iff ha).mpr ⟨?_,?_⟩
    · filter_upwards [volume.ae_ne 0] with x hx
      exact (shell hm h hx).2.const_mul (‖v1 f x‖^2)
    have hn (x p) : ‖F (x,p)‖ = F (x,p) := Real.norm_of_nonneg (by unfold F; positivity)
    simp_rw [hn]
    exact (hc.const_mul _).mono_nonneg ha.integral_prod_right'
      (ae_of_all _ fun _ => integral_nonneg fun _ => by unfold F; positivity) hb
  refine ⟨(join_mp.integrable_comp_emb join.measurableEmbedding).mp (hi.congr he.symm),?_⟩
  have he' : (fun p => ‖Lχ φ (v1 f) (join p)‖^2 / dxy (join p)) =ᵐ[volume] F := he
  rw [Dcost,← join_mp.integral_comp',integral_congr_ae he',Measure.volume_eq_prod,
    integral_prod _ hi,nuc1,← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left (hc.const_mul _) hb

end HeNewton

theorem residual_direct (φ : Wave) (h : Good φ) (f : OrbH) :
    Dcost (residualZ 2 φ) (v1 f) ≤ heProjectedOccupancy φ * nuc1 (v1 f) := by
  obtain ⟨u,hu⟩ := h.1.coreBound
  rw [← he_residual_mass hu]
  exact (HeNewton.direct (residualZ_mem 2 h.1.mem) (ground_rotation φ h.1).residual f).2

end
end AtomicIonization.Unconditional
