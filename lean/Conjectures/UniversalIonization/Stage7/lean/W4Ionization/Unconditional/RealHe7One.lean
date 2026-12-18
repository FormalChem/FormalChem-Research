import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeGroundMoments
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeAngularWeight
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealMollifier
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIntegrals
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.TensorLp

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

abbrev Orb := Lp ℂ 2 (volume : Measure Space)
abbrev OrbH := weakGraph spaceDirections
abbrev PairL := HeSpatial.L
abbrev TriL := Lp ℂ 2 (volume : Measure (Configuration 3))
abbrev TriH := weakGraph (sectorDirections 3)
abbrev v1 (f : OrbH) : Orb := f.val none
abbrev v3 (u : TriH) : TriL := u.val none
abbrev e0 : Orb := he1sOrbital_mem.toLp he1sOrbital

def gradSq (f : OrbH) : ℝ := ∑ i, ‖f.val (some i)‖ ^ 2
def wt (f : Orb) : Prop := MemLp (fun x => ‖x‖ • f x) 2 volume
def rSq (f : Orb) : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
def nuc1 (f : Orb) : ℝ := ∫ x, ‖f x‖ ^ 2 / ‖x‖
def h1Z (Z : ℝ) (f : OrbH) : ℝ := gradSq f / 2 - Z * nuc1 (v1 f)
def orbRoot : OrbH →L[ℂ] Orb :=
  rootCoulombMap spaceDirections (ContinuousLinearMap.id ℝ Space) id (fun _ => rfl)
def hPairZ (Z : ℝ) (u f : OrbH) : ℂ :=
  (∑ i, ⟪u.val (some i), f.val (some i)⟫_ℂ) / 2 - Z * ⟪orbRoot u, orbRoot f⟫_ℂ

theorem orbRoot_sq (f : OrbH) : ‖orbRoot f‖ ^ 2 = nuc1 (v1 f) :=
  rootCoulombLp_norm_sq spaceDirections (ContinuousLinearMap.id ℝ Space) id (fun _ => rfl) f

theorem hPairZ_self (Z : ℝ) (f : OrbH) : hPairZ Z f f = (h1Z Z f : ℂ) := by
  unfold hPairZ h1Z gradSq
  rw [← orbRoot_sq]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  rfl

theorem continuous_gradSq : Continuous gradSq := by
  unfold gradSq
  exact continuous_finsetSum _ fun i _ =>
    (((PiLp.continuous_apply 2 (fun _ : Option (Fin 3) => Orb) (some i)).comp
      continuous_subtype_val).norm.pow 2)

theorem continuous_h1Z (Z : ℝ) : Continuous (h1Z Z) := by
  simp only [show h1Z Z = fun f => gradSq f / 2 - Z * ‖orbRoot f‖ ^ 2 by
    funext f; rw [orbRoot_sq]; rfl]
  exact (continuous_gradSq.div_const _).sub (continuous_const.mul (orbRoot.continuous.norm.pow 2))

def hydFn (Z : ℝ) (x : Space) : ℂ :=
  ((Real.sqrt (Z ^ 3 / Real.pi) * Real.exp (-Z * ‖x‖) : ℝ) : ℂ)

theorem hydFn_sq {Z : ℝ} (hZ : 0 < Z) (x : Space) :
    ‖hydFn Z x‖ ^ 2 = Z ^ 3 / Real.pi * Real.exp (-(2*Z) * ‖x‖) := by
  rw [hydFn, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
  congr 2
  ring

theorem hydFn_mass {Z : ℝ} (hZ : 0 < Z) : (∫ x, ‖hydFn Z x‖ ^ 2) = 1 := by
  simp_rw [hydFn_sq hZ, integral_const_mul]
  have h := space_moment 0 (show 0 < 2*Z by positivity)
  norm_num [Nat.factorial, neg_mul] at h ⊢
  rw [h]
  field_simp
  ring

theorem hydFn_mem {Z : ℝ} (hZ : 0 < Z) : MemLp (hydFn Z) 2 :=
  (memLp_two_iff_integrable_sq_norm (show Continuous (hydFn Z) by
    unfold hydFn; fun_prop).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero ((hydFn_mass hZ).trans_ne one_ne_zero))

def hyd1s (Z : ℝ) : Orb :=
  if h : 0 < Z then (hydFn_mem h).toLp _ else 0

theorem hyd1s_ae {Z : ℝ} (hZ : 0 < Z) : (hyd1s Z : Space → ℂ) =ᵐ[volume] hydFn Z := by
  rw [hyd1s, dite_eq_left hZ]
  exact (hydFn_mem hZ).coeFn_toLp

theorem hyd1s_norm_sq {Z : ℝ} (hZ : 0 < Z) : ‖hyd1s Z‖ ^ 2 = 1 := by
  rw [hyd1s, dite_eq_left hZ, OAI.Coulomb.norm_toLp_sq_complex, hydFn_mass hZ]

theorem hyd1s_two : hyd1s 2 = e0 := by
  apply Lp.ext
  filter_upwards [hyd1s_ae (by norm_num : (0 : ℝ) < 2), he1sOrbital_mem.coeFn_toLp] with x hx hy
  exact hx.trans ((by norm_num [hydFn, he1sOrbital] : hydFn 2 x = he1sOrbital x).trans hy.symm)

theorem hydPair_mem (Z : ℝ) :
    MemLp (fun X : HeSpatial.X => hyd1s Z (X 0) * hyd1s Z (X 1)) 2 :=
  (OAI.Coulomb.tensorPair_memLp (Lp.memLp (hyd1s Z)) (Lp.memLp (hyd1s Z))).comp_measurePreserving
    (volume_preserving_finTwoArrow Space)

def hyd1sPair (Z : ℝ) : HeSpatial.L := (hydPair_mem Z).toLp _

theorem hyd1sPair_ae (Z : ℝ) : (hyd1sPair Z : HeSpatial.X → ℂ) =ᵐ[volume]
    fun X => hyd1s Z (X 0) * hyd1s Z (X 1) := (hydPair_mem Z).coeFn_toLp

def perpZ (Z : ℝ) (f : Orb) : Prop := ⟪hyd1s Z, f⟫_ℂ = 0

def Q₀Z (Z : ℝ) : Orb →L[ℂ] Orb :=
  ContinuousLinearMap.id ℂ Orb - (innerSL ℂ (hyd1s Z)).smulRight (hyd1s Z)

theorem Q₀Z_apply (Z : ℝ) (f : Orb) : Q₀Z Z f = f - ⟪hyd1s Z, f⟫_ℂ • hyd1s Z := rfl

theorem Q₀Z_perp {Z : ℝ} (hZ : 0 < Z) (f : Orb) : perpZ Z (Q₀Z Z f) := by
  rw [perpZ, Q₀Z_apply, inner_sub_right, inner_smul_right, he_inner_one (hyd1s_norm_sq hZ),
    mul_one, sub_self]

theorem Q₀Z_sq {Z : ℝ} (hZ : 0 < Z) (f : Orb) :
    ‖Q₀Z Z f‖ ^ 2 = ‖f‖ ^ 2 - ‖⟪hyd1s Z, f⟫_ℂ‖ ^ 2 := by
  rw [Q₀Z_apply, norm_sub_sq (𝕜 := ℂ), inner_re_symm, inner_smul_left,
    Complex.conj_mul', ← Complex.ofReal_pow, norm_smul, mul_pow, hyd1s_norm_sq hZ]
  change ‖f‖ ^ 2 - 2 * ‖⟪hyd1s Z, f⟫_ℂ‖ ^ 2 + ‖⟪hyd1s Z, f⟫_ℂ‖ ^ 2 * 1 = _
  ring

theorem Q₀Z_le {Z : ℝ} (hZ : 0 < Z) (f : Orb) : ‖Q₀Z Z f‖ ≤ ‖f‖ := by
  nlinarith [Q₀Z_sq hZ f, sq_nonneg ‖⟪hyd1s Z, f⟫_ℂ‖, norm_nonneg f]

theorem Q₀Z_selfAdjoint (Z : ℝ) (f g : Orb) :
    ⟪Q₀Z Z f, g⟫_ℂ = ⟪f, Q₀Z Z g⟫_ℂ := by
  rw [Q₀Z_apply, Q₀Z_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

def CoreBound (Z : ℕ) (u : HeSpatial.H1) (φ : HeSpatial.Wave) : Prop :=
  ‖HeSpatial.val u‖ ^ 2 = 1 ∧ HeSpatial.exchange u = u ∧
    WeakEigen (Z : ℝ) (E Z 2) (HeSpatial.lift u) ∧ HeSpatial.Represents u φ

noncomputable def pairMass (Z : ℕ) (φ : HeSpatial.Wave) : ℝ :=
  ‖∫ X, star (hyd1sPair (Z : ℝ) X) * HeSpatial.amp φ X‖ ^ 2

theorem IsHeGroundSpatialSinglet.coreBound {φ : HeSpatial.Wave} (h : IsHeGroundSpatialSinglet φ) :
    ∃ u, CoreBound 2 u φ := by
  obtain ⟨hs,u,hr,hg⟩ := he_ground_spatial_iff.mp h
  refine ⟨u,hg.1,HeSpatial.rep_exchange hr hs,?_,hr⟩
  rw [Nat.cast_ofNat]
  exact hg.2

/-- Assemble weak derivatives with their representatives. -/
def graphOf {A I : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [MeasureSpace A] [BorelSpace A] [IsLocallyFiniteMeasure (volume : Measure A)] [FiniteDimensional ℝ A] [Fintype I]
    (d : I → A) {f : A → ℂ} {g : I → A → ℂ} (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2)
    (h : ∀ i, IsWeakDerivative (d i) f (g i)) : weakGraph d := by
  let F : WeakGraphAmbient A I := WithLp.toLp 2 fun j =>
    match j with
    | none => hf.toLp _
    | some i => (hg i).toLp _
  exact ⟨F, (mem_weakGraph d F).mpr fun i =>
    (h i).congr_ae hf.coeFn_toLp.symm (hg i).coeFn_toLp.symm⟩

namespace OrbApprox

abbrev one := ContinuousLinearEquiv.funUnique (Fin 1) ℝ Space
theorem mp : MeasurePreserving one := volume_preserving_funUnique (Fin 1) Space
theorem mp' : MeasurePreserving one.symm := (volume_preserving_funUnique (Fin 1) Space).symm
theorem dir (i : Fin 1) (a : Fin 3) : one (direction i a) = spaceDirections a := by
  change direction i a 0 = _
  rw [Subsingleton.elim i 0]
  simp [direction, spaceDirections]

def state (f : OrbH) : FormVector 1 where
  value _ := v1 f ∘ one
  gradient _ _ a := f.val (some a) ∘ one

theorem sob (f : OrbH) : SobolevFermion (state f) := by
  refine ⟨fun _ => (Lp.memLp _).comp_measurePreserving mp,
    fun _ _ _ => (Lp.memLp _).comp_measurePreserving mp,
    fun _ i a => ((mem_weakGraph _ _).mp f.property a).pullback one mp (dir i a), ?_⟩
  intro π s
  rw [Subsingleton.elim π 1]
  filter_upwards with x
  simp

variable {ψ : FormVector 1}

def readOrb (h : SobolevFermion ψ) : OrbH :=
  graphOf spaceDirections
    ((h.1 0).comp_measurePreserving mp')
    (fun a => (h.2.1 0 0 a).comp_measurePreserving mp')
    (fun a => (h.2.2.1 0 0 a).pullback one.symm mp' (by rw [← dir 0, one.symm_apply_apply]))

theorem read_state (f : OrbH) : readOrb (sob f) = f := by
  apply weakGraphValue_injective spaceDirections
  apply Lp.ext
  exact (((sob f).1 0).comp_measurePreserving mp').coeFn_toLp.trans
    (Eventually.of_forall fun x => congrArg (fun t => v1 f t) (one.apply_symm_apply x))

theorem read_tendsto {ψn : ℕ → FormVector 1} (h : SobolevFermion ψ)
    (hn : ∀ n, SobolevFermion (ψn n)) (ht : StrongH1 ψn ψ) :
    Tendsto (fun n => readOrb (hn n)) atTop (𝓝 (readOrb h)) := by
  have aux {v : ℕ → Configuration 1 → ℂ} {f : Configuration 1 → ℂ}
      (hv : ∀ n, MemLp (v n) 2) (hf : MemLp f 2) (ha : StrongL2 v f) :
      Tendsto (fun n => ((hv n).comp_measurePreserving mp').toLp _) atTop
        (𝓝 ((hf.comp_measurePreserving mp').toLp _)) := by
    have hb : StrongL2 (fun n => v n ∘ one.symm) (f ∘ one.symm) := by
      refine ha.congr' (Eventually.of_forall fun n => ?_)
      exact (mp'.integral_comp one.symm.toHomeomorph.measurableEmbedding
        (fun x => ‖v n x - f x‖ ^ 2)).symm
    exact hb.toLp_tendsto _ _
  apply tendsto_subtype_rng.mpr
  have hh := (PiLp.continuous_toLp 2 (fun _ : Option (Fin 3) => Orb)).tendsto
    (readOrb h).val.ofLp
  refine hh.comp (f := fun n => (readOrb (hn n)).val.ofLp) ?_
  apply tendsto_pi_nhds.mpr
  rintro (_ | a)
  · exact aux (fun n => (hn n).1 0) (h.1 0) (ht.1 0)
  · exact aux (fun n => (hn n).2.1 0 0 a) (h.2.1 0 0 a) (ht.2 0 0 a)

theorem trunc_strong (h : SobolevFermion ψ) : StrongH1 (fun n => truncateForm n ψ) ψ := by
  constructor
  · intro s
    exact strongL2_of_ae_contraction (h.1 s) (fun n => ⟨(h.truncate n).1 s,
      integral_mono ((h.truncate n).1 s).norm.integrable_sq (h.1 s).norm.integrable_sq
        (truncateForm_value_sq_le n ψ s)⟩)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr'
        ((truncateForm_eventually_identity ψ s x).mono fun _ hk => hk.1.symm))
  intro s i a
  let d := ψ.gradient s i a
  let g := fun n => (truncateForm n ψ).gradient s i a
  have hm : MemLp d 2 := h.2.1 s i a
  have hm' (n) : MemLp (g n) 2 := (h.truncate n).2.1 s i a
  change Tendsto (fun n => ∫ x, ‖g n x - d x‖ ^ 2) atTop (𝓝 0)
  rw [← integral_zero (μ := (volume : Measure (Configuration 1))) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence
    (fun x => 6*‖d x‖^2 + 4*(Real.pi*smoothTransitionBound)^2*‖ψ.value s x‖^2)
  · exact fun n => ((hm' n).sub hm).norm.integrable_sq.aestronglyMeasurable
  · exact (hm.norm.integrable_sq.const_mul _).add ((h.1 s).norm.integrable_sq.const_mul _)
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖g n x‖^2 ≤ 2*‖d x‖^2 + 2*(Real.pi*smoothTransitionBound)^2*‖ψ.value s x‖^2 :=
      truncateForm_gradient_sq_le n ψ s x i a
    nlinarith only [hh, sq_nonneg ‖g n x + d x‖, parallelogram_law_with_norm ℂ (g n x) (d x)]
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [truncateForm_eventually_identity ψ s x] with n hn
    simp [g, d, hn.2 i a]

def tests : Set OrbH := {u | ∃ g : Space → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
  (v1 u : Space → ℂ) =ᵐ[volume] g}

theorem compact (h : SobolevFermion ψ) {R : ℝ} (hc : SupportedInBox ψ R) :
    readOrb h ∈ closure tests := by
  have hv n := mollifyFermion_sobolev n h hc
  refine mem_closure_iff_seq_limit.mpr ⟨_, fun n => ?_,
    read_tendsto h hv (mollifyFermion_strongH1 h)⟩
  exact ⟨_, (mollifyFermion_smooth n h 0).comp one.symm.contDiff,
    (mollifyFermion_compact n hc 0).comp_homeomorph one.symm.toHomeomorph,
    (((hv n).1 0).comp_measurePreserving mp').coeFn_toLp⟩

end OrbApprox

open OrbApprox in
theorem orb_smooth_dense (f : OrbH) : ∃ u : ℕ → OrbH, Tendsto u atTop (𝓝 f) ∧
    ∀ n, ∃ g : Space → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (v1 (u n) : Space → ℂ) =ᵐ[volume] g := by
  have ht := read_tendsto (sob f) (sob f).truncate (trunc_strong (sob f))
  rw [read_state] at ht
  have hf : f ∈ closure tests := by
    refine isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
      compact ((sob f).truncate n) (R := 2 * truncationRadius n) ?_)
    intro s
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := hx
    exact truncateForm_support n (state f) s x i hi.le
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp hf
  exact ⟨u,h,hu⟩

end
end W4Ionization.Unconditional
