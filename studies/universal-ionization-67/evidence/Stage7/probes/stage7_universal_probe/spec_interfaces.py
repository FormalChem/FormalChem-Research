"""Lean --stdin interface probes. Only proved declarations use theorem syntax."""
from spec_kernel import Path, TemporaryDirectory, bench, save

HAAR = """
import Mathlib
open MeasureTheory
namespace RotationSpec
noncomputable section
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev G := unitary (V →L[ℝ] V)
local instance : ContinuousStar (V →L[ℝ] V) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).continuous⟩
local instance : CompactSpace G := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  apply u.opNorm_le_bound (by norm_num)
  intro x
  rw [one_mul]
  exact (Unitary.norm_map (⟨u,hu⟩ : G) x).le

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
#check (Measure.haar : Measure G)
#synth IsFiniteMeasure (Measure.haar : Measure G)
def law : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)
instance : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self⟩
instance : Measure.IsHaarMeasure law := by unfold law; infer_instance
#synth Measure.IsHaarMeasure law
#synth IsProbabilityMeasure law
def act (g : G) : C(V,V) := ⟨g.val, g.val.continuous⟩
theorem mp (g : G) : MeasurePreserving (act g) volume volume :=
  (Unitary.linearIsometryEquiv g).measurePreserving
theorem cont : Continuous act := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
theorem strong (f : Lp ℝ 2 (volume : Measure V)) :
    Continuous (fun g : G => Lp.compMeasurePreserving (act g) (mp g) f) :=
  continuous_const.compMeasurePreservingLp cont mp (by norm_num)
#print axioms strong
end
end RotationSpec
"""

PDE = """
import W4Ionization.Unconditional.RealAtomicStability
import W4Ionization.Unconditional.RealHPSMain
import W4Ionization.Unconditional.RealSlaterCondon
import W4Ionization.Obstructions.NonPowerWeightReduction
open W4Ionization W4Ionization.RealHamiltonian W4Ionization.Unconditional
open W4Ionization.Universal W4Ionization.Obstructions
open OAI.CoulombAtom MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 2400000
namespace ScreeningSpec
noncomputable section
attribute [local irreducible] E H energy formEnergy fermionGraph fermionGraphValue graphFormVector
def cutoff (Z : ℕ) : ℝ := Z + 180 * (Z : ℝ) ^ ((8:ℝ)/9)
def Goal : Prop :=
  ∀ Z : ℕ, 1 ≤ Z → ∀ N : ℕ, (N : ℝ) > (Z:ℝ) + 180 * (Z:ℝ)^((8:ℝ)/9) →
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N
theorem particleCap {Z N : ℕ} (hz : 1 ≤ Z) (h : HasEigenLeThreshold Z N) :
    N ≤ 2*Z := by
  by_contra! hn
  exact (real_lieb_bound Z N hz (by exact_mod_cast (show 2*Z+1 ≤ N by omega))).2 h
theorem small {Z N : ℕ} (hz : 1 ≤ Z) (hy : (Z:ℝ)^((1:ℝ)/9) ≤ 180)
    (hn : cutoff Z < N) : E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hzp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have h := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hzp.le ((8:ℝ)/9))
  rw [← Real.rpow_add hzp, show (1:ℝ)/9 + 8/9 = 1 by norm_num, Real.rpow_one] at h
  unfold cutoff at hn
  have hi : (2:ℝ)*Z < N := by linarith only [h,hn]
  have hi' : 2*Z < N := by exact_mod_cast hi
  exact real_lieb_bound Z N hz (by exact_mod_cast (show 2*Z+1 ≤ N by omega))
theorem smallNat {Z N : ℕ} (hz : 1 ≤ Z) (hZ : Z ≤ 180^9) (hn : cutoff Z < N) :
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  apply small hz _ hn
  have h := Real.rpow_le_rpow (Nat.cast_nonneg Z)
    (show (Z:ℝ) ≤ 180^9 by exact_mod_cast hZ) (show (0:ℝ) ≤ 1/9 by norm_num)
  rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 180), show (↑(9:ℕ):ℝ) * (1/9) = 1 by norm_num,
    Real.rpow_one] at h
theorem ground {Z N : ℕ} (hz : 1 ≤ Z) (hn : 1 ≤ N) (h : HasEigenLeThreshold Z N) :
    ∃ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 ∧ WeakEigen Z (E Z N) F ∧
      E Z N ≤ E Z (N-1) ∧ formEnergy Z (graphFormVector F) = E Z N ∧
      formMass (graphFormVector F) = 1 ∧ SobolevFermion (graphFormVector F) ∧
      formNuclear (graphFormVector F) ≤ 4 * (Z:ℝ)^((4:ℝ)/3) := by
  obtain ⟨F,hfn,hw,ht,he,hv,hm,hs⟩ := normalized_threshold_ground_state hz hn h
  refine ⟨F,hfn,hw,ht,he,hm,hs,?_⟩
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have hf := ground_state_virial_filling hp hn hm hv
  have hr : 0 ≤ formRepulsion (graphFormVector F) := by
    unfold formRepulsion
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_
    split
    · exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    · exact le_rfl
  have hpow : (2:ℝ)^((1:ℝ)/3) ≤ 13/10 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hh : (N:ℝ)^((1:ℝ)/3) ≤ 13/10 * (Z:ℝ)^((1:ℝ)/3) := by
    have hq := Real.rpow_le_rpow (Nat.cast_nonneg N)
      (show (N:ℝ) ≤ 2*Z by exact_mod_cast particleCap hz h) (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [Real.mul_rpow (by norm_num) hp.le] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ (8/9:ℝ)*(11449/10000)*Z^2 by positivity)
  rw [show (4:ℝ)/3 = 1/3+1 by norm_num,Real.rpow_add_one hp.ne']
  apply le_of_mul_le_mul_left _ hp
  linarith only [hr,hf,ha,show 0 ≤ (Z:ℝ)^2*(Z:ℝ)^((1:ℝ)/3) by positivity]

def MissingLargeCase : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → Z < N → N ≤ 2*Z → 180 < (Z:ℝ)^((1:ℝ)/9) →
    ∀ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 → WeakEigen Z (E Z N) F →
      E Z N ≤ E Z (N-1) → formEnergy Z (graphFormVector F) = E Z N →
      formMass (graphFormVector F) = 1 → SobolevFermion (graphFormVector F) →
      formNuclear (graphFormVector F) ≤ 4 * (Z:ℝ)^((4:ℝ)/3) → (N:ℝ) ≤ cutoff Z

theorem reduction (large : MissingLargeCase) : Goal := by
  intro Z hz N hn
  change cutoff Z < N at hn
  by_cases hy : (Z:ℝ)^((1:ℝ)/9) ≤ 180
  · exact small hz hy hn
  have hzn : Z < N := by
    have : (Z:ℝ) < N := lt_of_le_of_lt (by unfold cutoff; exact le_add_of_nonneg_right (by positivity)) hn
    exact_mod_cast this
  have hno : ¬ HasEigenLeThreshold Z N := by
    intro h
    obtain ⟨F,hfn,hw,ht,he,hm,hs,ha⟩ := ground hz (by omega : 1 ≤ N) h
    exact hn.not_ge (large Z N hz hzn (particleCap hz h) (lt_of_not_ge hy) F hfn hw ht he hm hs ha)
  exact ⟨energy_eq_threshold_of_not_hasEigen hz (by omega) hno,hno⟩

theorem virialLambda {Z : ℝ} {N : ℕ} {F : fermionGraph N}
    (hz : 0 ≤ Z) (hn : 1 ≤ N) (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) {l : ℝ} (hl : 0 < l) :
    (2*l-Z)*formNuclear (graphFormVector F) + formRepulsion (graphFormVector F) ≤
      2*(11449/10000:ℝ)*l^2*(N:ℝ)^((1:ℝ)/3) := by
  have hf := real_hydrogen_shell_filling hn (graphFormVector_sobolev F) hl
  rw [hm] at hf
  linarith only [hf, ground_state_virial hz hn hm he]

def h (f : ℝ → ℝ) (r : ℝ) := f r / r
def admissible (f : ℝ → ℝ) := (∀ r, 0 < r → 0 ≤ f r) ∧ ∃ r, 0 < r ∧ 0 < f r
def den (f : ℝ → ℝ) {s : ℝ} (T : CoulombTrial s) :=
  ∫⁻ x, weightedMoment (h f) x ∂T.measure
def num (f : ℝ → ℝ) {s : ℝ} (T : CoulombTrial s) :=
  ∫⁻ p, weightedCoulombKernel (h f) p ∂(T.measure.prod T.measure)
def RadialWitness : Prop :=
  ∀ f : ℝ → ℝ, admissible f → ∀ s : ℝ, 1 ≤ s → ∃ T : CoulombTrial s,
    0 < den f T ∧ den f T < ∞ ∧ num f T < 9513/10000 * den f T
def RadialGoal : Prop :=
  ∀ f : ℝ → ℝ, admissible f → ∀ s : ℝ, 1 ≤ s →
    (⨅ T : {T : CoulombTrial s // 0 < den f T ∧ den f T < ∞},
      num f T.val / den f T.val) ≤ (9513/10000 : ℝ≥0∞)
theorem radialReduction (w : RadialWitness) : RadialGoal := by
  intro f hf s hs
  obtain ⟨T,hp,ht,hu⟩ := w f hf s hs
  refine le_trans (iInf_le _ (⟨T,hp,ht⟩ : {T : CoulombTrial s // 0 < den f T ∧ den f T < ∞})) ?_
  exact (ENNReal.div_le_iff hp.ne' ht.ne).mpr hu.le
theorem radialBaseline (w : RadialWitness) (f : ℝ → ℝ) (hf : admissible f) (s : ℝ) (hs : 1 ≤ s) :
    betaRadialWeight (h f) s ≤ 9513/10000 := by
  obtain ⟨T,hp,ht,hu⟩ := w f hf s hs
  exact (betaRadialWeight_le_trial T).trans ((ENNReal.div_le_iff hp.ne' ht.ne).mpr hu.le)
def geomDen (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Position) := ∑ i, h f ‖x i‖
def geomNum (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Position) :=
  ∑ i, ∑ j, if i < j then (f ‖x i‖ + f ‖x j‖) / ‖x i - x j‖ else 0
def geometricKappa (f : ℝ → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ x : {x : Fin N → Position // Function.Injective x ∧ (∀ i, 0 < ‖x i‖) ∧ 0 < geomDen f x},
    ENNReal.ofReal (geomNum f x.val / (((N:ℝ)-1)*geomDen f x.val))
def DiscreteGoal : Prop := ∀ f : ℝ → ℝ, admissible f →
  ∀ N : ℕ, 2 ≤ N → geometricKappa f N ≤ 9513/10000
def InfGoal : Prop := ∀ f : ℝ → ℝ, admissible f →
  (⨅ N : {N : ℕ // 2 ≤ N}, geometricKappa f N.val) ≤ 9513/10000
#print Goal
#print RadialGoal
#print InfGoal
#print axioms smallNat
#print axioms ground
#print axioms reduction
#print axioms virialLambda
#print axioms radialReduction
#check normalized_threshold_eigenstate
#check real_ground_kinetic_Z73
#check real_hvz_mono
#check Occupation.finite_slice_pauli
#check Slater.variational
#check hpsSphere_newton
#check hpsSphere_overlap
#check weighted_core_coordinate
#check weightedFullDensity_delete
#check hps_cutoff_with
#check real_hps_meanfield
end
end ScreeningSpec
"""
if __name__=='__main__':
    import sys
    for mode in sys.argv[1:] or ['rotation','interfaces']:
        code = {'rotation':HAAR, 'interfaces':PDE}[mode]
        with TemporaryDirectory(dir='/tmp') as d:
            row = bench(Path(d),mode,code,stdin=True)
        save(mode,row)
