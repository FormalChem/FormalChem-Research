module
public import FormalChemResearch.MLIPFaithfulness.SaddleContinuation
public import Chemlib.Structure.ConfigurationManifold
public import Chemlib.ComputationalChemistry.NudgedElasticBand
public import FormalChem.Foundations.SylvesterInertia
public import FormalChem.ComputationalChemistry.GeometryOptimization

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Module Metric QuadraticMap InnerProductSpace
open Chemlib.Structure.ConfigurationManifold
open Chemlib.ComputationalChemistry.NudgedElasticBand
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B : E →L[ℝ] E}

def form (A : E →L[ℝ] E) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ E).comp A.toLinearMap)

theorem rayleigh (A B : E →L[ℝ] E) (v : E) :
    |form B v - form A v| ≤ ‖B-A‖ * ‖v‖^2 := by
  change |⟪B v,v⟫ - ⟪A v,v⟫| ≤ _
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [_root_.sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((B-A).le_opNorm v) (norm_nonneg v)

variable [FiniteDimensional ℝ E] {N P : Submodule ℝ E} {g : ℝ}

def splitAt (A : E →L[ℝ] E) (N P : Submodule ℝ E) (g : ℝ) :=
  finrank ℝ E = finrank ℝ N + finrank ℝ P ∧
  (∀ v ∈ N, form A v ≤ -(g*‖v‖^2)) ∧ (∀ v ∈ P, g*‖v‖^2 ≤ form A v)

def signature (A : E →L[ℝ] E) :=
  (sigPos (form A), sigNeg (form A), finrank ℝ (form A).radical)

theorem splitSignature (h : splitAt A N P g) (hg : 0 < g) :
    signature A = (finrank ℝ P,finrank ℝ N,0) := by
  have pos := le_sigPos_of_posDef (form A) (V := P) (by
    intro v hv
    exact (mul_pos hg (pow_pos (norm_pos_iff.mpr (fun he => hv (Subtype.ext he))) 2)).trans_le
      (h.2.2 v v.property))
  have neg := le_sigNeg_of_negDef (form A) (V := N) (by
    intro v hv
    change 0 < -form A v
    exact neg_pos.mpr ((h.2.1 v v.property).trans_lt
      (neg_neg_of_pos (mul_pos hg (pow_pos (norm_pos_iff.mpr (fun he => hv (Subtype.ext he))) 2)))))
  have dim := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := form A)
  rw [h.1] at dim
  unfold signature
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem injectiveOfSplit (h : splitAt A N P g) (hg : 0 < g)
    (ha : A.toLinearMap.IsSymmetric) : Function.Injective A := by
  have hz : finrank ℝ (form A).radical = 0 := congrArg (·.2.2) (splitSignature h hg)
  have bot := Submodule.finrank_eq_zero.mp hz
  intro x y e
  have k : A (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  change x-y ∈ (⊥ : Submodule ℝ E)
  rw [← bot,mem_radical_iff']
  constructor
  · change ⟪A (x-y),x-y⟫ = 0
    simp [k]
  · intro z
    change ⟪A (x-y+z),x-y+z⟫ = ⟪A z,z⟫
    have sym : ⟪A z,x-y⟫ = ⟪z,A (x-y)⟫ := ha _ _
    simp [map_add,k,inner_add_right,sym]

theorem morsePreserved (h : splitAt A N P g) (he : ‖B-A‖ < g) :
    signature B = signature A ∧ splitAt B N P (g-‖B-A‖) := by
  have hs : splitAt B N P (g-‖B-A‖) := by
    refine ⟨h.1,fun v hv => ?_,fun v hv => ?_⟩
    · linarith [(abs_le.mp (rayleigh A B v)).2,h.2.1 v hv]
    · linarith [(abs_le.mp (rayleigh A B v)).1,h.2.2 v hv]
  exact ⟨(splitSignature hs (sub_pos.mpr he)).trans
    (splitSignature h ((norm_nonneg _).trans_lt he)).symm,hs⟩

theorem stationaryPES (s : Slice E) {r : ℝ} {y : E} (h : s.Branch r y)
    (V : PES E E) (hv : V.energy = s.pred) : V.Critical y := by
  unfold PES.Critical
  rw [mfderiv_eq_fderiv,hv,← toDual_gradient,h.critical,map_zero]
  ext v
  simp

theorem saddle (s : Slice E) {r : ℝ} (hr : r ≤ s.R) (hc : s.err+s.L*r ≤ s.gap/2)
    (hf : 2*s.force/s.gap ≤ r) (sp : splitAt (curvature s.ref s.center) N P s.gap)
    (hn : finrank ℝ N = 1)
    (sym : ∀ z ∈ closedBall s.center s.R, (curvature s.pred z).toLinearMap.IsSymmetric) :
    ∃ y, s.Branch r y ∧ ‖y-s.center‖ ≤ 2*s.force/s.gap ∧
      ‖curvature s.pred y-curvature s.ref s.center‖ ≤ s.err+s.L*‖y-s.center‖ ∧
      signature (curvature s.pred y) = (finrank ℝ E-1,1,0) ∧ FirstOrderSaddle s.pred y := by
  obtain ⟨y,hy,d⟩ := s.halfGap hr hc hf
  have mem := closedBall_subset_closedBall hr hy.inside
  have m := mem_closedBall.mp hy.inside
  rw [dist_eq_norm] at m
  have e := (s.combined mem).trans_lt ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left m s.slope)).trans_lt (hc.trans_lt (half_lt_self s.gap_pos)))
  obtain ⟨eq,sh⟩ := morsePreserved sp e
  rw [splitSignature sp s.gap_pos,hn,show finrank ℝ P = finrank ℝ E-1 by have := sp.1; omega] at eq
  have diff := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
    (s.regular y mem).hasFDerivAt
  have H (v : E) : hessian s.pred y v = toDual ℝ E (curvature s.pred y v) := by
    unfold hessian
    rw [← toDual_comp_gradient]
    exact congrArg (fun f : E →L[ℝ] E →L[ℝ] ℝ => f v) diff.fderiv
  refine ⟨y,hy,d,s.combined mem,eq,?_,?_,?_,?_⟩
  · rw [← toDual_gradient,hy.critical,map_zero]
  · intro a b hab
    rw [H,H] at hab
    exact injectiveOfSplit sh (sub_pos.mpr e) (sym y mem) ((toDual ℝ E).injective hab)
  · have : Nontrivial N := finrank_pos_iff.mp (by omega : 0 < finrank ℝ N)
    obtain ⟨v,hv⟩ := exists_ne (0 : N)
    refine ⟨v,?_⟩
    rw [H]
    exact (sh.2.1 v v.property).trans_lt (neg_neg_of_pos (mul_pos (sub_pos.mpr e)
      (pow_pos (norm_pos_iff.mpr (fun he => hv (Subtype.ext he))) 2)))
  · intro S hS
    have index : sigNeg (form (curvature s.pred y)) = 1 := congrArg (·.2.1) eq
    rw [← index]
    apply le_sigNeg_of_negDef
    intro v hv
    have neg := hS v v.property (fun he => hv (Subtype.ext he))
    rw [H] at neg
    exact neg_pos.mpr neg

open FormalChem.Foundations.SylvesterInertia
open scoped Matrix
theorem coordinateIndex {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {J : Matrix ι ι ℝ} (hj : IsUnit J) :
    morseIndex (Jᵀ * Matrix.diagonal w * J) =
      FormalChem.ComputationalChemistry.GeometryOptimization.morseIndex w := by
  rw [morseIndex_congruence _ hj]
  exact congrArg (·.2.1) (inertia_diagonal w)


theorem stableInertia (h : splitAt A N P g) (he : ‖B-A‖ < g)
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric) :
    Function.Injective A ∧ Function.Injective B ∧
    signature A = (finrank ℝ P,finrank ℝ N,0) ∧
    signature B = (finrank ℝ P,finrank ℝ N,0) ∧ splitAt B N P (g-‖B-A‖) := by
  have hg := (norm_nonneg _).trans_lt he
  obtain ⟨eq,sp⟩ := morsePreserved h he
  exact ⟨injectiveOfSplit h hg ha,injectiveOfSplit sp (sub_pos.mpr he) hb,
    splitSignature h hg,eq.trans (splitSignature h hg),sp⟩


/-- Express the continued operator in any equivalent matrix coordinates and then
change basis. The order of components is positive, negative, nullity. -/
theorem matrixTransfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K J : Matrix ι ι ℝ} (hj : IsUnit J)
    (rep : QuadraticMap.Equivalent K.toQuadraticForm' (form B))
    (h : splitAt A N P g) (he : ‖B-A‖ < g) :
    inertia (Jᵀ * K * J) = (finrank ℝ P,finrank ℝ N,0) := by
  rw [inertia_congruence K hj]
  have hK : inertia K = signature B :=
    Prod.ext rep.sigPos_eq (Prod.ext rep.sigNeg_eq rep.rank_radical_eq)
  rw [hK,(morsePreserved h he).1,splitSignature h ((norm_nonneg _).trans_lt he)]
