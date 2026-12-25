module
public import FormalChemResearch.MLIPFaithfulness.SaddleContinuation
public import FormalChemResearch.MLIPFaithfulness.ErrorBudget
public import Chemlib.ComputationalChemistry.NudgedElasticBand
public import Chemlib.Kinetics.TransitionStateTheory
public import FormalChem.Composition.ExperimentalFalsification
public import FormalChem.Composition.MultiPointFalsification

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Metric Set
open scoped RealInnerProductSpace
open Chemlib.ComputationalChemistry.NudgedElasticBand Chemlib.Kinetics.TransitionStateTheory
open FormalChem.Composition.ExperimentalFalsification FormalChem.Composition.MultiPointFalsification
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Profile (s : Slice E) (D G : ℝ) : Prop where
  smooth : ∀ z ∈ closedBall s.center s.R, DifferentiableAt ℝ s.ref z
  energy : ∀ z ∈ closedBall s.center s.R, DeviationBound D (s.pred z) (s.ref z)
  growth : ∀ z ∈ closedBall s.center s.R, ‖gradient s.ref z‖ ≤ G*‖z-s.center‖

theorem value {s : Slice E} {D G : ℝ} (p : Profile s D G) {y : E}
    (hy : y ∈ closedBall s.center s.R) :
    |s.pred y-s.ref s.center| ≤ D + G/2*‖y-s.center‖^2 := by
  let d := y-s.center
  let line (t : ℝ) := s.center + t • d
  have norm (t : ℝ) (ht : 0 ≤ t) : ‖line t-s.center‖ = t*‖d‖ := by
    simp [line,norm_smul,abs_of_nonneg ht]
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : line t ∈ closedBall s.center s.R := by
    rw [mem_closedBall,dist_eq_norm,norm t ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      (by simpa [d,dist_eq_norm] using mem_closedBall.mp hy)
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => s.ref (line u)-s.ref s.center) ⟪gradient s.ref (line t), d⟫ t := by
    have dl : HasDerivAt line d t := by
      simpa [line] using ((hasDerivAt_id' t).smul_const d).const_add s.center
    exact ((p.smooth _ (mem t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t dl).sub_const _
  have cmp (t : ℝ) : HasDerivAt (fun u : ℝ => G/2*‖d‖^2*u^2) (G*(t*‖d‖)*‖d‖) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (G/2*‖d‖^2) using 1
    ring
  have upper (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖⟪gradient s.ref (line t), d⟫‖ ≤ G*(t*‖d‖)*‖d‖ := by
    rw [Real.norm_eq_abs,← norm t ht.1]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (p.growth _ (mem t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  have v := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [line]) cmp upper (right_mem_Icc.mpr zero_le_one)
  refine (abs_sub_le _ (s.ref y) _).trans (add_le_add (p.energy y hy) ?_)
  simpa [line,d,Real.norm_eq_abs] using v

theorem difference {a b u v e f : ℝ} (h : |u-a| ≤ e) (k : |v-b| ≤ f) :
    |(u-v)-(a-b)| ≤ e+f := by
  rw [show u-v-(a-b) = (u-a)-(v-b) by ring]
  exact (abs_sub _ _).trans (add_le_add h k)

theorem barrier {s t : Slice E} {D G : ℝ} (p : Profile s D G) (q : Profile t D G)
    {y z : E} (hy : y ∈ closedBall s.center s.R) (hz : z ∈ closedBall t.center t.R) :
    |(s.pred y-t.pred z)-(s.ref s.center-t.ref t.center)| ≤
      2*D+G/2*(‖y-s.center‖^2+‖z-t.center‖^2) := by
  exact (difference (value p hy) (value q hz)).trans (le_of_eq (by ring))

structure Correction where
  base : ℝ
  estimate : ℝ
  tolerance : ℝ
  valid : DeviationBound tolerance estimate base

structure Site (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] extends Slice E where
  D : ℝ
  G : ℝ
  r : ℝ
  nonneg : 0 ≤ G
  data : Profile toSlice D G
  within : r ≤ R
  small : err+L*r ≤ gap/2
  fits : 2*force/gap ≤ r
  correction : Fin 3 → Correction

namespace Site
variable (x : Site E)

def point := (x.toSlice.halfGap x.within x.small x.fits).choose
theorem continued : x.Branch x.r x.point ∧ ‖x.point-x.center‖ ≤ 2*x.force/x.gap :=
  (x.toSlice.halfGap x.within x.small x.fits).choose_spec

def electronic := x.D + 2*x.G*x.force^2*(x.gap⁻¹)^2

theorem electronicError : |x.pred x.point-x.ref x.center| ≤ x.electronic := by
  have := x.nonneg
  refine (value x.data (closedBall_subset_closedBall x.within x.continued.1.inside)).trans ?_
  calc
    _ ≤ x.D+x.G/2*(2*x.force/x.gap)^2 := by gcongr; exact x.continued.2
    _ = x.electronic := by unfold electronic; simp only [div_eq_mul_inv]; ring

def base := x.ref x.center + ∑ i, (x.correction i).base
def estimate := x.pred x.point + ∑ i, (x.correction i).estimate
def budget := x.electronic + ∑ i, (x.correction i).tolerance
def shift := x.estimate-x.base

theorem correctionError :
    |(∑ i, (x.correction i).estimate)-(∑ i, (x.correction i).base)| ≤
      ∑ i, (x.correction i).tolerance := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (x.correction i).valid)

theorem freeError : |x.shift| ≤ x.budget := by
  unfold shift estimate base budget
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add x.electronicError x.correctionError)

theorem forward (y : Site E) :
    |(x.estimate-y.estimate)-(x.base-y.base)| ≤ x.budget+y.budget :=
  difference x.freeError y.freeError

theorem closedBarrier (y : Site E) :
    |(x.pred x.point-y.pred y.point)-(x.ref x.center-y.ref y.center)| ≤
      x.electronic+y.electronic := difference x.electronicError y.electronicError

end Site

structure Cut (V : E → ℝ) (a b z : E) where
  q : E → ℝ
  cv : Continuous V
  cq : Continuous q
  left : q a ≤ 0
  right : 0 ≤ q b
  lower : ∀ u, q u = 0 → V z ≤ V u
  route : Path a b
  upper : ∀ t, V (route t) ≤ V z

def minimax (V : E → ℝ) (a b : E) := sInf (range fun p : Path a b => pathBarrier V p)

theorem minimaxTransfer (x y : Site E) {b c : E}
    (h : Cut x.ref y.center b x.center) (k : Cut x.pred y.point c x.point)
    (v : y.ref = x.ref) (w : y.pred = x.pred) :
    |minimax x.pred y.point c - minimax x.ref y.center b| ≤ x.electronic+y.electronic := by
  unfold minimax
  rw [minimax_activation_barrier _ _ k.cv k.cq k.left k.right k.lower k.route k.upper,
      minimax_activation_barrier _ _ h.cv h.cq h.left h.right h.lower h.route h.upper]
  simpa only [v,w] using x.closedBarrier y

theorem eyringTransfer (x y : Site E) {t k h R T : ℝ} (hp : 0 < t*k/h) (ht : 0 < T)
    (a : ℝ) :
    eyringRate t k h R T (a-x.estimate) / eyringRate t k h R T (a-y.estimate) =
      Real.exp (-((y.estimate-x.estimate)/(R*T))) ∧
    |(y.estimate-x.estimate)-(y.base-x.base)| ≤ y.budget+x.budget :=
  ⟨microscopicReversibility hp ht,y.forward x⟩

variable {I : Type*} {F : I → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]

def nominal (x : ∀ i, Site (F i)) (i : I) := (x i).base
def predicted (x : ∀ i, Site (F i)) (i : I) := (x i).estimate
def budgets (x : ∀ i, Site (F i)) (i : I) := (x i).budget

theorem siteBox (x : ∀ i, Site (F i)) : predicted x - nominal x ∈ box (budgets x) :=
  memBox.mpr fun i => (x i).freeError

theorem incompatible (x : ∀ i, Site (F i)) (obs tol : I → ℝ)
    (i : I) (h : budgets x i + tol i < |obs i - nominal x i|) :
    ¬ MultiPointRealizable (fun d => d ∈ box (budgets x))
      (fun d j => nominal x j + d j) id obs tol := by
  rintro ⟨d,hd,m⟩
  have b : |obs i-(nominal x i+d i)| ≤ tol i := m i
  have a := memBox.mp hd i
  apply h.not_ge
  rw [abs_le] at a b ⊢
  constructor <;> linarith


theorem continuedBarrier (x y : Site E) (hg : y.G = x.G) (hd : y.D = x.D)
    (hf : y.force = x.force) :
    ∃ u v, x.Branch x.r u ∧ y.Branch y.r v ∧
      |(x.pred u-y.pred v)-(x.ref x.center-y.ref y.center)| ≤
        2*x.D+2*x.G*x.force^2*((x.gap⁻¹)^2+(y.gap⁻¹)^2) := by
  refine ⟨x.point,y.point,x.continued.1,y.continued.1,(x.closedBarrier y).trans ?_⟩
  unfold Site.electronic
  rw [hg,hd,hf]
  exact le_of_eq (by ring)

theorem scalarExclusion (x : Site E) {obs δ : ℝ}
    (h : obs < x.base-x.budget-δ ∨ x.base+x.budget+δ < obs) :
    ¬ ∃ d ∈ Icc (-x.budget) x.budget, d = x.shift ∧ DeviationBound δ obs (x.base+d) := by
  apply falsification_of_outside_bounds _ h
  rintro d ⟨l,r⟩ _
  constructor <;> linarith


theorem logRateTransfer (x y : Site E) {t k h R T : ℝ} (hp : 0 < t*k/h)
    (ht : 0 < T) (hr : 0 < R) (a b : ℝ) :
    let ratio := fun c g l => eyringRate t k h R T (c-g) / eyringRate t k h R T (c-l)
    |Real.log (ratio a x.estimate y.estimate)-Real.log (ratio b x.base y.base)| ≤
      (y.budget+x.budget)/(R*T) := by
  dsimp
  rw [microscopicReversibility hp ht,microscopicReversibility hp ht,
    Real.log_exp,Real.log_exp,neg_sub_neg,abs_sub_comm,
    ← sub_div,abs_div,abs_of_pos (mul_pos hr ht)]
  exact div_le_div_of_nonneg_right (y.forward x) (mul_pos hr ht).le
