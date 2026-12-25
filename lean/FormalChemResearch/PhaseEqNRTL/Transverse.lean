module

public import FormalChemResearch.PhaseEqNRTL.LargePairs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

namespace Transverse
abbrev unit := Ioo (0:ℝ) 1

structure Field where
  pair : ℝ
  skew : ℝ
  bias : ℝ
  small : |pair| + |skew| ≤ 1/4

variable (f : Field)

def drive (q : ℝ) := f.skew + f.pair*(2*q-1)
def response (s q : ℝ) := Real.sigmoid (f.bias + s*drive f q)
def equation (p : ℝ × ℝ) := p.2 - response f p.1 p.2

theorem existence (s : ℝ) : ∃ q, equation f (s,q) = 0 := by
  have cont : Continuous fun q => equation f (s,q) := by
    unfold equation response drive; fun_prop
  have left : equation f (s,0) ≤ 0 := sub_nonpos.mpr (Real.sigmoid_nonneg _)
  have right : 0 ≤ equation f (s,1) := sub_nonneg.mpr (Real.sigmoid_le_one _)
  obtain ⟨q,_,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show (0:ℝ) ∈ Icc (equation f (s,0)) (equation f (s,1)) from ⟨left,right⟩)
  exact ⟨q,eq⟩

def root (s : ℝ) := (existence f s).choose

theorem fixed (s : ℝ) : root f s = response f s (root f s) :=
  sub_eq_zero.mp (existence f s).choose_spec

theorem root_mem (s : ℝ) : root f s ∈ unit := by
  rw [fixed]
  exact ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩

theorem inverse {q : ℝ} (hq : q ∈ unit) : Real.sigmoid (Real.log q-Real.log (1-q)) = q := by
  rw [Real.sigmoid_def,neg_sub,Real.exp_sub,Real.exp_log (sub_pos.mpr hq.2),Real.exp_log hq.1]
  field_simp [hq.1.ne']; ring

theorem log_ratio (s : ℝ) : Real.log (root f s) - Real.log (1-root f s) =
    f.bias + s*drive f (root f s) :=
  Real.sigmoid_injective ((inverse (root_mem f s)).trans (fixed f s))

def factor (s q : ℝ) := 1 - q*(1-q)*(s*(2*f.pair))

theorem factor_lower {s q : ℝ} (hs : s ∈ unit) (hq : q ∈ unit) : 7/8 ≤ factor f s q := by
  have p : f.pair ≤ 1/4 := by linarith [le_abs_self f.pair,f.small,abs_nonneg f.skew]
  have le : s*(2*f.pair) ≤ 1/2 := by nlinarith [hs.2,mul_le_mul_of_nonneg_left p hs.1.le]
  have r := mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le)
  unfold factor
  nlinarith [mul_le_mul_of_nonneg_left le r,sq_nonneg (q-1/2)]

theorem partial_root (s q : ℝ) :
    HasDerivAt (fun t => equation f (s,t)) (factor f s (response f s q)) q := by
  have h := (((((hasDerivAt_id' q).const_mul 2).sub_const 1).const_mul f.pair).const_add
    f.skew).const_mul s
  convert (hasDerivAt_id' q).sub ((Real.hasDerivAt_sigmoid _).comp q (h.const_add f.bias)) using 1
  · rfl
  · unfold factor response drive; ring

theorem unique {s q : ℝ} (hs : s ∈ unit) (h : equation f (s,q) = 0) : q = root f s := by
  have mono : StrictMono (fun t => equation f (s,t)) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(partial_root f s t).deriv]
    exact lt_of_lt_of_le (by norm_num) (factor_lower f hs
      (show response f s t ∈ unit from ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩))
  exact mono.injective (h.trans (existence f s).choose_spec.symm)

theorem smooth {s : ℝ} (hs : s ∈ unit) : ContDiffAt ℝ 3 (root f) s := by
  let q := root f s
  have hc : ContDiffAt ℝ 3 (equation f) (s,q) := by
    unfold equation response drive Real.sigmoid
    fun_prop (disch := positivity)
  let c := factor f s (response f s q)
  have pos : 0 < c := lt_of_lt_of_le (by norm_num) (factor_lower f hs
    (show response f s q ∈ unit from ⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩))
  have inv : (fderiv ℝ (equation f) (s,q) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have e : fderiv ℝ (equation f) (s,q) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ c :=
      ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp q
        ((hasFDerivAt_const s q).prodMk (hasFDerivAt_id q))).unique (partial_root f s q).hasFDerivAt
    rw [e]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
    all_goals ext; simp [pos.ne']
  apply (hc.contDiffAt_implicitFunction (by norm_num) inv).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs,hc.eventually_apply_implicitFunction (by norm_num) inv]
    with t ht he
  exact (unique f ht (he.trans (existence f s).choose_spec)).symm

abbrev speed := deriv (root f)
abbrev accel := deriv (speed f)
abbrev jerk := deriv (accel f)

theorem motion {s : ℝ} (hs : s ∈ unit) :
    HasDerivAt (root f) (speed f s) s ∧ HasDerivAt (speed f) (accel f s) s ∧
      HasDerivAt (accel f) (jerk f s) s := by
  have h := smooth f hs
  have d := h.derivWithin (m := 2) (by norm_num)
  have e := d.derivWithin (m := 1) (by norm_num)
  exact ⟨(h.differentiableAt (by norm_num)).hasDerivAt,
    (d.differentiableAt (by norm_num)).hasDerivAt,
    (e.differentiableAt (by norm_num)).hasDerivAt⟩
