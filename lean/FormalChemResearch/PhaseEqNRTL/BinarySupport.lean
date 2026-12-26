module

public import FormalChemResearch.PhaseEqNRTL.TsubokaKatayama
public import Chemlib.Thermodynamics.LegendreStability

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics.LegendreStability

/-- A strict midpoint violation forces two distinct contacts with a supporting line. -/
theorem binary_support {f : ℝ → ℝ} (hf : Continuous f)
    (gap : f (1/4) + f (3/4) < 2*f (1/2)) :
    ∃ s a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ a < b ∧
      IsMinOn (fun t => f t - s*t) (Icc 0 1) a ∧
      IsMinOn (fun t => f t - s*t) (Icc 0 1) b := by
  let l := Icc (0:ℝ) (1/2)
  let r := Icc (1/2:ℝ) 1
  let g (s t : ℝ) := f t - s*t
  let diff (s : ℝ) := sInf (g s '' l) - sInf (g s '' r)
  have cont : Continuous ↿g := (hf.comp continuous_snd).sub (continuous_fst.mul continuous_snd)
  have dc : Continuous diff :=
    (isCompact_Icc.continuous_sInf cont).sub (isCompact_Icc.continuous_sInf cont)
  have mins (s : ℝ) (a b : ℝ) (h : a ≤ b) :=
    isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr h)
      (show ContinuousOn (g s) (Icc a b) by unfold g; fun_prop)
  obtain ⟨k,_,hk⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    hf.continuousOn
  let M := 2*(max (f 0) (f 1) - f k)
  have low : f k ≤ f 0 := hk (left_mem_Icc.mpr zero_le_one)
  have p : 0 ≤ M := by unfold M; linarith [le_max_left (f 0) (f 1)]
  have ends : (0:ℝ) ∈ Icc (diff (-M)) (diff M) := by
    constructor
    · obtain ⟨a,_,ea,la⟩ := mins (-M) 0 (1/2) (by norm_num)
      obtain ⟨b,hb,eb,_⟩ := mins (-M) (1/2) 1 (by norm_num)
      have hb' : f k ≤ f b := hk (show b ∈ Icc 0 1 from ⟨by linarith [hb.1],hb.2⟩)
      have le := la 0 (by constructor <;> norm_num)
      unfold diff l r; rw [ea,eb]
      have bound : f 0 ≤ f k + M/2 := by unfold M; linarith [le_max_left (f 0) (f 1)]
      unfold g at le ⊢
      linarith [mul_le_mul_of_nonneg_left hb.1 p]
    · obtain ⟨a,ha,ea,_⟩ := mins M 0 (1/2) (by norm_num)
      obtain ⟨b,_,eb,lb⟩ := mins M (1/2) 1 (by norm_num)
      have ha' : f k ≤ f a := hk (show a ∈ Icc 0 1 from ⟨ha.1,by linarith [ha.2]⟩)
      have le := lb 1 (by constructor <;> norm_num)
      unfold diff l r; rw [ea,eb]
      have bound : f 1 ≤ f k + M/2 := by unfold M; linarith [le_max_right (f 0) (f 1)]
      unfold g at le ⊢
      linarith [mul_le_mul_of_nonneg_left ha.2 p]
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (neg_le_self p) dc.continuousOn ends
  obtain ⟨a,ha,ea,la⟩ := mins s 0 (1/2) (by norm_num)
  obtain ⟨b,hb,eb,lb⟩ := mins s (1/2) 1 (by norm_num)
  have eq : g s a = g s b := by unfold diff l r at hs; rw [ea,eb] at hs; exact sub_eq_zero.mp hs
  have hmin : IsMinOn (g s) (Icc 0 1) a := by
    intro t ht
    rcases le_total t (1/2) with h | h
    · exact la t ⟨ht.1,h⟩
    · exact eq.trans_le (lb t ⟨h,ht.2⟩)
  refine ⟨s,a,b,⟨ha.1,by linarith [ha.2]⟩,⟨by linarith [hb.1],hb.2⟩,?_,hmin,
    fun _ ht => eq.symm.trans_le (hmin ht)⟩
  apply lt_of_le_of_ne (ha.2.trans hb.1)
  intro e
  have mid : a = 1/2 := by linarith [ha.2,hb.1]
  have q : g s a ≤ g s (1/4) := hmin (by constructor <;> norm_num)
  have w : g s a ≤ g s (3/4) := hmin (by constructor <;> norm_num)
  rw [mid] at q w
  unfold g at q w
  linarith

theorem tilted_minimum_dual {f : ℝ → ℝ} {a s : ℝ} (ha : a ∈ Icc 0 1)
    (h : IsMinOn (fun t => f t - s*t) (Icc 0 1) a) :
    f a - s*a = -legendreStar f (Icc 0 1) s := by
  have e : IsGreatest ((fun t => s*t - f t) '' Icc 0 1) (s*a - f a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have le : f a - s*a ≤ f t - s*t := h ht
    linarith
  rw [legendreStar,e.csSup_eq]; ring
