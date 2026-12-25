module

public import FormalChemResearch.Morse8GlobalMin.Separation

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Rational quadratic certificates on boxes and orbit symmetry -/

/-- A quadratic form `c + lᵀx + xᵀQx` on a rational box. -/
structure QuadCert (dim : ℕ) where
  constant : ℚ
  linear : Fin dim → ℚ
  quad : Fin dim → Fin dim → ℚ
  box : Fin dim → QInterval

namespace QuadCert

variable {dim : ℕ}

def linHi (c : QuadCert dim) (i : Fin dim) : ℚ :=
  (QInterval.scaleQ (c.linear i) (c.box i)).hi

def quadHi (c : QuadCert dim) (i j : Fin dim) : ℚ :=
  (QInterval.scaleQ (c.quad i j) (QInterval.mul (c.box i) (c.box j))).hi

def linLo (c : QuadCert dim) (i : Fin dim) : ℚ :=
  (QInterval.scaleQ (c.linear i) (c.box i)).lo

def quadLo (c : QuadCert dim) (i j : Fin dim) : ℚ :=
  (QInterval.scaleQ (c.quad i j) (QInterval.mul (c.box i) (c.box j))).lo

def upper (c : QuadCert dim) : ℚ :=
  c.constant + (∑ i, c.linHi i) + ∑ i, ∑ j, c.quadHi i j

def lower (c : QuadCert dim) : ℚ :=
  c.constant + (∑ i, c.linLo i) + ∑ i, ∑ j, c.quadLo i j

/-- Check symmetry and an outward-rounded upper bound at most zero. -/
def check (c : QuadCert dim) : Bool :=
  decide (∀ i j, c.quad i j = c.quad j i) && decide (c.upper ≤ 0)

theorem eval_le_upper (c : QuadCert dim) (x : Fin dim → ℝ)
    (hx : ∀ i, (c.box i).mem (x i)) :
    c.constant + (∑ i, (c.linear i : ℝ) * x i) +
      ∑ i, ∑ j, (c.quad i j : ℝ) * x i * x j ≤ (c.upper : ℝ) := by
  have h1 : ∀ i, (c.linear i : ℝ) * x i ≤ (c.linHi i : ℝ) := by
    intro i
    exact (QInterval.mem_scaleQ (c.linear i) (hx i)).2
  have h2 : ∀ i j, (c.quad i j : ℝ) * x i * x j ≤ (c.quadHi i j : ℝ) := by
    intro i j
    have h := (QInterval.mem_scaleQ (c.quad i j) (QInterval.mem_mul (hx i) (hx j))).2
    simpa [quadHi, mul_assoc] using h
  have hs1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have hs2 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h2 i j
  unfold upper
  push_cast
  linarith only [hs1, hs2]

theorem eval_ge_lower (c : QuadCert dim) (x : Fin dim → ℝ)
    (hx : ∀ i, (c.box i).mem (x i)) :
    (c.lower : ℝ) ≤ c.constant + (∑ i, (c.linear i : ℝ) * x i) +
      ∑ i, ∑ j, (c.quad i j : ℝ) * x i * x j := by
  have h1 : ∀ i, (c.linLo i : ℝ) ≤ (c.linear i : ℝ) * x i := by
    intro i
    exact (QInterval.mem_scaleQ (c.linear i) (hx i)).1
  have h2 : ∀ i j, (c.quadLo i j : ℝ) ≤ (c.quad i j : ℝ) * x i * x j := by
    intro i j
    have h := (QInterval.mem_scaleQ (c.quad i j) (QInterval.mem_mul (hx i) (hx j))).1
    simpa [quadLo, mul_assoc] using h
  have hs1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have hs2 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h2 i j
  unfold lower
  push_cast
  linarith only [hs1, hs2]

def eval (c : QuadCert dim) (x : Fin dim → ℝ) : ℝ :=
  c.constant + (∑ i, (c.linear i : ℝ) * x i) +
    ∑ i, ∑ j, (c.quad i j : ℝ) * x i * x j

/-- Soundness of the quadratic certificate checker. -/
theorem check_sound (c : QuadCert dim) (h : c.check = true) (x : Fin dim → ℝ)
    (hx : ∀ i, (c.box i).mem (x i)) :
    c.constant + (∑ i, (c.linear i : ℝ) * x i) +
      ∑ i, ∑ j, (c.quad i j : ℝ) * x i * x j ≤ 0 := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  have hup : c.upper ≤ 0 := of_decide_eq_true h.2
  have hcast : (c.upper : ℝ) ≤ 0 := by exact_mod_cast hup
  exact (c.eval_le_upper x hx).trans hcast

/-- Reindex a certificate along an equivalence of the lifted axes. -/
def reindex (c : QuadCert dim) (e : Fin dim ≃ Fin dim) : QuadCert dim where
  constant := c.constant
  linear i := c.linear (e i)
  quad i j := c.quad (e i) (e j)
  box i := c.box (e i)

theorem upper_reindex (c : QuadCert dim) (e : Fin dim ≃ Fin dim) :
    (c.reindex e).upper = c.upper := by
  unfold upper linHi quadHi reindex
  simp only
  congr 1
  · rw [Equiv.sum_comp e (fun i => (QInterval.scaleQ (c.linear i) (c.box i)).hi)]
  · rw [Equiv.sum_comp e (fun i => ∑ j,
      (QInterval.scaleQ (c.quad i (e j)) (QInterval.mul (c.box i) (c.box (e j)))).hi)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Equiv.sum_comp e (fun j =>
      (QInterval.scaleQ (c.quad i j) (QInterval.mul (c.box i) (c.box j))).hi)]

theorem lower_reindex (c : QuadCert dim) (e : Fin dim ≃ Fin dim) :
    (c.reindex e).lower = c.lower := by
  unfold lower linLo quadLo reindex
  simp only
  congr 1
  · rw [Equiv.sum_comp e (fun i => (QInterval.scaleQ (c.linear i) (c.box i)).lo)]
  · rw [Equiv.sum_comp e (fun i => ∑ j,
      (QInterval.scaleQ (c.quad i (e j)) (QInterval.mul (c.box i) (c.box (e j)))).lo)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Equiv.sum_comp e (fun j =>
      (QInterval.scaleQ (c.quad i j) (QInterval.mul (c.box i) (c.box j))).lo)]

theorem check_reindex (c : QuadCert dim) (e : Fin dim ≃ Fin dim) :
    (c.reindex e).check = c.check := by
  unfold check
  have hs : (∀ i j, (c.reindex e).quad i j = (c.reindex e).quad j i) ↔
      (∀ i j, c.quad i j = c.quad j i) := by
    constructor
    · intro h i j
      have := h (e.symm i) (e.symm j)
      simpa [reindex] using this
    · intro h i j
      exact h (e i) (e j)
  have hu := upper_reindex c e
  have hdec : decide (∀ i j, (c.reindex e).quad i j = (c.reindex e).quad j i) =
      decide (∀ i j, c.quad i j = c.quad j i) := by
    by_cases h : (∀ i j, c.quad i j = c.quad j i)
    · have h' : (∀ i j, (c.reindex e).quad i j = (c.reindex e).quad j i) := hs.mpr h
      simp [h, h']
    · have h' : ¬ (∀ i j, (c.reindex e).quad i j = (c.reindex e).quad j i) :=
        fun hh => h (hs.mp hh)
      simp [h, h']
  rw [hu, hdec]

theorem check_reindex_sound (c : QuadCert dim) (e : Fin dim ≃ Fin dim)
    (h : c.check = true) (x : Fin dim → ℝ)
    (hx : ∀ i, ((c.reindex e).box i).mem (x i)) :
    c.constant + (∑ i, (c.linear i : ℝ) * x (e.symm i)) +
      ∑ i, ∑ j, (c.quad i j : ℝ) * x (e.symm i) * x (e.symm j) ≤ 0 := by
  have hc : (c.reindex e).check = true := by rwa [check_reindex]
  have hsound := (c.reindex e).check_sound hc x hx
  have h1 : (∑ i, ((c.reindex e).linear i : ℝ) * x i) =
      ∑ i, (c.linear i : ℝ) * x (e.symm i) := by
    simp only [reindex]
    have hcomp := Equiv.sum_comp e (fun a => (c.linear a : ℝ) * x (e.symm a))
    simp only [Equiv.symm_apply_apply] at hcomp
    exact hcomp
  have h2 : (∑ i, ∑ j, ((c.reindex e).quad i j : ℝ) * x i * x j) =
      ∑ i, ∑ j, (c.quad i j : ℝ) * x (e.symm i) * x (e.symm j) := by
    simp only [reindex]
    have houter := Equiv.sum_comp e (fun a => ∑ j,
      (c.quad a (e j) : ℝ) * x (e.symm a) * x j)
    simp only [Equiv.symm_apply_apply] at houter
    rw [houter]
    apply Finset.sum_congr rfl
    intro a _
    have hinner := Equiv.sum_comp e (fun j =>
      (c.quad a j : ℝ) * x (e.symm a) * x (e.symm j))
    simp only [Equiv.symm_apply_apply] at hinner
    exact hinner
  have h1' : (∑ i, (c.linear (e i) : ℝ) * x i) =
      ∑ i, (c.linear i : ℝ) * x (e.symm i) := by simpa [reindex] using h1
  have h2' : (∑ i, ∑ j, (c.quad (e i) (e j) : ℝ) * x i * x j) =
      ∑ i, ∑ j, (c.quad i j : ℝ) * x (e.symm i) * x (e.symm j) := by
    simpa [reindex] using h2
  have hsound' : c.constant + (∑ i, (c.linear (e i) : ℝ) * x i) +
      ∑ i, ∑ j, (c.quad (e i) (e j) : ℝ) * x i * x j ≤ 0 := by
    simpa [reindex] using hsound
  rw [h1', h2'] at hsound'
  exact hsound'

theorem check_sound_eval (c : QuadCert dim) (h : c.check = true) (x : Fin dim → ℝ)
    (hx : ∀ i, (c.box i).mem (x i)) : c.eval x ≤ 0 := by
  simpa [eval] using c.check_sound h x hx

end QuadCert

end FormalChemResearch.Morse8GlobalMin
