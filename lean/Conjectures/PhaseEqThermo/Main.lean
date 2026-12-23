import Conjectures.PhaseEqThermo.Defs
import Conjectures.PhaseEqThermo.Wilson
import Conjectures.PhaseEqThermo.TsubokaKatayama
import Conjectures.PhaseEqThermo.RegularSolution
import Conjectures.PhaseEqThermo.NRTL

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
noncomputable section

variable {n : ℕ} [Nonempty (Fin n)]

namespace NRTLColumn

def lower (f : Fin n → ℝ) := Finset.univ.inf' Finset.univ_nonempty f
def upper (f : Fin n → ℝ) := Finset.univ.sup' Finset.univ_nonempty f

def relativeOsc (g f : Fin n → ℝ) := (upper f - lower f) / (2 * lower g)

def shifted (g t : Fin n → ℝ) (r : ℝ) := fun j => g j * (t j - r)

def endpoints (g t : Fin n → ℝ) :=
  max (relativeOsc g (shifted g t (lower t))) (relativeOsc g (shifted g t (upper t)))

private theorem lower_le (f : Fin n → ℝ) (j : Fin n) : lower f ≤ f j :=
  Finset.inf'_le f (Finset.mem_univ j)

private theorem le_upper (f : Fin n → ℝ) (j : Fin n) : f j ≤ upper f :=
  Finset.le_sup' f (Finset.mem_univ j)

private theorem lower_pos {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) : 0 < lower g :=
  (Finset.lt_inf'_iff _).mpr fun j _ => hg j

private theorem relative_nonneg {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (f : Fin n → ℝ) :
    0 ≤ relativeOsc g f := by
  obtain ⟨j⟩ := ‹Nonempty (Fin n)›
  exact div_nonneg (sub_nonneg.mpr ((lower_le f j).trans (le_upper f j)))
    (mul_pos zero_lt_two (lower_pos hg)).le

private theorem pair_le {g f : Fin n → ℝ} {c : ℝ} (hg : ∀ j, 0 < g j)
    (hc : relativeOsc g f ≤ c) (j k m : Fin n) : f j - f k ≤ 2 * c * g m := by
  have hc₀ := (relative_nonneg hg f).trans hc
  calc
    _ ≤ upper f - lower f := sub_le_sub (le_upper f j) (lower_le f k)
    _ ≤ c * (2 * lower g) := (div_le_iff₀ (mul_pos zero_lt_two (lower_pos hg))).mp hc
    _ ≤ c * (2 * g m) := by gcongr; exact lower_le g m
    _ = _ := by ring

/-- Interpolate the ordered difference before taking its maximum over row pairs.
A constant column of shifts (in particular for one component) needs only one endpoint. -/
private theorem interpolate {a z r u v p q C : ℝ} (ha : a ≤ r) (hz : r ≤ z)
    (left : u * (p - a) - v * (q - a) ≤ C)
    (right : u * (p - z) - v * (q - z) ≤ C) :
    u * (p - r) - v * (q - r) ≤ C := by
  rcases (ha.trans hz).eq_or_lt with h | h
  · rwa [le_antisymm (hz.trans_eq h.symm) ha]
  apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr h)).mp
  calc
    _ = (z - r) * (u * (p - a) - v * (q - a)) +
        (r - a) * (u * (p - z) - v * (q - z)) := by ring
    _ ≤ (z - r) * C + (r - a) * C := add_le_add
      (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hz))
      (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ha))
    _ = _ := by ring

end NRTLColumn

open NRTLColumn

/-- Maximum relative oscillation of the columns of G. -/
def nrtlColumnD (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  upper fun i => relativeOsc (fun j => G j i) (fun j => G j i)

/-- Maximum relative oscillation at the two extreme shifts of each column. -/
def nrtlColumnB (τ G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  upper fun i => endpoints (fun j => G j i) (fun j => τ j i)

variable {τ G : Matrix (Fin n) (Fin n) ℝ}

theorem nrtl_bound_of_column_oscillation (hG : ∀ i j, 0 < G i j) :
    NRTLConvexityBound τ G (nrtlColumnD G) (nrtlColumnB τ G) := by
  let g (i j : Fin n) := G j i
  let t (i j : Fin n) := τ j i
  have hg (i j : Fin n) : 0 < g i j := hG j i
  have hd (i : Fin n) : relativeOsc (g i) (g i) ≤ nrtlColumnD G :=
    le_upper (fun i => relativeOsc (g i) (g i)) i
  have hb (i : Fin n) : endpoints (g i) (t i) ≤ nrtlColumnB τ G :=
    le_upper (fun i => endpoints (g i) (t i)) i
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  refine ⟨(relative_nonneg (hg i₀) _).trans (hd i₀),
    (relative_nonneg (hg i₀) _).trans ((max_le_iff.mp (hb i₀)).1),
    fun i => pair_le (hg i) (hd i), ?_⟩
  intro i j k l m
  obtain ⟨hl, hu⟩ := max_le_iff.mp (hb i)
  exact interpolate (lower_le (t i) l) (le_upper (t i) l)
    (pair_le (hg i) hl j k m) (pair_le (hg i) hu j k m)

theorem nrtl_no_phase_split_of_column_oscillation (hG : ∀ i j, 0 < G i j)
    (h : 2 * (1 + nrtlColumnD G) * nrtlColumnB τ G < 1) {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin n → ℝ} {z : Fin n → ℝ} :
    ¬ IsPhaseSplit (nrtlGmix τ G) k α phases z :=
  nrtl_no_phase_split_of_bound (nrtl_bound_of_column_oscillation hG) hG h

theorem nrtl_no_common_tangent_of_column_oscillation (hG : ∀ i j, 0 < G i j)
    (h : 2 * (1 + nrtlColumnD G) * nrtlColumnB τ G < 1) {x y : Fin n → ℝ} :
    ¬ IsCommonTangentEquilibrium (nrtlChemPot τ G) x y :=
  nrtl_no_common_tangent_of_bound (nrtl_bound_of_column_oscillation hG) hG h

end
end PhaseEqThermo
