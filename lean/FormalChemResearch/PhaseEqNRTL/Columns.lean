module

public import FormalChemResearch.PhaseEqNRTL.Model

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

structure NRTLConvexityBound (τ G : Matrix (Fin n) (Fin n) ℝ) (d b : ℝ) : Prop where
  hd : 0 ≤ d
  hb : 0 ≤ b
  spread : ∀ i j k m, G j i - G k i ≤ 2 * d * G m i
  shifted : ∀ i j k l m,
    G j i * (τ j i - τ l i) - G k i * (τ k i - τ l i) ≤ 2 * b * G m i

variable [Nonempty (Fin n)]
namespace NRTLColumn

def lo (u : Amounts n) := Finset.univ.inf' Finset.univ_nonempty u
def hi (u : Amounts n) := Finset.univ.sup' Finset.univ_nonempty u

theorem bounds (u : Amounts n) (j : Fin n) : u j ∈ Icc (lo u) (hi u) :=
  ⟨Finset.inf'_le u (Finset.mem_univ j), Finset.le_sup' u (Finset.mem_univ j)⟩

def width (g u : Amounts n) := (hi u - lo u) / (2 * lo g)

def atShift (g t : Amounts n) (r : ℝ) := width g fun j => g j * (t j - r)

theorem lo_pos {g : Amounts n} (hg : ∀ j, 0 < g j) : 0 < lo g :=
  (Finset.lt_inf'_iff _).mpr fun j _ => hg j

theorem width_pos {g : Amounts n} (hg : ∀ j, 0 < g j) (u : Amounts n) :
    0 ≤ width g u := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  exact div_nonneg (sub_nonneg.mpr ((bounds u i).1.trans (bounds u i).2))
    (mul_pos two_pos (lo_pos hg)).le

theorem control {g u : Amounts n} {r : ℝ} (hg : ∀ j, 0 < g j) (hr : width g u ≤ r)
    (j k m : Fin n) : u j - u k ≤ 2 * r * g m := by
  have h := (div_le_iff₀ (mul_pos two_pos (lo_pos hg))).mp hr
  calc
    _ ≤ hi u - lo u := sub_le_sub (bounds u j).2 (bounds u k).1
    _ ≤ r * (2 * lo g) := h
    _ = 2 * r * lo g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bounds g m).1
      (mul_nonneg two_pos.le ((width_pos hg u).trans hr))

end NRTLColumn
open NRTLColumn

def nrtlColumnD (G : Matrix (Fin n) (Fin n) ℝ) :=
  hi (fun i => width (G.transpose i) (G.transpose i))

def nrtlColumnB (τ G : Matrix (Fin n) (Fin n) ℝ) :=
  hi fun i => let f := atShift (G.transpose i) (τ.transpose i)
              max (f (lo (τ.transpose i))) (f (hi (τ.transpose i)))

theorem nrtl_bound_of_column_oscillation (hg : ∀ i j, 0 < G i j) :
    NRTLConvexityBound τ G (nrtlColumnD G) (nrtlColumnB τ G) := by
  let g := G.transpose
  let t := τ.transpose
  have pos (i j : Fin n) : 0 < g i j := hg j i
  have D (i : Fin n) : width (g i) (g i) ≤ nrtlColumnD G :=
    (bounds (fun p => width (g p) (g p)) i).2
  have B (i : Fin n) :
      max (atShift (g i) (t i) (lo (t i))) (atShift (g i) (t i) (hi (t i))) ≤
        nrtlColumnB τ G :=
    (bounds (fun p => max (atShift (g p) (t p) (lo (t p)))
      (atShift (g p) (t p) (hi (t p)))) i).2
  obtain ⟨p⟩ := ‹Nonempty (Fin n)›
  refine ⟨(width_pos (pos p) _).trans (D p),
    (width_pos (pos p) _).trans (max_le_iff.mp (B p)).1,
    fun i => control (pos i) (D i), ?_⟩
  intro i j k l m
  change g i j * (t i j - t i l) - g i k * (t i k - t i l) ≤ 2 * nrtlColumnB τ G * g i m
  obtain ⟨left,right⟩ := max_le_iff.mp (B i)
  obtain ⟨low,high⟩ := bounds (t i) l
  rcases le_total (g i k) (g i j) with h | h
  · unfold atShift at left
    linarith only [control (pos i) left j k m,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr low)]
  · unfold atShift at right
    linarith only [control (pos i) right j k m,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr high)]
