module

public import FormalChemResearch.FancherHorowitz.MarkovTree
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree Chemlib.Dynamics.DetailedBalance
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E]

def response (W d : E → ℝ) (r : V) :=
  (∑ T ∈ trees G r, massOf W T * cost d T) / treeSum G W r

def flux (W : E → ℝ) (e : E) := treeSum G W (G.tail e) * W e

omit [Fintype E] in
theorem weight_deriv (W : ℝ → E → ℝ) (d : E → ℝ) (t : ℝ)
    (hw : ∀ e, HasDerivAt (fun x => W x e) (W t e * d e) t) (T : Finset E) :
    HasDerivAt (fun x => massOf (W x) T) (massOf (W t) T * cost d T) t := by
  induction T using Finset.induction_on with
  | empty => simp [massOf, cost, hasDerivAt_const]
  | @insert e T he ih =>
    simp only [massOf, cost, prod_insert he, sum_insert he]
    convert (hw e).mul ih using 1
    · rfl
    unfold massOf cost
    ring

theorem tree_deriv (hs : Strong G) (W : ℝ → E → ℝ) (d : E → ℝ) (t : ℝ)
    (hp : ∀ e, 0 < W t e)
    (hw : ∀ e, HasDerivAt (fun x => W x e) (W t e * d e) t) (r : V) :
    HasDerivAt (fun x => treeSum G (W x) r)
      (treeSum G (W t) r * response G (W t) d r) t := by
  rw [response, mul_div_cancel₀ _ (treeSum_pos G hs _ hp r).ne']
  exact HasDerivAt.fun_sum fun T _ => weight_deriv W d t hw T

theorem tree_flux (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W : E → ℝ) (hp : ∀ e, 0 < W e) : Circulation G (flux G W) :=
  ⟨fun e => mul_nonneg (treeSum_pos G hs W hp _).le (hp e).le, kirchhoff G hl W⟩

theorem tree_adjoint (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (v : V → ℝ) :
    flux G W ⬝ᵥ gap G v d (response G W d) = 0 := by
  let R (x : ℝ) (e : E) := W e + x * (W e * d e)
  have hr : R 0 = W := by ext; simp [R]
  have hw (e : E) : HasDerivAt (fun x => R x e) (R 0 e * d e) 0 := by
    rw [hr]
    simpa [R] using (((hasDerivAt_id' (0 : ℝ)).mul_const (W e * d e)).const_add (W e))
  have h := adjoint_trilinear G (fun x => treeSum G (R x)) R 0
    (response G (R 0) d) v d (tree_deriv G hs R d 0 (hr.symm ▸ hp) hw) hw
    (fun x => kirchhoff G hl (R x) v)
  rw [hr] at h
  exact h

variable [Fintype V] [Nonempty V]

def total (W : E → ℝ) := ∑ r, treeSum G W r
def law (W : E → ℝ) (r : V) := treeSum G W r / total G W

theorem total_pos (hs : Strong G) (W : E → ℝ) (hp : ∀ e, 0 < W e) : 0 < total G W :=
  sum_pos (fun r _ => treeSum_pos G hs W hp r) univ_nonempty

theorem log_response (hs : Strong G) (W : ℝ → E → ℝ) (d : E → ℝ) (t : ℝ)
    (hp : ∀ e, 0 < W t e)
    (hw : ∀ e, HasDerivAt (fun x => W x e) (W t e * d e) t) (r : V) :
    HasDerivAt (fun x => Real.log (law G (W x) r))
      (center (law G (W t)) (response G (W t) d) r) t := by
  have h := tree_deriv G hs W d t hp hw
  have ha := (treeSum_pos G hs _ hp r).ne'
  have hb := (total_pos G hs _ hp).ne'
  have hd : HasDerivAt (fun x => total G (W x))
      (∑ i, treeSum G (W t) i * response G (W t) d i) t := HasDerivAt.fun_sum fun i _ => h i
  convert ((h r).div hd hb).log (div_ne_zero ha hb) using 1
  · rfl
  simp only [Pi.div_apply, center, law, dotProduct, div_mul_eq_mul_div, ← sum_div]
  field_simp

def generator (W : E → ℝ) : Matrix V V ℝ :=
  of fun i j => ∑ e, (if G.tail e = i then W e else 0) *
    ((if G.head e = j then 1 else 0) - (if G.tail e = j then 1 else 0))

omit [Nonempty V] in
theorem generator_valid (W : E → ℝ) (hp : ∀ e, 0 < W e) :
    IsGenerator (generator G W) := by
  constructor
  · intro i
    simp only [generator, of_apply]
    rw [sum_comm]
    simp [← mul_sum, sum_sub_distrib]
  intro i j hij
  apply sum_nonneg
  intro e _
  by_cases h : G.tail e = i
  · simp [h, hij]
    split <;> simp [le_of_lt (hp e)]
  simp [h]

theorem stationary (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W : E → ℝ) (hp : ∀ e, 0 < W e) : StationaryDistribution (generator G W) (law G W) := by
  have ht := total_pos G hs W hp
  refine ⟨fun i => div_pos (treeSum_pos G hs W hp i) ht, ?_, ?_⟩
  · simp only [law, ← sum_div]
    exact div_self ht.ne'
  ext j
  have h := kirchhoff G hl W (fun i => if i = j then 1 else 0)
  simp only [vecMul, dotProduct, generator, of_apply, mul_sum, Pi.zero_apply]
  rw [sum_comm]
  calc
    _ = -(∑ e, treeSum G W (G.tail e) * W e *
        dropAcross G (fun i => if i = j then 1 else 0) e) / total G W := by
      rw [← sum_neg_distrib, sum_div]
      apply sum_congr rfl
      intro e _
      simp [← mul_assoc, law, mul_ite, dropAcross]
      ring
    _ = 0 := by rw [show ∑ e, treeSum G W (G.tail e) * W e *
        dropAcross G (fun i => if i = j then 1 else 0) e = 0 from h, neg_zero, zero_div]

end FormalChemResearch.FancherHorowitz
