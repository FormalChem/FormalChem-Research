module

public import FormalChemResearch.FancherHorowitz.Circulation
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz

open Matrix Finset Chemlib.Foundations.MatrixTree
open Chemlib.Dynamics.DetailedBalance FormalChem.Composition.MarkovComposition
open Chemlib.StatisticalMechanics.BoltzmannGibbs

variable {V E I : Type} [Fintype E] (G : Graph V E)

/-- Differentiate weak stationarity. A can be normalized or unnormalized.
No reversibility or division by a flux is required. -/
theorem adjoint_trilinear (A : ℝ → V → ℝ) (W : ℝ → E → ℝ) (t : ℝ)
    (F v : V → ℝ) (d : E → ℝ)
    (ha : ∀ a, HasDerivAt (fun x => A x a) (A t a * F a) t)
    (hw : ∀ e, HasDerivAt (fun x => W x e) (W t e * d e) t)
    (hs : ∀ x, (fun e => A x (G.tail e) * W x e) ⬝ᵥ dropAcross G v = 0) :
    (fun e => A t (G.tail e) * W t e) ⬝ᵥ gap G v d F = 0 := by
  have h := HasDerivAt.fun_sum (u := univ) (fun e _ =>
    ((ha (G.tail e)).mul (hw e)).mul_const (dropAcross G v e))
  have he : (fun x => ∑ e, A x (G.tail e) * W x e * dropAcross G v e) =
      (fun _ : ℝ => (0 : ℝ)) := funext hs
  simp only [Pi.mul_apply] at h
  rw [he] at h
  refine Eq.trans ?_ (h.unique (hasDerivAt_const t 0))
  apply sum_congr rfl
  intro e _
  simp only [gap]
  ring

theorem energy_identity (q : E → ℝ) (F g v : V → ℝ) (d : E → ℝ)
    (h : q ⬝ᵥ gap G v d F = 0) :
    ∑ e, q e * dropAcross G v e * (g (G.tail e) - F (G.tail e)) =
      q ⬝ᵥ gap G v d g := by
  conv_rhs => rw [← sub_zero (q ⬝ᵥ _), ← h, dotProduct, dotProduct, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [gap]
  ring

variable [Fintype V]

def center (π x : V → ℝ) (a : V) := x a - π ⬝ᵥ x

def ConjectureC (π F : V → ℝ) (g : I → V → ℝ) : Prop :=
  center π F ∈ convexHull ℝ (Set.range fun i => center π (g i))

def observable (π Q : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (fun a => π a * Q a) ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem conjectureC_iff_eq8 [Fintype I] (π F : V → ℝ) (g : I → V → ℝ)
    (hp : ∀ a, 0 < π a) :
    ConjectureC π F g ↔ ∀ Q, ∃ i,
      observable π Q (center π F) ≤ observable π Q (center π (g i)) := by
  classical
  constructor
  · intro h Q
    by_contra! hn
    let L := observable π Q
    have sub : Set.range (fun i => center π (g i)) ⊆
        {x | L x < L (center π F)} := by
      rintro _ ⟨i, rfl⟩
      exact hn i
    exact lt_irrefl (L (center π F)) (convexHull_min sub (convex_halfSpace_lt L.isLinear _) h)
  intro h
  by_contra hn
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
    (show center π F ∉ convexHull ℝ (Set.range fun i => center π (g i)) from hn)
  let Q (a : V) := f (Pi.single a 1) / π a
  have rep (x : V → ℝ) : observable π Q x = f x := by
    have he : (∑ i, x i • (Pi.single i 1 : V → ℝ)) = x := by
      ext j
      simp [Pi.single_apply]
    calc
      _ = f (∑ i, x i • (Pi.single i 1 : V → ℝ)) := by
        change ∑ i, π i * Q i * x i = _
        simp [Q, map_sum, mul_div_cancel₀ _ (hp _).ne', mul_comm]
      _ = _ := congrArg f he
  obtain ⟨i, hi⟩ := h Q
  rw [rep, rep] at hi
  exact (not_lt.mpr hi) ((hu _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans hf)

/-- Empty boundary currents recover the normalized closed process. -/
theorem reversible_steady (M : Process Empty Empty) (π μ : M.State → ℝ)
    (hm : ModelAssumptions M.Q π) (hn : ∑ i, μ i = 1)
    (hs : Steady M μ 0 0) : μ = π ∧ StationaryDistribution M.Q μ := by
  have hz : μ ᵥ* M.Q = 0 := by simpa [Steady, push] using hs
  have eq := stationary_unique hm hn hz
  exact ⟨eq, fun i => eq.symm ▸ hm.positive i, hn, hz⟩

theorem gibbs_edge_balance [Nonempty V] (β : ℝ) (H : V → ℝ) (hb : 0 < β)
    (Q : Matrix V V ℝ)
    (h : ∀ i j, Q j i = Real.exp (-(β * (H i - H j))) * Q i j) :
    IsDetailedBalanced Q (boltz β H) := by
  intro i j
  rw [h i j, ← boltz_ratio β H hb, ← mul_assoc, mul_div_cancel₀ _ (boltz_pos β H hb j).ne']

end FormalChemResearch.FancherHorowitz
