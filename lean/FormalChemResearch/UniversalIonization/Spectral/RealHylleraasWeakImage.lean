module

public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasWeakImage.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hylleraas
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {g : X → ℂ} {dg : K → X → ℂ}
variable {f y : X → ℝ} {d : K → X → ℝ}
attribute [local irreducible] graphComponent graphNuclear graphPair fermionGraphValue
  coulombFormOperator graphFormVector formEnergy
private theorem trace_radius (i : Fin 2) {x : X} (hx : Regular x) :
    lap (radius i).grad x = 2 / ‖x i‖ := by
  have he (k : K) : D k (dr i k) x =
      if k.1 = i then (1-unit (x k.1) k.2 ^ 2) / ‖x k.1‖ else 0 := by
    by_cases hi : k.1 = i
    · unfold dr ds
      simp only [hi,↓reduceIte]
      have h := (radial_D (electronProjection i) k 1
        (by simp [dir,direction,electronProjection,hi]) (x := x) (hx.ne i)).2
      rw [one_mul] at h
      exact h
    unfold dr
    simp only [hi,↓reduceIte]
    exact D_const k (EventuallyEq.refl _ _)
  change lap (dr i) x = _
  simp only [lap,he,Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases i <;> simp [radial_trace hx.1,radial_trace hx.2.1]

private theorem nuclear_weighted (i : Fin 2) (p : Profile) :
    Weighted ((radius i).eval p) (fun x => p.e * ‖x i‖) := by
  apply eval_weighted
  · fin_cases i
    · exact slow_r
    · exact slow_q
  · intro k
    change Slow (dr i k)
    by_cases h : k.1 = i
    · unfold dr
      simp only [h,↓reduceIte]
      exact slow_ds k
    unfold dr
    simp only [h,↓reduceIte]
    exact Slow.const _
  have hi : Slow (fun x : X => V x / ‖x i‖) := by
    fin_cases i
    · exact V_r
    · exact V_q
  refine ((Slow.const 2).mul hi).replace fun x => ?_
  by_cases hx : Regular x
  · rw [trace_radius i hx];ring
  simp [V_zero hx]

private theorem pair_weighted (k : ℕ) :
    Weighted (U12.eval ⟨k,0,1⟩) (fun _ => 0) := by
  have hl : Slow (fun x => V x * lap du x) := by
    refine ((Slow.const 4).mul V_u).replace fun x => ?_
    by_cases hx : Regular x
    · rw [(traces hx).2.2];ring
    simp [V_zero hx]
  simpa only [zero_mul] using eval_weighted U12 ⟨k,0,1⟩ slow_u slow_du hl

def ordered (i j k : ℕ) (a b : ℝ) :=
  (((radius 0).eval ⟨i,a,1⟩).mul ((radius 1).eval ⟨j,b,1⟩)).mul (U12.eval ⟨k,0,1⟩)

theorem ordered_val (i j k : ℕ) (a b : ℝ) (x : X) :
    (ordered i j k a b).val x = ‖x 0‖^i * ‖x 1‖^j * ‖x 0 - x 1‖^k *
      Real.exp (-a * ‖x 0‖ - b * ‖x 1‖) := by
  simp only [ordered,Field.mul,Field.eval,Profile.v,radialPrimitive,radius,U12,u,
    neg_zero,zero_mul,Real.exp_zero,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem ordered_solution (i j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let F := ordered i j k a b
    Solution F.val F.hamiltonian F.grad := by
  apply (((nuclear_weighted 0 ⟨i,a,1⟩).mul (nuclear_weighted 1 ⟨j,b,1⟩)).mul
    (pair_weighted k)).solution (lt_min ha hb)
  intro x
  change min a b * (‖x 0‖ + ‖x 1‖) ≤ a * ‖x 0‖ + b * ‖x 1‖ + 0
  rw [mul_add,add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

abbrev swapX := permuteConfiguration heSpinSwap
def swapK : K ≃ K := Equiv.prodCongr heSpinSwap.symm (Equiv.refl _)

private theorem swap_regular {x : X} (hx : Regular x) : Regular (swapX x) := by
  have hh := sub_ne_zero.mp hx.2.2
  simpa [Regular,swapX,heSpinSwap] using And.intro hx.2.1
    (And.intro hx.1 (sub_ne_zero.mpr hh.symm))

private theorem D_swap (k : K) (p : X → ℝ) (x : X) :
    D k (p ∘ swapX) x = D (swapK k) p (swapX x) := by
  have he : swapX (dir k) = dir (swapK k) := sectorDirections_permute heSpinSwap k
  simp only [D,lineDeriv,Function.comp_apply,map_add,map_smul,he]

theorem Solution.swap (h : Solution f y d) :
    Solution (f ∘ swapX) (y ∘ swapX) (fun k => d (swapK k) ∘ swapX) := by
  have mp := permuteConfiguration_preserving heSpinSwap
  refine ⟨h.mem.comp_measurePreserving mp,fun k => (h.grad (swapK k)).comp_measurePreserving mp,
    h.out.comp_measurePreserving mp,
    fun x hx => (h.smooth _ (swap_regular hx)).comp x swapX.contDiff.contDiffAt,
    fun k x hx => (h.smoothGrad _ _ (swap_regular hx)).comp x swapX.contDiff.contDiffAt,
    fun k x hx => (D_swap k f x).trans (h.deriv _ _ (swap_regular hx)),?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae h.eq] with x hx
  have hv : potential (swapX x) = potential x := by
    simp only [potential,swapX,permuteConfiguration_apply,Function.comp_apply,heSpinSwap,
      Equiv.swap_apply_left,Equiv.swap_apply_right,norm_sub_rev (x 1)]
    ring
  have he : lap (fun k => d (swapK k) ∘ swapX) x = lap d (swapX x) := by
    simp only [lap,D_swap]
    exact Equiv.sum_comp swapK (fun j => D j (d j) (swapX x))
  rw [he,← hv]
  exact hx

theorem symmetrize (p : X → ℝ) : Symm (fun x => p x + p (swapX x)) := by
  intro x
  simp [swapX,Function.comp_def,heSpinSwap,add_comm]

theorem ordered_singlet_weakImage (i j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let F := ordered i j k a b
    let h := (ordered_solution i j k ha hb).add (ordered_solution i j k ha hb).swap
    HeWeakImage (h.graph (symmetrize F.val)) (singlet h.out (symmetrize F.hamiltonian)) := by
  exact ((ordered_solution i j k ha hb).add (ordered_solution i j k ha hb).swap).weakImage _ _

end
end AtomicIonization.Unconditional.Hylleraas
