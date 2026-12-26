module

public import FormalChemResearch.LowerEndotacticPersistence.Regime

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter MeasureTheory LowerEndotacticPersistence.Affine
open scoped Classical
variable {n : ℕ} {R L : Type*} [Fintype R] {N : Network (Fin n) R} {cl : R → L}

theorem Regime.solution_iff (G : Regime N cl) (k : ℝ → R → ℝ) (x : ℝ → Vec n) :
    G.kinetic.Solution k x ↔
      G.imageNetwork.Solution (fun t => G.mergedRate (k t)) (fun t => G.D * x t) := by
  constructor
  · intro hx
    refine ⟨fun t ht i => mul_pos (G.pos i) (hx.pos t ht i),
      fun T hT i => (hx.ac T hT i).const_mul _,?_⟩
    filter_upwards [hx.ode] with t ht ht0
    rw [G.fiber_sum _ (hx.pos t ht0.le)]
    exact hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp (ht ht0) i).const_mul _
  intro hz
  have pos (t) (ht : 0 ≤ t) (i) : 0 < x t i :=
    pos_of_mul_pos_right (hz.pos t ht i) (G.pos i).le
  refine ⟨pos,?_,?_⟩
  · intro T hT i
    simpa only [Pi.mul_apply,inv_mul_cancel_left₀ (G.pos i).ne'] using
      (hz.ac T hT i).const_mul (G.D i)⁻¹
  filter_upwards [hz.ode] with t ht ht0
  specialize ht ht0
  rw [G.fiber_sum _ (pos t ht0.le)] at ht
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Pi.mul_apply,inv_mul_cancel_left₀ (G.pos i).ne'] using
    (hasDerivAt_pi.mp ht i).const_mul (G.D i)⁻¹

def Uniform (N : Network (Fin n) R) :=
  ∀ a b M δ : ℝ, 0 < a → a ≤ b → 0 < M → 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℝ → R → ℝ) (x : ℝ → Vec n), RateBox a b k →
    N.Solution k x → (∀ i, δ ≤ x 0 i) → (∀ t ≥ 0, ∀ i, x t i ≤ M) →
    ∀ t ≥ 0, ∀ i, ε ≤ x t i

theorem gmas_regime2A_linkage_persistence (G : Regime N cl) (hc : Classwise N cl) :
    Uniform G.kinetic := by
  intro a b M δ ha hab hM hδ
  obtain ⟨u,v,hu,_,box⟩ := G.rate_transfer ha hab
  obtain ⟨l,B,hl,hB,bd⟩ := finite_box G.D G.pos
  have hp := hl.trans_le hB
  obtain ⟨η,hη,bound⟩ := uniform_persistence_of_lowerEndotactic_caratheodory
    G.imageNetwork (G.lowerEndotactic hc) (b := v) hu (mul_pos hp hM) (mul_pos hl hδ)
  refine ⟨η/B,div_pos hη hp,?_⟩
  intro k x hk hx init up t ht i
  have lb := bound _ _ (box k hk) ((G.solution_iff k x).mp hx)
    (fun j => mul_le_mul (bd j).1 (init j) hδ.le (G.pos j).le)
    (fun s hs j => mul_le_mul (bd j).2 (up s hs j) (hx.pos s hs j).le hp.le) t ht i
  rw [div_le_iff₀ hp,mul_comm]
  exact lb.trans (mul_le_mul_of_nonneg_right (bd i).2 (hx.pos t ht i).le)

theorem gmas_regime2A_global_persistence (G : Regime N (fun _ => ())) (hN : N.IsLowerEndotactic) :
    Uniform G.kinetic := gmas_regime2A_linkage_persistence G (single_class.mpr hN)

namespace Inhibitory
def net : Network (Fin 3) (Fin 5) where
  src := ![![1,0,0],![2,0,0],![1,1,0],![1,0,1],![0,1,2]]
  dst := ![![2,0,0],![1,1,0],![1,0,0],![0,1,2],![1,0,1]]

def group : Fin 5 → Fin 2 := ![0,0,0,1,1]
def data2A : Regime net group where
  D := ![3/2,7/10,2]
  α := ![1/2,9/5]
  c := ![![0,0,-2/5],![3/10,-1/5,0]]
  pos := by intro i; fin_cases i <;> norm_num
  scale := by intro i; fin_cases i <;> norm_num

theorem classwise : Classwise net group := by
  intro w hw e he
  have h0 := hw 0
  have h1 := hw 1
  simp only [Pi.zero_apply] at h0 h1
  fin_cases e <;> norm_num [Network.change,net,group,dotProduct,Fin.sum_univ_succ,
    Fin.exists_fin_succ] at he ⊢ <;> grind

theorem gmas_regime2A_3D_example :
    data2A.order 0 2 = -2/5 ∧ data2A.order 3 1 = -1/5 ∧ Uniform data2A.kinetic := by
  refine ⟨?_,?_,gmas_regime2A_linkage_persistence data2A classwise⟩ <;>
    norm_num [Regime.order,Regime.transform,data2A,group,net]

end Inhibitory
end LowerEndotacticPersistence
