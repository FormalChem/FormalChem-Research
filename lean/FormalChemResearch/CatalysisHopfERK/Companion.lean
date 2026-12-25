module

public import FormalChemResearch.CatalysisHopfERK.Counterexamples
public import FormalChemResearch.CatalysisHopfERK.Lyapunov4
public import FormalChemResearch.CatalysisHopfERK.Lyapunov5
public import FormalChemResearch.CatalysisHopfERK.Containment

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

/-- The only channels incident to the intermediate are the binding,
reverse and output channels. The last label is always the reverse. -/
def Isolated {c n : ℕ} (N : ReactionNetwork (Fin 3) (Fin c) (Fin (n+1)))
    (f o : Fin (n+1)) : Prop :=
  let r := Fin.last n
  f ≠ o ∧ o ≠ r ∧ f ≠ r ∧ N.source f = N.target r ∧ N.target f = N.source r ∧
  N.source o = N.target f ∧ (∀ j, N.complexVec (N.target f) j = ![0,0,1] j) ∧
  N.complexVec (N.source f) 2 = 0 ∧ N.complexVec (N.target o) 2 = 0 ∧
  ∀ i, i ≠ f → i ≠ o → i ≠ r →
    N.complexVec (N.source i) 2 = 0 ∧ N.complexVec (N.target i) 2 = 0

theorem isolated_examples : Isolated net4 2 1 ∧ Isolated net5 3 2 ∧ Isolated netLV 3 2 := by
  simp [Isolated,net4,net5,netLV,complex3,Fin.forall_fin_succ,Fin.last]

open Filter Topology

theorem Crossing.eigenvalues {r n : ℕ} {N : ReactionNetwork (Fin 3) (Fin n) (Fin r)}
    {reduce : M3 → ℝ[X]} {k : ℝ → Rates (Fin r)} {x : ℝ → V}
    {a b : ℝ → ℝ} {speed : ℝ} (h : Crossing N reduce k x a b speed) :
    ∃ ω : ℝ → ℝ, ω 1 = 1 ∧ DifferentiableAt ℝ ω 1 ∧ HasDerivAt a speed 1 ∧
    ∀ᶠ m in 𝓝 (1 : ℝ), 0 < ω m ∧ ∀ sign : ℝ, sign^2 = 1 →
      ((reduce (massActionJac N (k m) (x m))).map Complex.ofRealHom).IsRoot
        ((a m : ℂ) + sign*ω m*Complex.I) := by
  let ω := fun m => Real.sqrt (b m - a m^2)
  have db := h.smooth.2.2
  have da := h.transverse.differentiableAt
  refine ⟨ω,by norm_num [ω,h.base,h.unit],?_,h.transverse,?_⟩
  · exact (db.sub (da.pow 2)).sqrt (by norm_num [h.unit,h.base])
  filter_upwards [h.family] with m hm
  obtain ⟨_,_,hd,q,_,eq⟩ := hm
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr hd),?_⟩
  intro sign hs
  have hw : ω m ^ 2 = b m-a m^2 := Real.sq_sqrt (sub_nonneg.mpr hd.le)
  rw [eq]
  rw [Polynomial.map_mul,Polynomial.IsRoot.def,Polynomial.eval_mul]
  apply mul_eq_zero_of_right
  apply Complex.ext <;> norm_num [mono2,pow_two,Complex.mul_re,Complex.mul_im]
  linear_combination -(ω m)^2 * hs - hw
  ring

end CatalysisHopfERK.FeliuKaihnsa
