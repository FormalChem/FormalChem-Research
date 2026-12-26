module

public import FormalChemResearch.EnzymeCRNT.GapCheck
public import FormalChemResearch.EnzymeCRNT.HornerSound
public import FormalChemResearch.EnzymeCRNT.Slope

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

def inputs (p : Params) : ℕ → ℝ
  | 0 => p.a
  | 1 => p.b4
  | 2 => p.b10
  | 3 => p.c
  | 4 => p.e1
  | 5 => p.e4
  | 6 => p.f7
  | 7 => p.f10
  | 8 => p.u2
  | 9 => p.u3
  | 10 => p.v5
  | 11 => p.v6
  | 12 => p.x8
  | 13 => p.x9
  | 14 => p.y11
  | 15 => p.y12
  | _ => 1

theorem inputs_positive {p : Params} (hp : p.Positive) : ∀ i, 0 < inputs p i := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  intro i
  unfold inputs
  split <;> first | assumption | exact zero_lt_one

theorem gap_eval (p : Params) : value (inputs p) gap = (coefficients p).gap := by
  simp only [gap,c₁,c₂,c₃,c₄,Side.A,Side.B,Side.C,Side.E,Side.F,Side.T,Side.ell,
    left,right,add_value,sub_value,mul_value,X_value,inputs,Sextic.gap,Sextic.Δ,
    coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,
    Branch.T₀,Branch.ell,pow_two]

theorem coefficient_gap {p : Params} (hp : p.Positive) : 0 < (coefficients p).gap := by
  rw [← gap_eval]
  exact (sound _ (inputs_positive hp) gap gap_check.1).2 gap_check.2

theorem hurwitz_of_upper_bound
    (upper : ∀ p : Params, p.Positive → 0 ≤ (G_red p).det →
      N₆ p ≤ (coefficients p).R (coefficients p).upper) : StabilityClaim :=
  stability_reduction (fun _ => coefficient_gap) (fun _ => slope_inequality) upper
