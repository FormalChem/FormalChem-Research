module

public import FormalChemResearch.EnzymeCRNT.BandData
public import FormalChemResearch.EnzymeCRNT.Envelope
public import FormalChemResearch.EnzymeCRNT.Gap

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

theorem band_value (p : Params) : value (inputs p) band = bandPolynomial p := by
  have h₁ : value (inputs p) c₁ = (coefficients p).c₁ := by
    simp only [c₁,Side.A,Side.ell,left,right,add_value,X_value,inputs,
      coefficients,leftBranch,rightBranch,Branch.A,Branch.ell]
  have h₂ : value (inputs p) c₂ = (coefficients p).c₂ := by
    simp only [c₂,Side.A,Side.B,Side.ell,left,right,add_value,mul_value,X_value,inputs,
      coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.ell]
  have h₃ : value (inputs p) c₃ = (coefficients p).c₃ := by
    simp only [c₃,Side.A,Side.B,Side.C,Side.E,Side.ell,left,right,add_value,mul_value,X_value,
      inputs,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.ell]
  have h₄ : value (inputs p) c₄ = (coefficients p).c₄ := by
    simp only [c₄,Side.A,Side.B,Side.C,Side.E,Side.F,Side.T,Side.ell,
      left,right,add_value,mul_value,X_value,inputs,coefficients,leftBranch,rightBranch,
      Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.T₀,Branch.ell]
  have h₅ : value (inputs p) p₅ = (coefficients p).p₅ := by
    simp only [p₅,Side.A,Side.B,Side.C,Side.E,Side.F,Side.T,Side.ell,
      left,right,add_value,mul_value,X_value,inputs,coefficients,leftBranch,rightBranch,
      Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.T₀,Branch.ell]
  have h₆ : value (inputs p) p₆ = P₆ p := by
    rw [← constant_term]
    simp only [p₆,Side.C,Side.E,Side.F,Side.T,Side.ell,
      left,right,add_value,mul_value,X_value,inputs,coefficients,leftBranch,rightBranch,
      Branch.C,Branch.E,Branch.F,Branch.T₀,Branch.ell]
  have hn : value (inputs p) n₆ = N₆ p := by
    simp only [n₆,Side.ell,left,right,add_value,mul_value,X_value,inputs,N₆,L₁,L₂]
  have hw : value (inputs p) multiplier = W₀ p := by
    simp only [multiplier,add_value,mul_value,X_value,inputs,W₀,value]
    push_cast
    ring
  simp only [band,add_value,sub_value,mul_value,h₁,h₂,h₃,h₄,h₅,h₆,hn,hw,value,
    bandPolynomial,Sextic.D₀,Sextic.gap,Sextic.Δ]
  push_cast
  ring

theorem upper_of_tree_check (cert : band.nonneg = true) {p : Params} (hp : p.Positive)
    (hd : 0 ≤ (G_red p).det) (hlo : P₆ p ≤ 6*N₆ p) : Upper p := by
  apply upper_of_band_polynomial hp hd hlo
  rw [← band_value]
  exact (sound _ (inputs_positive hp) band cert).1
