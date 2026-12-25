module

public import FormalChemResearch.EnzymeCRNT.HermiteBiehler
public import FormalChemResearch.EnzymeCRNT.Homotopy
public import FormalChemResearch.EnzymeCRNT.Power

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

theorem coeff_pos {p : Params} (hp : p.Positive) :
    0 < (coefficients p).c₁ ∧ 0 < (coefficients p).c₃ ∧ 0 < (coefficients p).p₅ ∧
    0 < N₅ p ∧ 0 < N₆ p := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  simp only [coefficients,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.T₀,
    Branch.ell,leftBranch,rightBranch,N₅,N₆,L₁,L₂]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem stable_coeff {p : Params} (hp : p.Positive) : (coefficients p).Stable := by
  intro s hs
  rw [← gPlus_eval]
  exact vassena_gPlus_hurwitz_stable hp hs

theorem imaginary_exclusion {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    (hg : 0 < (coefficients p).gap)
    (hs : P₆ p * N₅ p < (coefficients p).p₅ * N₆ p)
    (hu : N₆ p ≤ (coefficients p).R (coefficients p).upper)
    (s : ℂ) (hz : s.re = 0) (hn : s ≠ 0) : characteristic (G_red p) s ≠ 0 := by
  obtain ⟨h₁,h₃,h₅,hm,hN⟩ := coeff_pos hp
  have h := stable_coeff hp
  obtain ⟨hl,he,hr,_⟩ := Sextic.interlace h h₁ h₃ h₅
  have hpos : 0 < s.im^2 := sq_pos_of_ne_zero (by
    intro e
    exact hn (Complex.ext hz e))
  have eq : s = s.im * Complex.I := by apply Complex.ext <;> simp [hz]
  intro hzero
  have hi := imaginary_eval p s.im
  rw [← eq,hzero] at hi
  have hq := congrArg Complex.im hi
  have hv := congrArg Complex.re hi
  simp at hq hv
  rw [determinant_split] at hd
  rw [← constant_term] at hd hs
  apply (coefficients p).no_imaginary_frequency h₁ (Sextic.discriminant_nonneg h h₁)
    hl he hr hg hN hm (sub_pos.mp hd).le hs hu hpos
  · exact sub_eq_zero.mp (hq.resolve_left (by
      intro e; simp [e] at hpos))
  · exact sub_eq_zero.mp hv.symm

def StabilityClaim := ∀ p : Params, p.Positive → 0 < (G_red p).det → Hurwitz (G_red p)

theorem stability_reduction
    (gap : ∀ p : Params, p.Positive → 0 < (coefficients p).gap)
    (slope : ∀ p : Params, p.Positive → P₆ p * N₅ p < (coefficients p).p₅ * N₆ p)
    (upper : ∀ p : Params, p.Positive → 0 ≤ (G_red p).det →
      N₆ p ≤ (coefficients p).R (coefficients p).upper) : StabilityClaim := by
  intro p hp hd
  exact hurwitz_of_no_imaginary (fun q h e =>
    imaginary_exclusion h e (gap q h) (slope q h) (upper q h e.le)) hp hd
