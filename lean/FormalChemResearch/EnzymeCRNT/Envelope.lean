module

public import FormalChemResearch.EnzymeCRNT.NetworkStability
public import FormalChemResearch.EnzymeCRNT.Slope

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

def W₀ (p : Params) :=
  let l := p.e1+p.u2+p.u3
  let m := p.f7+p.x8+p.x9
  l^3*(p.c+p.f10+p.y11+p.y12+m)+m^3*(p.a+p.e4+p.v5+p.v6+l)+
    2*p.e1^2*m^2+2*p.f7^2*(p.u2+p.u3)*(l+p.e1)+p.b10*p.e1^3+p.b4*p.f7^3

def bandPolynomial (p : Params) :=
  (coefficients p).D₀ + W₀ p * (P₆ p - 6*N₆ p)

def Upper (p : Params) := N₆ p ≤ (coefficients p).R (coefficients p).upper

theorem upper_of_band_polynomial {p : Params} (hp : p.Positive)
    (hd : 0 ≤ (G_red p).det) (hlo : P₆ p ≤ 6*N₆ p) (hpoly : 0 ≤ bandPolynomial p) :
    Upper p := by
  obtain ⟨h₁,h₃,h₅,_,hn⟩ := coeff_pos hp
  have h := stable_coeff hp
  have hl := (Sextic.interlace h h₁ h₃ h₅).2.2.1
  have he : N₆ p ≤ (coefficients p).p₆ := by
    rw [constant_term]
    exact sub_nonneg.mp ((determinant_split p) ▸ hd : 0 ≤ P₆ p - N₆ p)
  have hw : 0 ≤ W₀ p := by
    obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
    unfold W₀
    positivity
  apply (coefficients p).upper_bound_D₀ h₁ (Sextic.discriminant_nonneg h h₁)
    (hl.trans_le (hn.le.trans he)) h₅.le _ he
  unfold bandPolynomial at hpoly
  linarith [mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr hlo)]

theorem upper_of_ray_certificate {p : Params} (hp : p.Positive)
    (hcert : 0 ≤ (coefficients p).H (N₆ p) ∨
      (6*N₆ p ≤ P₆ p ∧ 0 ≤ (coefficients p).conditionalH (N₆ p))) : Upper p := by
  obtain ⟨h₁,h₃,h₅,_,hn⟩ := coeff_pos hp
  have h := stable_coeff hp
  have hl := (Sextic.interlace h h₁ h₃ h₅).2.2.1.trans hn
  have hd := Sextic.discriminant_nonneg h h₁
  rcases hcert with e | ⟨e₁,e₂⟩
  · exact (coefficients p).upper_bound _ h₁ hd hl e
  · rw [← constant_term] at e₁
    exact (coefficients p).upper_bound_conditional hn.le h₁ hd hl e₁ e₂
