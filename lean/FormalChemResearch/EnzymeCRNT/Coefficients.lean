module

public import FormalChemResearch.EnzymeCRNT.Spectrum

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

namespace Branch

variable (D : Branch)
def A := D.ell + D.f + D.g
def B := D.a*D.v + D.f*D.ell + D.g*(D.a+D.b+D.v)
def C := (D.f+D.g)*D.a*D.v
def E := (D.a+D.e)*D.v
def F := D.a*D.v
def T₀ := D.f*D.ell + D.g*(D.b+D.v)

theorem expand_h (z : ℂ) : D.h z = z^3+D.A*z^2+D.B*z+D.C := by
  simp only [h,p,A,B,C,ell,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem expand_p (z : ℂ) : D.p z = z^2+D.ell*z+D.F := by
  simp only [p,F,Complex.ofReal_mul]
  ring

theorem expand_k (z : ℂ) : D.k z = z^2+D.ell*z+D.E := by
  simp only [k,p,E,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem expand_t (z : ℂ) : D.t z = z^2+D.A*z+D.T₀ := by
  simp only [t,A,T₀,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end Branch

def coefficients (p : Params) : Sextic :=
  let L := leftBranch p
  let R := rightBranch p
  let b := p.b4
  let d := p.b10
  let v := b*p.v6
  let y := d*p.y12
  ⟨L.A+R.A+b+d,
   L.B+R.B+L.A*R.A+b*(L.ell+R.A)+d*(R.ell+L.A)+v+y,
   L.C+R.C+L.B*R.A+L.A*R.B+b*(L.E+L.ell*R.A+R.B)+d*(R.E+R.ell*L.A+L.B)+
     v*(L.ell+R.A)+y*(R.ell+L.A),
   L.C*R.A+L.A*R.C+L.B*R.B+b*(L.E*R.A+L.ell*R.B+R.C)+d*(R.E*L.A+R.ell*L.B+L.C)+
     v*(L.F+L.ell*R.A+R.T₀)+y*(R.F+R.ell*L.A+L.T₀),
   L.C*R.B+L.B*R.C+b*(L.E*R.B+L.ell*R.C)+d*(R.E*L.B+R.ell*L.C)+
     v*(L.F*R.A+L.ell*R.T₀)+y*(R.F*L.A+R.ell*L.T₀),
   L.C*R.C+b*L.E*R.C+d*R.E*L.C+v*L.F*R.T₀+y*R.F*L.T₀⟩

def Sextic.eval (c : Sextic) (s : ℂ) :=
  s^6 + c.c₁*s^5 + c.c₂*s^4 + c.c₃*s^3 + c.c₄*s^2 + c.p₅*s + c.p₆

set_option maxHeartbeats 1500000 in
theorem gPlus_eval (p : Params) (s : ℂ) : gPlus p s = (coefficients p).eval s := by
  simp only [gPlus,combine,Branch.expand_h,Branch.expand_p,Branch.expand_k,Branch.expand_t,
    Sextic.eval,coefficients,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem constant_term (p : Params) : (coefficients p).p₆ = P₆ p := by
  simp only [coefficients,P₆,Branch.C,Branch.E,Branch.F,Branch.T₀,Branch.ell,leftBranch,
    rightBranch,L₁,L₂]
  ring

theorem imaginary_eval (p : Params) (w : ℝ) :
    characteristic (G_red p) (w * Complex.I) =
      (((coefficients p).R (w^2) - N₆ p : ℝ) : ℂ) +
      (w * ((coefficients p).Q (w^2) - N₅ p) : ℝ) * Complex.I := by
  rw [characteristic_split,gPlus_eval]
  apply Complex.ext <;>
    simp [Sextic.eval,Sextic.R,Sextic.Q,pow_succ] <;> ring
