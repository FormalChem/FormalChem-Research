module

public import FormalChemResearch.EnzymeCRNT.StabilityReduction

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

structure Branch.Bounds (D : Branch) : Prop where
  l : 0 < D.ell
  a : 0 < D.A
  b : 0 < D.B
  c : 0 < D.C
  e : 0 < D.E
  f : 0 < D.F
  t : 0 < D.T₀
  lc : 0 < D.ell*D.B-D.C
  le : 0 < D.ell^2-D.E
  lf : 0 < D.ell^2-D.F
  lt : 0 < D.ell*D.A-D.T₀

theorem Branch.bounds {D : Branch} (h : D.Positive) : D.Bounds := by
  obtain ⟨a,e,b,v,g,f⟩ := h
  constructor <;> simp only [A,B,C,E,F,T₀,ell] <;> ring_nf <;> positivity

theorem slope_inequality {p : Params} (hp : p.Positive) :
    P₆ p * N₅ p < (coefficients p).p₅ * N₆ p := by
  have h₅ := (coeff_pos hp).2.2.1
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  let L := leftBranch p
  let R := rightBranch p
  have hL : L.Positive := ⟨a,e.le,u.le,w,g.le,add_pos v z⟩
  have hR : R.Positive := ⟨c,f.le,r.le,t,l.le,add_pos y q⟩
  obtain ⟨ll,la,lb,lc,le,lf,lt,l₁,l₂,l₃,l₄⟩ := Branch.bounds hL
  obtain ⟨rl,ra,rb,rc,re,rf,rt,r₁,r₂,r₃,r₄⟩ := Branch.bounds hR
  have hl : 0 < L.ell*(coefficients p).p₅ - P₆ p := by
    rw [← constant_term]
    have eq : L.ell*(coefficients p).p₅ - (coefficients p).p₆ =
        L.ell*L.C*R.B + (L.ell*L.B-L.C)*R.C +
        p.b4*(L.ell*L.E*R.B+(L.ell^2-L.E)*R.C) +
        p.b10*(R.E*(L.ell*L.B-L.C)+R.ell*L.ell*L.C) +
        p.b4*p.v6*(L.ell*L.F*R.A+(L.ell^2-L.F)*R.T₀) +
        p.b10*p.y12*(R.F*(L.ell*L.A-L.T₀)+R.ell*L.ell*L.T₀) := by
      simp only [coefficients,L,R]
      ring
    rw [eq]
    positivity
  have hr : 0 < R.ell*(coefficients p).p₅ - P₆ p := by
    rw [← constant_term]
    have eq : R.ell*(coefficients p).p₅ - (coefficients p).p₆ =
        R.ell*R.C*L.B + (R.ell*R.B-R.C)*L.C +
        p.b10*(R.ell*R.E*L.B+(R.ell^2-R.E)*L.C) +
        p.b4*(L.E*(R.ell*R.B-R.C)+L.ell*R.ell*R.C) +
        p.b10*p.y12*(R.ell*R.F*L.A+(R.ell^2-R.F)*L.T₀) +
        p.b4*p.v6*(L.F*(R.ell*R.A-R.T₀)+L.ell*R.ell*R.T₀) := by
      simp only [coefficients,L,R]
      ring
    rw [eq]
    positivity
  rw [← sub_pos]
  have eq : (coefficients p).p₅ * N₆ p - P₆ p * N₅ p =
      p.v6*p.y12*((L.ell*(coefficients p).p₅-P₆ p)*p.b4*p.c*p.f10 +
        (R.ell*(coefficients p).p₅-P₆ p)*p.a*p.b10*p.e4 +
        (coefficients p).p₅*p.a*p.c*p.e4*p.f10) := by
    unfold N₅ N₆
    change _ = p.v6*p.y12*((L₁ p*(coefficients p).p₅-P₆ p)*p.b4*p.c*p.f10 +
      (L₂ p*(coefficients p).p₅-P₆ p)*p.a*p.b10*p.e4 +
      (coefficients p).p₅*p.a*p.c*p.e4*p.f10)
    ring
  rw [eq]
  positivity
