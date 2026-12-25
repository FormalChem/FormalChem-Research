module

public import FormalChemResearch.EnzymeCRNT.Characteristic
public import FormalChemResearch.EnzymeCRNT.PositivePart

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Matrix

abbrev RealMatrix := Matrix (Fin 6) (Fin 6) ℝ
abbrev ComplexMatrix := Matrix (Fin 6) (Fin 6) ℂ

def complexify (A : RealMatrix) : ComplexMatrix := A.map Complex.ofReal
def characteristic (A : RealMatrix) (s : ℂ) := (Matrix.scalar _ s - complexify A).det
def Hurwitz (A : RealMatrix) := ∀ s : ℂ, characteristic A s = 0 → s.re < 0

def leftBranch (p : Params) : Branch := ⟨p.a,p.e1,p.u2,p.u3,p.e4,p.v5+p.v6⟩
def rightBranch (p : Params) : Branch := ⟨p.c,p.f7,p.x8,p.x9,p.f10,p.y11+p.y12⟩

def N₅ (p : Params) := p.v6*p.y12*(p.b4*p.c*p.f10+p.a*p.b10*p.e4)

def gPlus (p : Params) (s : ℂ) :=
  combine (leftBranch p) (rightBranch p) p.b4 p.b10 (p.b10*p.y12) (p.b4*p.v6) s

theorem gPlus_stable {p : Params} (hl : (leftBranch p).Positive)
    (hr : (rightBranch p).Positive) (hb : 0 < p.b4) (hd : 0 < p.b10)
    (hv : 0 ≤ p.v6) (hy : 0 ≤ p.y12) {s : ℂ} (hs : 0 ≤ s.re) : gPlus p s ≠ 0 :=
  combine_nonzero hl hr hb.le hd.le (mul_nonneg hd.le hy) (mul_nonneg hb.le hv) (.inl hb) hs

theorem vassena_gPlus_hurwitz_stable {p : Params} (hp : p.Positive)
    {s : ℂ} (hs : 0 ≤ s.re) : gPlus p s ≠ 0 := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  exact gPlus_stable ⟨a,e.le,u.le,w,g.le,add_pos v z⟩ ⟨c,f.le,r.le,t,l.le,add_pos y q⟩
    b d z.le q.le hs

def pencil (p : Params) (s : ℂ) : ComplexMatrix :=
  !![s,0,p.u3,0,-p.y12,0;
    0,s,0,-p.v6,0,p.x9;
    -p.a,0,s+L₁ p,p.e1,0,0;
    p.b4,p.b4,p.e4,s+(p.v5+p.v6 : ℝ)+p.e4+p.b4,p.b4,0;
    p.b10,p.b10,0,p.b10,s+(p.y11+p.y12 : ℝ)+p.f10+p.b10,p.f10;
    0,-p.c,0,0,p.f7,s+L₂ p]

set_option maxHeartbeats 600000 in
theorem pencil_eq (p : Params) (s : ℂ) :
    Matrix.scalar _ s - complexify (G_red p) = pencil p s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexify,G_red,pencil,L₁,L₂,Matrix.scalar_apply,Matrix.diagonal_apply] <;> ring

theorem branch_t (D : Branch) (s : ℂ) :
    D.t s = (s+D.f+D.g)*(s+D.ell)-D.g*(D.a+(D.e : ℂ)) := by
  simp only [Branch.t,Branch.ell,Complex.ofReal_add]
  ring

theorem branch_p (D : Branch) (s : ℂ) : D.p s = s*(s+D.ell)+D.a*D.v := by
  unfold Branch.p
  ring

set_option maxHeartbeats 1800000 in
theorem characteristic_split (p : Params) (s : ℂ) :
    characteristic (G_red p) s = gPlus p s - (N₅ p*s + N₆ p) := by
  rw [characteristic,pencil_eq,pencil,sparse_characteristic]
  simp only [gPlus,combine,Branch.h,Branch.k,branch_p,branch_t,leftBranch,rightBranch,
    Branch.ell,L₁,L₂,N₅,N₆,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem vassena_v6_zero_hurwitz_stable {p : Params} (hp : p.Positive) :
    Hurwitz (G_red {p with v6 := 0}) := by
  intro s hs
  by_contra! h
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  apply gPlus_stable (p := {p with v6 := 0}) ⟨a,e.le,u.le,w,g.le,by simpa [leftBranch]⟩
    ⟨c,f.le,r.le,t,l.le,add_pos y q⟩ b d le_rfl q.le h
  simpa [characteristic_split,N₅,N₆] using hs

theorem vassena_y12_zero_hurwitz_stable {p : Params} (hp : p.Positive) :
    Hurwitz (G_red {p with y12 := 0}) := by
  intro s hs
  by_contra! h
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,r,t,y,q⟩ := hp
  apply gPlus_stable (p := {p with y12 := 0}) ⟨a,e.le,u.le,w,g.le,add_pos v z⟩
    ⟨c,f.le,r.le,t,l.le,by simpa [rightBranch]⟩ b d z.le le_rfl h
  simpa [characteristic_split,N₅,N₆] using hs
