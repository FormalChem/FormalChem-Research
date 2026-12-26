module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face47741 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,p.b10,p.c,x,y,p.f7,0,0,p.u3,0,p.v6,p.x8,p.x9,0,p.y12⟩

theorem core47741 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face47741 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hd hc hx hy0 hf le_rfl le_rfl hw le_rfl hz hr ht le_rfl hq

def plane47741 (p : Params) : Plane (face47741 p) where
  v i j := tuple47741.read (inputs (face47741 p i j))
  n i j := value (inputs (face47741 p i j)) tuple47741.n
  first i j := by
    norm_num [Tuple.read,tuple47741,value,inputs,face47741]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face47741]
    congr 1 <;> norm_num [tuple47741,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple47741,value,inputs,face47741]; ring

theorem self47741 (p : Params) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h8 : p.u2 = 0) (h10 : p.v5 = 0) (h14 : p.y11 = 0) :
    face47741 p p.e1 p.e4 = p := by
  cases p; simp_all [face47741]
