module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face47981 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,p.b10,p.c,0,p.e4,x,0,p.u2,p.u3,0,p.v6,y,p.x9,0,p.y12⟩

theorem core47981 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face47981 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hd hc le_rfl hg hx le_rfl hu hw le_rfl hz hy0 ht le_rfl hq

def plane47981 (p : Params) : Plane (face47981 p) where
  v i j := tuple47981.read (inputs (face47981 p i j))
  n i j := value (inputs (face47981 p i j)) tuple47981.n
  first i j := by
    norm_num [Tuple.read,tuple47981,value,inputs,face47981]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face47981]
    congr 1 <;> norm_num [tuple47981,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple47981,value,inputs,face47981]; ring

theorem self47981 (p : Params) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h7 : p.f10 = 0) (h10 : p.v5 = 0) (h14 : p.y11 = 0) :
    face47981 p p.f7 p.x8 = p := by
  cases p; simp_all [face47981]
