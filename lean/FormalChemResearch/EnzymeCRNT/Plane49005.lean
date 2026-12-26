module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face49005 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,p.b10,p.c,0,x,p.f7,0,p.u2,p.u3,y,p.v6,p.x8,p.x9,0,p.y12⟩

theorem core49005 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face49005 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hd hc le_rfl hx hf le_rfl hu hw hy0 hz hr ht le_rfl hq

def plane49005 (p : Params) : Plane (face49005 p) where
  v i j := tuple49005.read (inputs (face49005 p i j))
  n i j := value (inputs (face49005 p i j)) tuple49005.n
  first i j := by
    norm_num [Tuple.read,tuple49005,value,inputs,face49005]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face49005]
    congr 1 <;> norm_num [tuple49005,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple49005,value,inputs,face49005]; ring

theorem self49005 (p : Params) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h7 : p.f10 = 0) (h14 : p.y11 = 0) :
    face49005 p p.e4 p.v5 = p := by
  cases p; simp_all [face49005]
