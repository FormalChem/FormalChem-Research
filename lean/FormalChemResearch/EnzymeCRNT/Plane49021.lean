module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face49021 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,p.b10,p.c,x,p.e4,p.f7,0,y,p.u3,p.v5,p.v6,p.x8,p.x9,0,p.y12⟩

theorem core49021 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face49021 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hd hc hx hg hf le_rfl hy0 hw hv hz hr ht le_rfl hq

def plane49021 (p : Params) : Plane (face49021 p) where
  v i j := tuple49021.read (inputs (face49021 p i j))
  n i j := value (inputs (face49021 p i j)) tuple49021.n
  first i j := by
    norm_num [Tuple.read,tuple49021,value,inputs,face49021]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face49021]
    congr 1 <;> norm_num [tuple49021,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple49021,value,inputs,face49021]

theorem self49021 (p : Params) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h14 : p.y11 = 0) :
    face49021 p p.e1 p.u2 = p := by
  cases p; simp_all [face49021]
