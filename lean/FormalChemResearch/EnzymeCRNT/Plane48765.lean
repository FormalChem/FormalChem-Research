module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face48765 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,p.b10,p.c,p.e1,x,p.f7,0,0,p.u3,y,p.v6,p.x8,p.x9,0,p.y12⟩

theorem core48765 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face48765 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hd hc he hx hf le_rfl le_rfl hw hy0 hz hr ht le_rfl hq

def plane48765 (p : Params) : Plane (face48765 p) where
  v i j := tuple48765.read (inputs (face48765 p i j))
  n i j := value (inputs (face48765 p i j)) tuple48765.n
  first i j := by
    norm_num [Tuple.read,tuple48765,value,inputs,face48765]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face48765]
    congr 1 <;> norm_num [tuple48765,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple48765,value,inputs,face48765]; ring

theorem self48765 (p : Params) (h1 : p.b4 = 0) (h7 : p.f10 = 0) (h8 : p.u2 = 0) (h14 : p.y11 = 0) :
    face48765 p p.e4 p.v5 = p := by
  cases p; simp_all [face48765]
