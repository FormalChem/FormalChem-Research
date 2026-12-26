module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def face65533 (p : Params) (x y : ℝ) : Params :=
  ⟨p.a,0,x,p.c,p.e1,p.e4,p.f7,y,p.u2,p.u3,p.v5,p.v6,p.x8,p.x9,p.y11,p.y12⟩

theorem core65533 {p : Params} (hp : CorePositive p) {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    CorePositive (face65533 p x y) := by
  obtain ⟨⟨ha,he,hu,hw,hg,_⟩,⟨hc,hf,hr,ht,hl,_⟩,hb,hd,hz,hq,hv,hy⟩ := hp
  exact core_of_fields ha le_rfl hx hc he hg hf hy0 hu hw hv hz hr ht hy hq

def plane65533 (p : Params) : Plane (face65533 p) where
  v i j := tuple65533.read (inputs (face65533 p i j))
  n i j := value (inputs (face65533 p i j)) tuple65533.n
  first i j := by
    norm_num [Tuple.read,tuple65533,value,inputs,face65533]; ring
  travel x y i j t := by
    simp only [Sextic.along,Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀,face65533]
    congr 1 <;> norm_num [tuple65533,value,inputs] <;> ring
  changeN x y i j t := by
    norm_num [N₆,L₁,L₂,tuple65533,value,inputs,face65533]; ring

theorem self65533 (p : Params) (h1 : p.b4 = 0) :
    face65533 p p.b10 p.f10 = p := by
  cases p; simp_all [face65533]
