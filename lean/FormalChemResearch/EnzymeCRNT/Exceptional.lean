module

public import FormalChemResearch.EnzymeCRNT.Plane47741

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

-- Coefficients of a monic cubic multiplied by a quadratic.
def cubicTimesQuadratic (a b c d e f : ℝ) : Sextic :=
  ⟨d,e+a*d,f+a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f⟩

theorem quadratic_resultant {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (h : 0 ≤ a*b-c) :
    0 ≤ (cubicTimesQuadratic a b c d e f).rayH 0 := by
  let q := a*f^2 + (a*b-3*c)*d*f + b*c*d^2
  have hq : 0 ≤ q := by
    apply nonneg_of_mul_nonneg_right _ ha
    have eq : a*q = (a*f-c*d)^2 + (a*b-c)*(a*d*f+c*d^2) := by unfold q; ring
    rw [eq]
    positivity
  let r := f*(f-b*d)^2 + d*(a*f-c*d)^2 + e*q + b*f*e^2 + c*e^3 + a*c*e^2*d
  have hr : 0 ≤ r := by unfold r; positivity
  have eq : (cubicTimesQuadratic a b c d e f).rayH 0 = e*(a*b-c)*r := by
    simp only [Sextic.rayH,cubicTimesQuadratic,r,q]
    ring
  rw [eq]
  exact mul_nonneg (mul_nonneg he h) hr

def base (p : Params) : Sextic :=
  let l := L₂ p
  let v := p.y12+p.b10
  cubicTimesQuadratic (l+v) (p.c*p.x9+v*l) (v*(p.c*p.x9)+p.b10*p.f7*p.x9)
    (p.e1+p.e4) (p.e1*p.v6+p.e4*(p.a+p.u3)) (p.e4*p.a*p.u3)

theorem base_positive (p : Params) (hp : CorePositive p) : 0 ≤ (base p).rayH 0 := by
  obtain ⟨⟨a,e,_,w,g,_⟩,⟨c,f,r,t,_,_⟩,_,d,z,q,_,_⟩ := hp
  simp only [leftBranch,rightBranch] at *
  have hl : 0 < L₂ p := by unfold L₂; positivity
  have hf : p.f7*p.x9 ≤ L₂ p*L₂ p := by
    apply mul_le_mul _ _ t.le hl.le <;> unfold L₂ <;> linarith
  unfold base
  apply quadratic_resultant <;> try positivity
  have h := mul_nonneg d (sub_nonneg.mpr hf)
  apply le_trans (add_nonneg h (show 0 ≤ L₂ p*(p.c*p.x9) +
    (p.y12+p.b10)^2*L₂ p + p.y12*(L₂ p)^2 by positivity))
  exact le_of_eq (by ring)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem base_check (p : Params) (hp : CorePositive p) :
    0 ≤ value (inputs p) tupleBase.rayH := by
  have hn : value (inputs p) tupleBase.n = 0 := by simp [value,tupleBase]
  have hs : tupleBase.read (inputs p) = base p := by
    simp only [Tuple.read,base,cubicTimesQuadratic,L₂]
    congr 1 <;> norm_num [tupleBase,value,inputs] <;> ring
  rw [Tuple.evalH,hn,hs,mul_zero,zero_mul,sub_zero]
  exact base_positive p hp
