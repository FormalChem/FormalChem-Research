module

public import FormalChemResearch.EnzymeCRNT.Response

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Matrix

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem sparse_det (a b d c e g f l u v x y r t h k : ℝ) :
    Matrix.det !![0,0,-u,0,y,0; 0,0,0,v,0,-x; a,0,-h,-e,0,0;
      -b,-b,-g,-r,-b,0; -d,-d,0,-d,-t,-l; 0,c,0,0,-f,-k] =
    -a*b*c*d*u*x - a*b*c*l*u*v - a*b*d*f*u*x - a*b*d*k*u*v - a*b*f*l*u*v +
    a*b*k*t*u*v - a*c*d*g*x*y - a*c*g*l*v*y + a*c*r*t*u*x + a*d*f*r*u*x -
    a*d*g*k*v*y - b*c*d*e*u*x - b*c*d*h*x*y + b*c*e*t*u*x - b*c*h*l*v*y -
    c*d*e*g*x*y + c*d*h*r*x*y := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ]
  norm_num [det_succ_row_zero (n := 4), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_fin_three, Fin.succAbove]
  ring

def L₁ (p : Params) := p.a+p.e1+p.u2+p.u3
def L₂ (p : Params) := p.c+p.f7+p.x8+p.x9

def N₆ (p : Params) := p.v6*p.y12 *
  (L₁ p*p.b4*p.c*p.f10 + L₂ p*p.a*p.b10*p.e4 + p.a*p.c*p.e4*p.f10)

def P₆ (p : Params) :=
  let h₁ := (p.v5+p.v6+p.e4)*p.a*p.u3
  let h₂ := (p.y11+p.y12+p.f10)*p.c*p.x9
  let t₁ := (p.v5+p.v6)*L₁ p + p.e4*(p.u2+p.u3)
  let t₂ := (p.y11+p.y12)*L₂ p + p.f10*(p.x8+p.x9)
  h₁*h₂ + p.b4*(p.a+p.e1)*p.u3*h₂ + p.b10*h₁*(p.c+p.f7)*p.x9 +
    p.b4*p.v6*p.a*p.u3*t₂ + p.b10*p.y12*t₁*p.c*p.x9

set_option maxHeartbeats 1600000 in
theorem determinant_split (p : Params) : (G_red p).det = P₆ p - N₆ p := by
  unfold G_red
  rw [show -p.b4-p.e4-p.v5-p.v6 = -(p.b4+p.e4+p.v5+p.v6) by ring,
      show -p.b10-p.f10-p.y11-p.y12 = -(p.b10+p.f10+p.y11+p.y12) by ring, sparse_det]
  unfold P₆ N₆ L₁ L₂
  ring

theorem vassena_v6_zero_det_pos {p : Params} (hp : p.Positive) :
    0 < (G_red {p with v6 := 0}).det := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,s,t,y,q⟩ := hp
  rw [determinant_split]
  simp [P₆,N₆,L₁,L₂]
  positivity

theorem vassena_y12_zero_det_pos {p : Params} (hp : p.Positive) :
    0 < (G_red {p with y12 := 0}).det := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,s,t,y,q⟩ := hp
  rw [determinant_split]
  simp [P₆,N₆,L₁,L₂]
  positivity

def scaleV6 (p : Params) (t : ℝ) := {p with v6 := t*p.v6}

set_option maxHeartbeats 1500000 in
theorem determinant_affine (p : Params) (t : ℝ) :
    (G_red (scaleV6 p t)).det =
    (1-t)*(G_red {p with v6 := 0}).det + t*(G_red p).det := by
  simp only [determinant_split,P₆,N₆,L₁,L₂,scaleV6]
  ring

theorem homotopy_det_pos {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (G_red (scaleV6 p t)).det := by
  rw [determinant_affine]
  rcases ht.1.eq_or_lt with e | e
  · rw [← e]
    simpa using vassena_v6_zero_det_pos hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2)
      (vassena_v6_zero_det_pos hp).le) (mul_pos e hd)
