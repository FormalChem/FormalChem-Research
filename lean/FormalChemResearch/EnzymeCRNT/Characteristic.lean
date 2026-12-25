module

public import FormalChemResearch.EnzymeCRNT.Branch

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Matrix

-- Keep the two diagonal loss sums symbolic during the sparse Laplace expansion.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem sparse_characteristic (s a b d c e g f l u v x y r t h k : ℂ) :
    let p := s*h+a*u
    let q := s*k+c*x
    let H := r*p-g*e*s
    let K := t*q-l*f*s
    Matrix.det !![s,0,u,0,-y,0; 0,s,0,-v,0,x; -a,0,h,e,0,0;
      b,b,g,r+b,b,0; d,d,0,d,t+d,l; 0,-c,0,0,f,k] =
    H*K + b*(p+e*u)*K + d*H*(q+f*x) +
    d*y*(r*h-g*(a+e))*q + b*v*p*(t*k-l*(c+f)) -
    v*y*(h*b*c*l+k*a*d*g+a*c*g*l) := by
  dsimp only
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ]
  norm_num [det_succ_row_zero (n := 4), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_fin_three, Fin.succAbove]
  ring
