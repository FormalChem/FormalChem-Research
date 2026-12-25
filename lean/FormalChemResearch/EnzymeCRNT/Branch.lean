module

public import FormalChemResearch.EnzymeCRNT.Interlacing

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

structure Branch where
  a : ℝ
  e : ℝ
  b : ℝ
  v : ℝ
  g : ℝ
  f : ℝ

def dot (z w : ℂ) := z.re*w.re + z.im*w.im
def cross (z w : ℂ) := z.re*w.im - z.im*w.re

namespace Branch

variable (B : Branch) (z : ℂ)

def Positive := 0 < B.a ∧ 0 ≤ B.e ∧ 0 ≤ B.b ∧ 0 < B.v ∧ 0 ≤ B.g ∧ 0 < B.f
def ell := B.a+B.e+B.b+B.v
def p := z*z + B.ell*z + B.a*B.v
def k := B.p z + B.e*B.v
def h := (z + B.f + B.g) * B.p z - B.g*B.e*z
def t := (z + B.f) * (z + B.ell) + B.g*(z+B.b+B.v)

structure Signs : Prop where
  hp : 0 < dot (B.h z) (B.p z)
  th : 0 < dot (B.t z) (B.h z)
  kp : 0 < dot (B.k z) (B.p z)
  tk : 0 < dot (B.t z) (B.k z)
  tp : 0 < dot (B.t z) (B.p z)
  kh : 0 < cross (B.k z) (B.h z)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem signs (hp : B.Positive) (hx : 0 ≤ z.re) (hy : 0 < z.im) : B.Signs z := by
  obtain ⟨a,e,b,v,g,f⟩ := hp
  constructor <;> simp only [cross,dot,k,h,t,p,ell,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im] <;> ring_nf <;> positivity
