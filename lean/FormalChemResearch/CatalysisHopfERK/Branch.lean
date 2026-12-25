module

public import FormalChemResearch.CatalysisHopfERK.Bound

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Branch
open RatesCurve Polynomial

def root (a b c : ℝ) := (Real.sqrt (b^2+4*a*c)-b)/(2*a)
theorem root_spec {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < root a b c ∧ a*root a b c^2+b*root a b c = c := by
  have hp := Real.sq_sqrt (show 0 ≤ b^2+4*a*c by positivity)
  unfold root
  constructor
  · apply div_pos _ (by positivity)
    nlinarith [Real.sqrt_nonneg (b^2+4*a*c),mul_pos ha hc]

  · generalize Real.sqrt (b^2+4*a*c) = r at *
    field_simp
    nlinarith

def z (v : Curve) (s f u : ℝ) :=
  let a := u*(v.α.eval u + v.β.eval u)
  root a (s*u*v.β.eval u + v.η.eval u - f*a) (v.η.eval u*f)
def w (v : Curve) (s f u : ℝ) := (f-z v s f u)/v.β.eval u
def assemble (u z w : ℝ) (v : State) : State :=
  ![v 0*w/z,u*z,z,v 3*w,v 4*w,v 5*w,v 6*w,v 7*w,v 8*w/z,v 9*w/z,v 10*w,v 11*w/z]
def state (k : Rates (Fin 18)) (s f u : ℝ) :=
  assemble u (z (curve k) s f u) (w (curve k) s f u) (profile k u)

variable {s f u : ℝ} {v : Curve} {m : ℕ} {k : Rates (Fin 18)}

theorem z_spec (h : v.Regular m) (hs : 0 < s) (hf : 0 < f) (hu : 0 < u) :
    0 < z v s f u ∧ 0 < w v s f u ∧
    s*u*z v s f u = ((v.α.eval u+v.β.eval u)*u*z v s f u + v.η.eval u)*w v s f u := by
  have ha := h.ap u hu.le
  have hb := h.bp u hu.le
  have he := h.ep u hu.le
  let a := u*(v.α.eval u+v.β.eval u)
  have hp : 0 < a := by unfold a; positivity
  obtain ⟨hz,eq⟩ := root_spec (b := s*u*v.β.eval u + v.η.eval u - f*a) hp (mul_pos he hf)
  change 0 < z v s f u at hz
  change a*z v s f u^2 + _ * z v s f u = _ at eq
  unfold a at eq
  have e : s*u*z v s f u = ((v.α.eval u+v.β.eval u)*u*z v s f u + v.η.eval u)*w v s f u := by
    unfold w
    field_simp
    linarith
  refine ⟨hz,?_,e⟩
  apply pos_of_mul_pos_right (a := ((v.α.eval u+v.β.eval u)*u*z v s f u + v.η.eval u))
  · rw [← e]; positivity
  · positivity

theorem assembled_balance {v : State} {z w : ℝ} (h : Relations k u v) (hz : 0 < z) :
    Balance k (assemble u z w v) := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := h
  constructor <;> norm_num [assemble] <;> field_simp
  · linear_combination w*a
  · linear_combination w*b
  · linear_combination w*c
  · linear_combination w*d
  · linear_combination w*e
  · linear_combination w*f
  · linear_combination w*g
  · linear_combination w*h
  · linear_combination w*j

theorem profile_pos (hk : Active k) (hu : 0 < u) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    IsPos (assemble u z w (profile k u)) := by
  have k0 := hk.2 0 (by decide)
  have k1 := hk.2 1 (by decide)
  have k2 := hk.2 2 (by decide)
  have k3 := hk.2 3 (by decide)
  have k5 := hk.2 5 (by decide)
  have k6 := hk.2 6 (by decide)
  have k7 := hk.2 7 (by decide)
  have k8 := hk.2 8 (by decide)
  have k9 := hk.2 9 (by decide)
  have k10 := hk.2 10 (by decide)
  have k11 := hk.2 11 (by decide)
  have k12 := hk.2 12 (by decide)
  have k13 := hk.2 13 (by decide)
  have k14 := hk.2 14 (by decide)
  have k15 := hk.2 15 (by decide)
  have k16 := hk.2 16 (by decide)
  have k17 := hk.2 17 (by decide)
  have h4 := hk.1
  intro i
  fin_cases i <;> norm_num [assemble,profile,v3,v5,v6,v7,v8,v9,v10,L,A,B] <;> positivity

end Branch

end CatalysisHopfERK.ERK
