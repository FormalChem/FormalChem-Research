module

public import FormalChemResearch.CatalysisHopfERK.Parameters

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial
namespace RatesCurve

def profile (k : Rates (Fin 18)) (u : ℝ) : State :=
  ![((k 1+k 2)/k 0) * (v10 k).eval u / u, 0, 0, (v3 k).eval u, (L k).eval u,
    (v5 k).eval u, (v6 k).eval u, (v7 k).eval u, (v8 k).eval u, (v9 k).eval u,
    (v10 k).eval u, ((k 7+k 8)/k 6)*(v3 k).eval u]

variable {k : Rates (Fin 18)} {u : ℝ} {x : State}

theorem satisfies (hk : Active k) (hu : 0 < u) : Relations k u (profile k u) := by
  have k0 := hk.2 0 (by decide)
  have k2 := hk.2 2 (by decide)
  have k3 := hk.2 3 (by decide)
  have k6 := hk.2 6 (by decide)
  have k8 := hk.2 8 (by decide)
  constructor <;> norm_num [profile]
  · field_simp
  · simp [v8,v5]; ring
  · simp [v9,v7]; ring
  · field_simp
  · simp [v6,v8,v5,L,A]; ring
  · simp [v9,v7,L,B]; ring
  · simp [v3]; field_simp
  · simp [v10]; field_simp
  · simp [v6]; field_simp

theorem totals_formula (hk : Active k) (hx' : Balance k x)
    (hu : 0 < u) (hr : x 1 = u*x 2) :
    ∃ w : ℝ, (totals x).2.1 = u*x 2 + (curve k).α.eval u*w ∧
      (totals x).2.2 = x 2 + (curve k).β.eval u*w ∧
      (totals x).1*u*x 2 = ((curve k).α.eval u + (curve k).β.eval u)*w*u*x 2 +
        (curve k).η.eval u*w := by
  let w := x 4 / (L k).eval u
  have h4 : x 4 = (L k).eval u*w := (mul_div_cancel₀ _ (denom_pos hk hu.le).ne').symm
  have z := ((scale_balance hx' hr).difference (satisfies hk hu) 1 w).zero hk hu
    (by change x 4 * 1 - (L k).eval u*w = 0; rw [mul_one,h4,sub_self])
  simp [scaled,profile,sub_eq_zero] at z
  obtain ⟨z0,z3,z5,z6,z7,z8,z9,z10,z11⟩ := z
  refine ⟨w,?_,?_,?_⟩ <;> simp [totals,curve]
  · rw [hr,z6,z7,z10]; ring
  · rw [z3,h4,z5]; ring
  · have free : x 0*x 2*u = (k 1+k 2)/k 0 * (v10 k).eval u*w := by
      rw [z0]
      field_simp
    linear_combination free + u*x 2*z3 + u*x 2*h4 + u*x 2*z5 + u*x 2*z6 +
      u*x 2*z7 + u*z8 + u*z9 + u*x 2*z10 + u*z11

end RatesCurve

end CatalysisHopfERK.ERK
