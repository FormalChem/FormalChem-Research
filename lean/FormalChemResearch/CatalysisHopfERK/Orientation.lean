module

public import FormalChemResearch.CatalysisHopfERK.Border

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Slope
open Matrix RatesCurve
variable {k : Rates (Fin 18)} {x : State}

theorem trivial_kernel (hk : Active k) (hx : IsPos x) {u e : ℝ} {v : Vec}
    (hu : 0 < u) (he : e + (row u *ᵥ v) () = 0)
    (h : Relations k u (scaledD x (variation e v))) : e = 0 ∧ v = 0 := by
  let p := profile k u
  have hp : Relations k u p := satisfies hk hu
  have hy : IsPos (Branch.assemble u 1 1 p) := Branch.profile_pos hk hu one_pos one_pos
  have p0 := hy 0
  have p3 := hy 3
  have p4 := hy 4
  have p5 := hy 5
  have p6 := hy 6
  have p7 := hy 7
  have p8 := hy 8
  have p9 := hy 9
  have p10 := hy 10
  have p11 := hy 11

  norm_num [Branch.assemble] at p0 p3 p4 p5 p6 p7 p8 p9 p10 p11
  let c := v 1 / p 4
  have d4 : v 1 = p 4*c := (mul_div_cancel₀ _ p4.ne').symm
  have zz := (h.difference hp 1 c).zero hk hu
    (by change v 1*1-p 4*c = 0; rw [mul_one,d4,sub_self])
  norm_num [scaledD,variation,sub_eq_zero] at zz
  obtain ⟨d0,d3,d5,d6,d7,d8,d9,d10,d11⟩ := zz
  have z := hx 2
  have a := hx 0
  have b := hx 8
  have g := hx 9
  have j := hx 11
  have eq : (x 2*(p 3+p 4+p 5+p 6+p 7+p 10) + p 0+p 8+p 9+p 11 +
      (x 0+x 8+x 9+x 11)*(p 3+p 4+p 5))*c = 0 := by
    linear_combination -d0-d8-d9-d11 - x 2*(d3+d4+d5+d6+d7+d10) -
      (x 0+x 8+x 9+x 11)*(d3+d4+d5)
  have hc := (mul_eq_zero.mp eq).resolve_left (by positivity)
  simp only [hc,mul_zero] at d3 d4 d5 d6 d7 d10
  simp [d3,d4,d5,hc,z.ne'] at d8 d9 d11
  have hv : v = 0 := by
    funext i
    fin_cases i <;> simp [d3,d4,d5,d6,d7,d8,d9,d10,d11]
  exact ⟨by simpa [hv] using he,hv⟩

def orientation (k : Rates (Fin 18)) (x : State) :=
  (border (row (x 1 / x 2)) (colE k x) (entries k x)).det

theorem orientation_ne (hk : Active k) (hx : IsPos x) : orientation k x ≠ 0 := by
  apply border_regular
  intro e v he h
  exact trivial_kernel hk hx (div_pos (hx 1) (hx 2)) he
    (linear_balance (div_mul_cancel₀ _ (hx 2).ne').symm he h)

end Slope

end CatalysisHopfERK.ERK
