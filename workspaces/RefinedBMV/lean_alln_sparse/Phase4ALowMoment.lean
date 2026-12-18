import Phase4ALowSound
import FactoredSeriesSound
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open MvPolynomial Finset
noncomputable section

def Rate.step (r : Rate) := r.offset.natAbs / 3
def Rate.legal (r : Rate) : Prop := r.offset = -3*(r.step:ℤ)
def Rate.axis (r : Rate) (shift : Nat) : Axis := ⟨r.slope-3*(shift:Int),r.step,0⟩

def evaluate (n : ℝ) : EPoly →+* ℝ := eval₂Hom (Int.castRingHom ℝ) (fun _ => n)

def Cell.term (c : Cell) : Term :=
  ⟨c.beta.axis 20,c.gap.axis 4,fun e => (1/e)^6*evaluate (1/e) (coeffPoly c.coefficients)⟩

private theorem scaled_axis (r : Rate) (s : Nat) (k : Nat) (e : ℝ) (he : 0 < e) (legal : r.legal) :
    (3*(1/e))^k*(r.axis s).moment s k e = (evaluate (1/e) r.poly)^k := by
  simp only [Rate.axis,Axis.moment,Axis.base,RefinedBMV.AllNCubic.gapMoment,Nat.descFactorial_zero,
    Nat.cast_one,Nat.sub_zero,cubeMean,one_mul,Nat.cast_zero,mul_zero,sub_zero,
    evaluate,Rate.poly,map_add,map_mul,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom]
  rw [← mul_pow]
  apply congrArg (fun x : ℝ => x^k)
  change (3*(1/e))*((s:ℝ)+((r.slope-3*(s:ℤ):ℤ):ℝ)/3-e*r.step) = (r.slope:ℝ)*(1/e)+r.offset
  rw [legal]
  push_cast
  field_simp [he.ne']
  ring

theorem scale_moment (cs : List Cell) (k l : Nat) (e : ℝ) (he : 0 < e)
    (legal : ∀ c ∈ cs, c.beta.legal ∧ c.gap.legal) :
    (3*(1/e))^(k+l) * (cs.map fun c => c.term.moment 20 4 k l e).sum =
      (1/e)^6 * evaluate (1/e) (momentPoly cs k l) := by
  induction cs with
  | nil => simp [momentPoly]
  | cons c cs ih =>
    have h := legal c (by simp)
    have step := ih (fun a ha => legal a (by simp [ha]))
    change (3*(1/e))^(k+l) * (c.term.moment 20 4 k l e+
      (cs.map fun a => a.term.moment 20 4 k l e).sum) =
      (1/e)^6*evaluate (1/e) (coeffPoly c.coefficients*c.beta.poly^k*c.gap.poly^l + momentPoly cs k l)
    rw [mul_add,step,map_add,mul_add]
    apply congrArg (fun z : ℝ => z+(1/e)^6*evaluate (1/e) (momentPoly cs k l))
    rw [map_mul,map_mul,map_pow,map_pow,pow_add,← scaled_axis _ 20 k e he h.1,
      ← scaled_axis _ 4 l e he h.2]
    unfold Term.moment Cell.term
    ring

theorem zero_of_moment_poly (cs : List Cell) (k l : Nat) (e : ℝ) (he : 0 < e)
    (legal : ∀ c ∈ cs, c.beta.legal ∧ c.gap.legal) (h : momentPoly cs k l = 0) :
    (cs.map fun c => c.term.moment 20 4 k l e).sum = 0 := by
  have eq := scale_moment cs k l e he legal
  rw [h,map_zero,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

theorem coeff_eq_of_values {ι κ : Type*} (s : Finset ι) (t : ι → Term) (u : Finset κ) (v : κ → Term)
    (e : ℝ) (he : 0 < e) (h : ∀ β q, ∑ i ∈ s, (t i).value e β q = ∑ j ∈ u, (v j).value e β q)
    (A B k l : Nat) : coeff s t A B k l e = coeff u v A B k l e := by
  have hs := sparse_represents s t A B he
  simp_rw [h] at hs
  have eq := congrFun (congrFun (represents_unique hs (sparse_represents u v A B he)) k) l
  change coeff s t A B k l e / _ = coeff u v A B k l e / _ at eq
  exact (div_left_inj' (by positivity)).mp eq

end
end RefinedBMV.AllNCubic.Interior.LowOrders
