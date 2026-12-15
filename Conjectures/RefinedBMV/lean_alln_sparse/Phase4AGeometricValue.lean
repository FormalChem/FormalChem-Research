import Phase4AGeometricSlice
import Phase4ALowMoment
import Phase4AValueSound
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open MvPolynomial Finset Phase4ASource
noncomputable section

def evalSteps (e β q : ℝ) : Geom →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) ![step e β,step e q]

private theorem exponent_at (r m u : Nat) (e x : ℝ) :
    Real.exp (((((r:ℤ)-(m:ℤ)-(r:ℤ):ℤ):ℝ)/3-e*u)*x) = root x^m*step e x^u := by
  rw [root,step,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1; push_cast; ring

private theorem coeff_value (n : ℝ) (cs : List Int) (l : Nat) (bound : cs.length ≤ l) :
    evaluate n (coeffPoly cs) = ∑ h ∈ range l, (cs[h]?.getD 0:ℝ)*n^h := by
  induction l generalizing cs with
  | zero =>
    have hz : cs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hz,coeffPoly]
  | succ l ih =>
    cases cs with
    | nil => simp [coeffPoly]
    | cons c cs =>
      rw [sum_range_succ']
      simp only [coeffPoly,map_add,map_mul,evaluate,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom,
        List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,pow_succ]
      have eq := ih cs (by simpa using bound)
      change (c:ℝ)+n*evaluate n (coeffPoly cs) = _
      rw [eq,mul_sum]
      ring_nf

private theorem steps_mono (u v : Nat) (c : ℤ) (e β q : ℝ) :
    evalSteps e β q (monomialAt u v c) = (c:ℝ)*step e β^u*step e q^v := by
  simp only [monomialAt,map_mul,map_pow,evalSteps,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom] <;> rfl

private theorem gap_quotient (e β q : ℝ) (d y z h : Nat) (he : 0 < e)
    (eq : y+z = d+(6+h)) :
    e^d * gapL e β^y * gapL e q^z =
      (1/e)^6 * (1/e)^h * (1-step e β)^y * (1-step e q)^z := by
  have cancel : e^d * (1/e)^(y+z) = (1/e)^6*(1/e)^h := by
    rw [eq,pow_add,pow_add,←mul_assoc,←mul_pow]
    simp [he.ne']
  unfold gapL step
  simp only [div_eq_mul_inv,mul_pow,one_mul] at cancel ⊢
  rw [pow_add] at cancel
  linear_combination ((1-Real.exp (-e*β))^y*(1-Real.exp (-e*q))^z) * cancel

private theorem word_value (w m r : Nat) (e β q : ℝ) (he : 0<e)
    (shape : phase4aFitsSpan m r w = true) (inf : infinityShape w = true) :
    (phase4aDecode w).value e β q = root β^m*root q^r*(1/e)^6 *
      ((1/e)^degreeAtInfinity w * evalSteps e β q (geomWord w)) := by
  have ds := of_decide_eq_true shape
  have hi := of_decide_eq_true inf
  let d := phase4aWordDigit w
  have h : d 4+d 5=d 6+(6+degreeAtInfinity w) := by dsimp [degreeAtInfinity,d] at *; omega
  have gap := gap_quotient e β q (d 6) (d 4) (d 5) _ he h
  rw [phase4a_value_of_word]
  have x0 : evalSteps e β q (X 0)=step e β := by simp [evalSteps]
  have x1 : evalSteps e β q (X 1)=step e q := by simp [evalSteps]
  simp only [geomWord,map_mul,map_pow,map_sub,map_one,steps_mono,x0,x1]
  change (phase4aWordCoefficient w:ℝ)*e^(d 6)*gapL e q^(d 5)*gapL e β^(d 4)*
    step e q^(d 3)*step e β^(d 2)*root q^(d 1)*root β^(d 0) = _
  have dm : d 0=m := ds.1
  have dr : d 1=r := ds.2.1
  rw [dm,dr]
  change _ = root β^m*root q^r*(1/e)^6*((1/e)^degreeAtInfinity w *
    ((phase4aWordCoefficient w:ℝ)*step e β^(d 2)*step e q^(d 3)*(1-step e β)^(d 4)*(1-step e q)^(d 5)))
  linear_combination ((phase4aWordCoefficient w:ℝ)*step e β^d 2*step e q^d 3*root β^m*root q^r) * gap

private theorem cell_value (c : Cell) (m r : Nat) (e β q : ℝ)
    (shape : Cell.rateShape m r c=true) :
    c.term.value e β q = root β^m*root q^r*(1/e)^6 *
      ∑ h ∈ range 16, (1/e)^h * evalSteps e β q
        (monomialAt c.beta.step c.gap.step (c.coefficients[h]?.getD 0)) := by
  obtain ⟨hb,hq,_,_,_,hd⟩ := of_decide_eq_true shape
  have b : Real.exp ((((c.beta.axis 20).rate:ℝ)/3-e*(c.beta.axis 20).step)*β) =
      root β^m*step e β^c.beta.step := by
    change Real.exp ((((c.beta.slope-60:ℤ):ℝ)/3-e*c.beta.step)*β)=_
    rw [hb]; exact exponent_at 60 m c.beta.step e β
  have g : Real.exp ((((c.gap.axis 4).rate:ℝ)/3-e*(c.gap.axis 4).step)*q) =
      root q^r*step e q^c.gap.step := by
    change Real.exp ((((c.gap.slope-12:ℤ):ℝ)/3-e*c.gap.step)*q)=_
    rw [hq]; exact exponent_at 12 r c.gap.step e q
  unfold Term.value
  change (1/e)^6*evaluate (1/e) (coeffPoly c.coefficients)*gapL e β^0*gapL e q^0*
    Real.exp ((((c.beta.axis 20).rate:ℝ)/3-e*(c.beta.axis 20).step)*β+(((c.gap.axis 4).rate:ℝ)/3-e*(c.gap.axis 4).step)*q)=_
  simp only [pow_zero,mul_one,Real.exp_add,b,g]
  rw [coeff_value _ _ _ hd]
  simp only [steps_mono,mul_sum,sum_mul]
  apply sum_congr rfl; intros; ring

private theorem collect_words (ws : List Nat) (m r : Nat) (e β q : ℝ) (he : 0 < e)
    (s : ws.all (phase4aFitsSpan m r) = true) (i : ws.all infinityShape = true) :
    (ws.map fun w => (phase4aDecode w).value e β q).sum = root β^m*root q^r*(1/e)^6 *
      ∑ h ∈ range 16, (1/e)^h * evalSteps e β q (fromWords ws h) := by
  induction ws with
  | nil => simp [fromWords]
  | cons w ws ih =>
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp s
    obtain ⟨hi,rest⟩ := Bool.and_eq_true_iff.mp i
    have shape := of_decide_eq_true hi
    have hlt : degreeAtInfinity w < 16 := by unfold degreeAtInfinity; omega
    have each (h : Nat) : fromWords (w::ws) h =
      (if degreeAtInfinity w=h then geomWord w else 0)+fromWords ws h := rfl
    simp only [List.map_cons,List.sum_cons,ih ht rest,word_value w m r e β q he hw hi,
      each,map_add,mul_add,sum_add_distrib]
    congr 1
    simp [apply_ite,← ite_mul,← mul_ite,eq_comm,mem_range.mpr hlt]

private theorem collect_rates (cs : List Cell) (m r : Nat) (e β q : ℝ)
    (s : cs.all (Cell.rateShape m r)=true) :
    (cs.map fun c => c.term.value e β q).sum = root β^m*root q^r*(1/e)^6 *
      ∑ h ∈ range 16, (1/e)^h * evalSteps e β q (fromRates cs h) := by
  induction cs with
  | nil => simp [fromRates]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp s
    have each (h : Nat) : fromRates (c::cs) h =
      monomialAt c.beta.step c.gap.step (c.coefficients[h]?.getD 0)+fromRates cs h := rfl
    simp only [List.map_cons,List.sum_cons,ih ht,cell_value c m r e β q hc,
      each,map_add,mul_add,sum_add_distrib]

theorem span_rate_value {start n m r cost : Nat} (shape : Phase4ASpanRecord start n m r cost)
    (small : cost < 2^43) (inf : (phase4aSpanWords start n).all infinityShape = true)
    (cs : List Cell) (valid : cs.all (Cell.rateShape m r)=true) (budget : (cs.map Cell.mass).sum < 2^62)
    (checks : (List.range 16).all (fun h => transformedSource start n h == transformedTarget cs h) = true)
    (e β q : ℝ) (he : 0<e) :
    ((phase4aSpanWords start n).map fun w => (phase4aDecode w).value e β q).sum =
      (cs.map fun c => c.term.value e β q).sum := by
  rw [collect_words _ _ _ _ _ _ he shape.exponents inf,collect_rates _ _ _ _ _ _ valid]
  congr 1
  apply sum_congr rfl
  intro h hh
  have eq := List.all_eq_true.mp checks h (List.mem_range.mpr (mem_range.mp hh))
  rw [geometric_slice shape small cs valid budget h (eq_of_beq eq)]

end
end RefinedBMV.AllNCubic.Interior.LowOrders
