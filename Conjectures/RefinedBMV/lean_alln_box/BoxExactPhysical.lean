import BoxExactInputs
import BoxExactSeries
import BoxInputBinding

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

private theorem read_line (e : ℝ) (a b : ℕ → BoxOuter) (k l : ℕ) :
    boxReadOuter e (boxLine a b k) l =
      cauchy (fun i j => boxReadOuter e (a i) j) (fun i j => boxReadOuter e (b i) j) k l := by
  simp [boxReadOuter,box_outer_line_coeff,cauchy,eval₂_finsetSum]

private theorem weighted_line (k l : ℕ) {a b p q : ℕ → ℕ → ℝ} (s z r t : ℝ)
    (ha : ∀ i ≤ k, ∀ j ≤ l, a i j = s*r^i*t^j*p i j)
    (hb : ∀ i ≤ k, ∀ j ≤ l, b i j = z*r^i*t^j*q i j) :
    cauchy a b k l = (s*z*r^k*t^l) * cauchy p q k l := by
  simp only [cauchy,mul_sum]
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro j hj
  have hik := Nat.le_of_lt_succ (mem_range.mp hi)
  have hjl := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [ha _ hik _ hjl,hb _ (Nat.sub_le ..) _ (Nat.sub_le ..),
    show r^k = r^i*r^(k-i) by rw [← pow_add,Nat.add_sub_cancel' hik],
    show t^l = t^j*t^(l-j) by rw [← pow_add,Nat.add_sub_cancel' hjl]]
  ring

private theorem read_triple {a b : ℕ → BoxOuter} {p q : ℕ → ℕ → ℝ} (e s : ℝ) (k l : ℕ)
    (ha : ∀ i ≤ k, ∀ j ≤ l, boxReadOuter e (a i) j = s*3^i*3^j*p i j)
    (hb : ∀ i ≤ k, ∀ j ≤ l, boxReadOuter e (b i) j = s*3^i*3^j*q i j) :
    boxReadOuter e (boxLineTriple a b k) l = s^3*3^k*3^l*cauchy (cauchy p p) q k l := by
  rw [boxLineTriple,read_line,show s^3 = (s*s)*s by ring]
  apply weighted_line
  · intro i hi j hj
    rw [read_line]
    exact weighted_line _ _ _ _ _ _ (fun v hv w hw => ha _ (hv.trans hi) _ (hw.trans hj))
      (fun v hv w hw => ha _ (hv.trans hi) _ (hw.trans hj))
  · exact hb

theorem box_full_exact_physical (kb lb d k l : ℕ) (hk : k≤kb) (hl : l≤lb) (hkd : kb≤d) (hld : lb≤d)
    (e : ℝ) (he : 0 < e) :
    boxReadOuter e (boxFullOuter kb lb d k) l =
      ((kb.factorial:ℝ)*lb.factorial)^3*3^k*3^l*evalRat (boxExactPoly k l) (22*e) := by
  let s : ℝ := (kb.factorial:ℝ)*lb.factorial
  let A (a : BoxExpr) (i j : ℕ) := evalRat (a.poly i j) (22*e)
  have input (v : List BoxAtom) (a : BoxExpr)
      (h : ∀ i j, evalRat (boxAtomsPoly v i j) (22*e) = A a i j)
      (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ l) :
      boxReadOuter e (boxOuterInput v kb lb d i) j = s*3^i*3^j*A a i j := by
    rw [box_read_input _ _ _ _ _ _ (hi.trans hk) (hj.trans hl) (hi.trans (hk.trans hkd)) (hj.trans (hl.trans hld)),h]
    dsimp [boxAxisScale,s]; push_cast; ring
  have g := input boxInputG boxGExpr (fun i j => (box_input_coefficients i j e he).1)
  have b := input boxInputH boxHExpr (fun i j => (box_input_coefficients i j e he).2.1)
  have p := input boxInputP boxPExpr (fun i j => (box_input_coefficients i j e he).2.2.1)
  have q := input boxInputQ boxQExpr (fun i j => (box_input_coefficients i j e he).2.2.2)
  have H := read_triple e s k l g b
  have N := read_triple e s k l p q
  change boxReadOuter e (_-_) l = _
  have sub (a b : BoxOuter) : boxReadOuter e (a-b) l = boxReadOuter e a l-boxReadOuter e b l := by
    simp [boxReadOuter]
  rw [sub,H,N,←mul_sub]
  congr 1
  change _ = evalRat
    ((∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
        (∑ v ∈ range (i+1), ∑ w ∈ range (j+1), boxGExpr.poly v w*boxGExpr.poly (i-v) (j-w))*boxHExpr.poly (k-i) (l-j))-
     (∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
        (∑ v ∈ range (i+1), ∑ w ∈ range (j+1), boxPExpr.poly v w*boxPExpr.poly (i-v) (j-w))*boxQExpr.poly (k-i) (l-j))) (22*e)
  simp [A,cauchy,evalRat]

end
end RefinedBMV.AllNCubic.Interior
