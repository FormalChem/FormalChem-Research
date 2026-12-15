import InteriorCalculus

namespace RefinedBMV.AllNCubic
open Finset
noncomputable section

/-- Geometric variables in the ordered open triangle. -/
def iA (e x : ℝ) := Real.exp (-e*x)
def iB (e x y : ℝ) := Real.exp (-e*(x+y))
def iV (e y : ℝ) := Real.exp (-e*(-y))

def iD (e : ℝ) (he : 0 < e) : InteriorJet :=
  let la := InteriorJet.ofX (ellJet e he)
  let lb := InteriorJet.ofBeta (ellJet e he)
  let lq := InteriorJet.ofQ (ellJet e he)
  let a := InteriorJet.ofX (Jet.rate (-1-e))
  let b := InteriorJet.ofBeta (Jet.rate (-1-e))
  let v := InteriorJet.ofQ (Jet.rate (-e))
  let center := InteriorJet.rate (-2/3) (-1/3)
  ((lq.sub (la.mul b)).add ((lb.mul a).mul v)).sub
    ((((la.mul lb).mul lq).mul center).smul ((1+e)*(1+2*e)/2))

private theorem geometric_one (n : ℕ) (x : ℝ) :
    (1-x)*(∑ k ∈ range (n+1), x^(k+1)) = x*(1-x^(n+1)) := by
  simp only [pow_succ,← sum_mul]
  linear_combination x * geom_sum_mul_neg x (n+1)

private theorem triangle_geom (n : ℕ) {a b : ℝ} (hab : a < b) :
    ((1-a)*(1-b)*(b-a))*deltaKernel n 3 ![a,b,1] =
      mass n * ((1-a)*b*(1-b^(n+1))-(1-b)*a*(1-a^(n+1))) -
      ((1-a)*(1-b)*(b-a)) * (a*b)^((n:ℝ)/3) := by
  rw [kernel_geometric n hab]
  simp only [one_pow,mul_one]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_sub_distrib]
  have hx := geometric_one n a
  have hy := geometric_one n b
  have hi := mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')
  linear_combination (mass n)*(1-a)*hy - (mass n)*(1-b)*hx +
    (mass n)*(1-a)*(1-b)*((∑ k ∈ range (n+1), b^(k+1)) -
      (∑ k ∈ range (n+1), a^(k+1)))*hi

theorem interior_order (e : ℝ) (he : 0 < e) {x y : ℝ} (h : Chart x y) :
    0 < iA e x ∧ iA e x < iB e x y ∧ iB e x y < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr ?_,Real.exp_lt_one_iff.mpr ?_⟩
  · nlinarith [mul_neg_of_pos_of_neg he h.2]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos he) h.1

private theorem chart_identities (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    let e := (n:ℝ)⁻¹
    let b := iA e u
    gapL e u = n*(1-b) ∧ (Jet.rate (-1-e)).val u = b^(n+1) ∧
    (b*b)^((n:ℝ)/3) = Real.exp ((-2/3)*u) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  dsimp only
  refine ⟨by simp [gapL,iA,mul_comm],?_,?_⟩
  · dsimp only [iA,Jet.rate]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; field_simp; ring
  · simp only [iA,← Real.exp_add,← Real.exp_mul]
    congr 1; field_simp; ring

theorem interior_diag (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    let e := (n:ℝ)⁻¹
    let b := iA e u
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    gapL e u ^ 2 * deltaKernel n 3 ![b,b,1] =
      mass n * (n:ℝ)^2 * (boundaryH e he).val u := by
  dsimp only
  let e := (n:ℝ)⁻¹
  let b := iA e u
  obtain ⟨hL,hb,hc⟩ := chart_identities n hn u
  change gapL e u = _ at hL
  change Real.exp ((-1-e)*u) = b^(n+1) at hb
  change (b*b)^((n:ℝ)/3) = _ at hc
  change gapL e u^2 * deltaKernel n 3 ![b,b,1] = _
  rw [kernel_diagonal]
  simp only [one_pow,mul_one]
  dsimp only [boundaryH,ellJet,Jet.smul,Jet.mul,Jet.add,Jet.const,Jet.sub,Jet.rate]
  change gapL e u^2 * _ = mass n*(n:ℝ)^2 *
    (1-Real.exp ((-1-e)*u)*(1+(1+e)*gapL e u) -
     ((1+e)*(1+2*e)/2)*(gapL e u * gapL e u * Real.exp ((-2/3)*u)))
  rw [hL,hb,hc]
  change (n*(1-b):ℝ)^2 * _ = _
  have hd := weighted_geometric n b
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm : mass n * (1+e)*(1+2*e)*(n:ℝ)^2/2 = 1 := by
    convert mass_formula n using 1
    dsimp [e]; field_simp
  have hk : (n:ℝ)+1 = (1+e)*n := by dsimp [e]; field_simp
  rw [hk] at hd
  linear_combination (mass n)*(n:ℝ)^2*hd +
    (n:ℝ)^2*(1-b)^2*Real.exp ((-2/3)*u)*hm

theorem interior_distinct (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (h : Chart x y) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    let a := iA e x
    let b := iB e x y
    gapL e x * gapL e (x+y) * gapL e (-y) * deltaKernel n 3 ![a,b,1] =
      mass n*(n:ℝ)^2 * (iD e he).val x y := by
  let e := (n:ℝ)⁻¹
  let a := iA e x
  let b := iB e x y
  let v := iV e y
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < e := inv_pos.mpr hn'
  have ha := interior_order e he h
  have hav : a = b*v := by
    dsimp [a,b,v,iA,iB,iV]; rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hLa,htA,_⟩ := chart_identities n hn x
  obtain ⟨hLb,htB,_⟩ := chart_identities n hn (x+y)
  obtain ⟨hLq,_,_⟩ := chart_identities n hn (-y)
  change gapL e x = n*(1-a) at hLa
  change gapL e (x+y) = n*(1-b) at hLb
  change gapL e (-y) = n*(1-v) at hLq
  change Real.exp ((-1-e)*x) = a^(n+1) at htA
  change Real.exp ((-1-e)*(x+y)) = b^(n+1) at htB
  have hc : (a*b)^((n:ℝ)/3) = Real.exp ((-2/3)*x+(-1/3)*y) := by
    dsimp [a,b,iA,iB,e]; rw [← Real.exp_add,← Real.exp_mul]; congr 1; field_simp; ring
  have hm : mass n*(1+e)*(1+2*e)*(n:ℝ)^2/2 = 1 := by
    convert mass_formula n using 1
    dsimp [e]; field_simp
  have hg := triangle_geom n ha.2.1
  change (1-a)*(1-b)*(b-a)*deltaKernel n 3 ![a,b,1] =
    mass n*((1-a)*b*(1-b^(n+1))-(1-b)*a*(1-a^(n+1))) -
      (1-a)*(1-b)*(b-a)*(a*b)^((n:ℝ)/3) at hg
  change gapL e x*gapL e (x+y)*gapL e (-y)*deltaKernel n 3 ![a,b,1] =
    mass n*(n:ℝ)^2*(iD e he).val x y
  dsimp only [iD,InteriorJet.ofX,InteriorJet.ofQ,InteriorJet.ofBeta,InteriorJet.rate,
    InteriorJet.sub,InteriorJet.add,InteriorJet.mul,InteriorJet.smul,Jet.rate,ellJet]
  rw [hLa,hLb,hLq,htA,htB,← hc]
  change _ = _ * ((n*(1-v) + -1*(n*(1-a)*b^(n+1)) +
    n*(1-b)*a^(n+1)*v) + -1*((1+e)*(1+2*e)/2*(n*(1-a)*(n*(1-b))*(n*(1-v))*(a*b)^((n:ℝ)/3))))
  apply (mul_left_inj' (ha.1.trans ha.2.1).ne').mp
  generalize hx : deltaKernel n 3 ![a,b,1] = K at *
  generalize ht₁ : a^(n+1) = A at *
  generalize ht₂ : b^(n+1) = B at *
  generalize hcent : (a*b)^((n:ℝ)/3) = M at *
  rw [hav] at *
  linear_combination (n:ℝ)^3*hg + (n:ℝ)^3 * b*(1-b*v)*(1-b)*(1-v)*M*hm

end
end RefinedBMV.AllNCubic
