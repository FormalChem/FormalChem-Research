import BoxIntegerAxis

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem mass_diff (r : ℤ) (k d u : ℕ) :
    boxMassDiff r k d u =
      ∑ i ∈ range (k+1), (k.choose i:ℤ)*(22*r)^(k-i)*3^i*boxStepPower i d u := by
  induction d generalizing u with
  | zero =>
    rw [boxMassDiff,show 22*r+3*(u:ℤ)=3*(u:ℤ)+22*r by ring,add_pow]
    apply sum_congr rfl; intro j _
    simp only [boxStepPower,mul_pow]; ring
  | succ d ih =>
    rw [boxMassDiff,ih,ih,←sum_sub_distrib]
    apply sum_congr rfl; intro j _
    rw [boxStepPower]; ring

private theorem ceil_nonneg {x y : ℤ} (hx : 0≤x) (hy : 0<y) : 0≤boxCeilDiv x y := by
  unfold boxCeilDiv
  exact neg_nonneg.mpr (Int.ediv_nonpos_of_nonpos_of_neg (by omega) hy)

private theorem axis_nonneg (r : ℤ) (cap den prec k d u : ℕ) (hr : 0≤r) (hd : 0<den) :
    0≤boxAxisMassUpper r cap den prec k d u := by
  have h : 0≤boxMassDiff r k d u := by
    rw [mass_diff]
    apply sum_nonneg; intro i _
    have := box_step_power_nonneg d i u
    positivity
  apply ceil_nonneg (mul_nonneg (Int.natCast_nonneg _) h)
  exact_mod_cast (show 0<den^k*k.factorial*22^k by positivity)

theorem box_integer_mass_upper_nonneg (s : List BoxAtom) (kb lb prec k l : ℕ)
    (hs : ∀ a ∈ s, 0≤a.betaThirds ∧ 0≤a.qThirds) : 0≤boxMassUpper s kb lb prec k l := by
  apply ceil_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have hw : 0≤boxWeightUpper a prec := ceil_nonneg
    (mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)) (by positivity)
  exact mul_nonneg (mul_nonneg (axis_nonneg _ _ 63 _ _ _ _ (hs _ ha).1 (by decide +kernel)) hw)
    (axis_nonneg _ _ 12 _ _ _ _ (hs _ ha).2 (by decide +kernel))

private theorem atom_major_nonneg (a : BoxAtom) (kb lb k l j : ℕ) (hk : k≤kb) (hl : l≤lb)
    (hr : 0≤a.betaThirds ∧ 0≤a.qThirds) : 0≤(-1)^j*a.majorSigned.raw kb lb k l j := by
  unfold BoxAtom.raw
  by_cases h : a.majorSigned.epsDegree≤j
  · rw [if_pos h]
    change a.epsDegree≤j at h
    simp only [BoxAtom.majorSigned]
    rw [←mul_assoc,mul_sum]
    apply sum_nonneg
    intro i hi
    let t := j-a.epsDegree-i
    have ht : a.epsDegree+i+t=j := by dsimp [t]; have := mem_range.mp hi; omega
    have powj : (-1:ℤ)^j=(-1)^a.epsDegree*(-1)^i*(-1)^t := by rw [←pow_add,←pow_add,ht]
    have sq : (-1:ℤ)^a.epsDegree*(-1)^a.epsDegree=1 := by rw [←mul_pow]; norm_num
    have signs : (-1:ℤ)^j*(-1)^a.epsDegree=(-1)^i*(-1)^t := by
      rw [powj]; linear_combination (-1:ℤ)^i*(-1)^t*sq
    let x := boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep i
    let y := boxAxisInt a.qThirds lb l a.qDegree a.qStep t
    have hx : |x| =x*(-1)^i := box_integer_axis_sign _ hr.1 _ _ _ _ _ hk
    have hy : |y| =y*(-1)^t := box_integer_axis_sign _ hr.2 _ _ _ _ _ hl
    change 0≤((-1:ℤ)^j*(|a.weight| *(-1)^a.epsDegree))*(x*y)
    calc
      0 ≤ |a.weight| *(|x| *|y|) := by positivity
      _ = |a.weight| *(((-1:ℤ)^i*(-1)^t)*(x*y)) := by rw [hx,hy]; ring
      _ = _ := by rw [←signs]; ring
  · simp [h]

theorem box_integer_major_seed_nonneg (s : List BoxAtom) (kb lb prec k l j : ℕ)
    (hk : k≤kb) (hl : l≤lb) (hs : ∀ a ∈ s, 0≤a.betaThirds ∧ 0≤a.qThirds) :
    0≤boxMajorSeed s kb lb prec k l j := by
  have h : 0≤(-1)^j*boxRaw (s.map BoxAtom.majorSigned) kb lb k l j := by
    induction s with
    | nil => simp [boxRaw]
    | cons a s ih =>
      have ha := atom_major_nonneg a kb lb k l j hk hl (hs a (by simp))
      have ht := ih (fun v hv => hs v (by simp [hv]))
      simpa only [boxRaw,List.map_cons,List.sum_cons,mul_add] using add_nonneg ha ht
  unfold boxMajorSeed
  rw [←mul_assoc]
  exact Int.ediv_nonneg (mul_nonneg h (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

end RefinedBMV.AllNCubic.Interior
