import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4Support
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4Box

namespace W4Ionization.HeliumDianion

structure He4Leaf where
  outer : Bool
  subset : List (Fin 4)
  factors : List (Fin 4 → ℤ)
  cubes : List (Fin 4 × Fin 4 × ℤ × ℤ)
  lower : Fin 4 → ℚ

private def active (leaf : He4Leaf) (i : Fin 4) : Bool :=
  !leaf.outer && leaf.subset.contains i

private def gram (leaf : He4Leaf) (i j : Fin 4) : ℚ :=
  if active leaf i && active leaf j then
    (((leaf.factors.map fun v => v i * v j).sum : ℤ) : ℚ) / 100000000000000
  else 0

private def cube (leaf : He4Leaf) (i j : Fin 4) : ℚ × ℚ :=
  let data := (leaf.cubes.find? (fun entry => entry.1 == i && entry.2.1 == j)).getD (i,j,0,0)
  ((data.2.2.1 : ℚ)/10000000, (data.2.2.2 : ℚ)/10000000)

private def exteriorPair (leaf : He4Leaf) (i : Fin 4) : Bool :=
  leaf.outer && i != 0

private structure PairLine (R : Type) where
  constant : R
  left : R
  right : R

private def triangleLine {R : Type} [Field R] (outer : Bool) (a b cap : R) : PairLine R :=
  let homogeneousSlope := (a^2+b^2)/(a+b)^2
  let constantSlope := 4/cap^2
  ⟨8/cap, (if outer then 0 else 2*a/(a+b) - homogeneousSlope) - constantSlope,
    (if outer then 0 else 2*b/(a+b) - homogeneousSlope) - constantSlope⟩

private def gramLine {R : Type} [Field R] (a b l₁ l₂ c p q : R) : PairLine R :=
  let dx := 2*c/q*a
  let dy := 2*c/q*b
  ⟨3/2*c*p^2 - dx*a - dy*b - 2*c*(1/p-1/q)*(a*(a-l₁)+b*(b-l₂)), dx, dy⟩

private def pairLine (box : He4Box) (leaf : He4Leaf) (i j : Fin 4) : PairLine ℚ :=
  let a := box.mid i
  let b := box.mid j
  if active leaf i && active leaf j then
    let (c,p) := cube leaf i j
    gramLine a b (box.lo i) (box.lo j) c p (p + 1/10000000)
  else triangleLine (exteriorPair leaf i) a b (box.hi i + box.hi j)

private def momentValueRat (a : ℚ) : ℚ :=
  if a < 37/20 then -a/(2*(39/25)*(37/20))
  else (a-37/20)^2 - 1/(2*(39/25))

private def momentForceRat (a : ℚ) : ℚ :=
  if a < 37/20 then -1/(2*(39/25)*(37/20)) else 2*(a-37/20)

private def constantTerm (box : He4Box) (leaf : He4Leaf) : ℚ :=
  let a := box.mid 0
  3/10*(momentValueRat a - momentForceRat a * a) +
    (he4Pairs.map fun (i,j) => (pairLine box leaf i j).constant).sum

private def linearTerm (box : He4Box) (leaf : He4Leaf) (i : Fin 4) : ℚ :=
  -2 + (if i = 0 then 3/10 * momentForceRat (box.mid 0) else if leaf.outer then 15/13 else 0) +
    (he4Pairs.map fun (j,k) => if i = j then (pairLine box leaf j k).left
      else if i = k then (pairLine box leaf j k).right else 0).sum

private def quadraticTerm (leaf : He4Leaf) (i : Fin 4) : ℚ :=
  -(∑ j, gram leaf i j)/2

private def checkPair (box : He4Box) (leaf : He4Leaf) (i j : Fin 4) : Bool :=
  if active leaf i && active leaf j then
    let (c,p) := cube leaf i j
    let q := p + 1/10000000
    let k := gram leaf i j
    let a := box.mid i
    let b := box.mid j
    decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < p ∧ 0 < k ∧ c^3 ≤ k ∧ k < (c+1/10000000)^3 ∧
      p^3 ≤ 4+a^2+b^2 ∧ 4+a^2+b^2 < q^3)
  else decide (0 < box.hi i + box.hi j ∧ (exteriorPair leaf i = true ∨ 0 < box.mid i + box.mid j))

private def checkCoordinate (box : He4Box) (leaf : He4Leaf) (i : Fin 4) : Bool :=
  let m := linearTerm box leaf i
  let q := quadraticTerm leaf i
  decide (q ≤ 0) &&
    (he4BoxPoints (box.lo i) (box.hi i)).all
      (fun r => decide (leaf.lower i ≤ m*r+q*r^2-he4ScreenRat r))

def checkHe4Leaf (box : He4Box) (leaf : He4Leaf) : Bool :=
  (he4Pairs.all fun (i,j) => checkPair box leaf i j) &&
    ((List.finRange 4).all (checkCoordinate box leaf) &&
    decide (25 ≤ constantTerm box leaf + ∑ i, leaf.lower i))

private theorem cast_moment (a : ℚ) : (momentValueRat a : ℝ) = he4Moment a := by
  unfold momentValueRat he4Moment
  have hb : ((37/20 : ℚ) : ℝ) = 37/20 := by norm_num
  by_cases h : a < 37/20
  · have hh : (a : ℝ) < 37/20 := by
      rw [← hb, Rat.cast_lt]
      exact h
    simp [h, hh]
  · have hh : ¬ (a : ℝ) < 37/20 := by
      rw [← hb, Rat.cast_lt]
      exact h
    simp [h, hh]

private theorem cast_force (a : ℚ) : (momentForceRat a : ℝ) = he4MomentForce a := by
  unfold momentForceRat he4MomentForce
  have hb : ((37/20 : ℚ) : ℝ) = 37/20 := by norm_num
  by_cases h : a < 37/20
  · have hh : (a : ℝ) < 37/20 := by
      rw [← hb, Rat.cast_lt]
      exact h
    simp [h, hh]
  · have hh : ¬ (a : ℝ) < 37/20 := by
      rw [← hb, Rat.cast_lt]
      exact h
    simp [h, hh]

private noncomputable def realRow (leaf : He4Leaf) (v : Fin 4 → ℤ) (i : Fin 4) : ℝ :=
  if active leaf i then (v i : ℝ)/10000000 else 0

private theorem cast_gram (leaf : He4Leaf) (i j : Fin 4) :
    (gram leaf i j : ℝ) = ((leaf.factors.map (realRow leaf)).map fun v => v i * v j).sum := by
  by_cases h : (active leaf i && active leaf j) = true
  · obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp h
    rw [gram, ite_eq_left h]
    induction leaf.factors with
    | nil => norm_num
    | cons v rows ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      simp [realRow, hi, hj]
      all_goals ring
  · have hzero (v : Fin 4 → ℤ) : realRow leaf v i * realRow leaf v j = 0 := by
      rcases Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr h) with hi | hj
      · simp [realRow, hi]
      · simp [realRow, hj]
    rw [gram, ite_eq_right h, Rat.cast_zero]
    induction leaf.factors with
    | nil => rfl
    | cons v rows ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, hzero, ← ih, zero_add]

private theorem pair_check_sound (box : He4Box) (leaf : He4Leaf)
    (x : He4Config) (hbox : box.Mem (he4Radius x)) (i j : Fin 4) (hij : i ≠ j)
    (hinj : Function.Injective x) (h : checkPair box leaf i j = true) :
    ((pairLine box leaf i j).constant : ℝ) +
      (pairLine box leaf i j).left * he4Radius x i + (pairLine box leaf i j).right * he4Radius x j ≤
      (if exteriorPair leaf i then 4 / ‖x i-x j‖ else he4Pair x i j) +
        (gram leaf i j : ℝ)*‖x i-x j‖^2/2 := by
  have hd : 0 < ‖x i-x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hij (hinj e)))
  have htri : ‖x i-x j‖ ≤ he4Radius x i + he4Radius x j := norm_sub_le _ _
  unfold checkPair at h
  unfold pairLine
  by_cases hm : (active leaf i && active leaf j) = true
  · have hno : exteriorPair leaf i = false := by
      cases houter : leaf.outer <;> simp [active, houter, exteriorPair] at hm ⊢
    simp only [hm, ite_true, hno, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    generalize hc : cube leaf i j = cp at h ⊢
    obtain ⟨c,p⟩ := cp
    obtain ⟨ha0,hb0,hc0,hp0,_,hck,_,hpc,hqc⟩ := h
    simp only [gramLine]
    push_cast
    have hqcR : ((4 + box.mid i^2 + box.mid j^2 : ℚ) : ℝ) ≤
        (((p+1/10000000)^3 : ℚ) : ℝ) := Rat.cast_le.mpr hqc.le
    push_cast at hqcR
    have ht := he4Gram_tangent (he4Radius x i) (he4Radius x j) ‖x i-x j‖
      (box.mid i) (box.mid j) (box.lo i) (box.lo j) (gram leaf i j) c p
      (p + 1/10000000) hd (by exact_mod_cast ha0) (by exact_mod_cast hb0) (hbox i).1 (hbox j).1
      (by push_cast [He4Box.mid]; linarith only [(hbox i).1,(hbox i).2])
      (by push_cast [He4Box.mid]; linarith only [(hbox j).1,(hbox j).2])
      (by exact_mod_cast hc0) (by exact_mod_cast hck) (by exact_mod_cast hp0)
      (by have hp : (0 : ℝ) < p := by exact_mod_cast hp0
          positivity)
      (by exact_mod_cast hpc) hqcR
    unfold he4Pair
    convert ht using 1
    all_goals ring
  · have hm' : (active leaf i && active leaf j) = false := Bool.eq_false_of_not_eq_true hm
    simp only [hm', Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
    have hg : gram leaf i j = 0 := by simp [gram, hm']
    obtain ⟨hcap, hm⟩ := h
    have ht := he4Constant_tangent (he4Radius x i) (he4Radius x j) ‖x i-x j‖
      (box.hi i + box.hi j) hd htri (by exact_mod_cast hcap)
    cases ho : exteriorPair leaf i
    · have hab : 0 < box.mid i + box.mid j := by simpa [ho] using hm
      have hbase := he4Homogeneous_tangent (he4Radius x i) (he4Radius x j) ‖x i-x j‖
        (box.mid i) (box.mid j) hd htri (by exact_mod_cast hab)
      simp only [triangleLine, Bool.false_eq_true, ite_false, hg, Rat.cast_zero,
        zero_mul, zero_div, add_zero, he4Pair]
      push_cast
      convert add_le_add ht hbase using 1
      all_goals ring
    · simp only [triangleLine, ite_true, hg, Rat.cast_zero, zero_mul, zero_div, add_zero]
      push_cast
      convert ht using 1
      all_goals ring

private theorem checkCoordinate_sound (box : He4Box) (leaf : He4Leaf)
    (r : Fin 4 → ℝ) (hbox : box.Mem r) (i : Fin 4) (h : checkCoordinate box leaf i = true) :
    (leaf.lower i : ℝ) ≤ (linearTerm box leaf i : ℝ)*r i +
      (quadraticTerm leaf i : ℝ)*r i^2 - he4Screen (r i) := by
  simp only [checkCoordinate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine he4BoxPoints_lower _ _ _ _ _ _ (hbox i).1 (hbox i).2 (by exact_mod_cast h.1) ?_
  intro p hp
  rw [← he4Screen_cast]
  exact_mod_cast h.2 p hp

private theorem gram_sum_bound (x : He4Config) (leaf : He4Leaf) :
    (he4Pairs.map fun (i,j) => (gram leaf i j : ℝ)*‖x i-x j‖^2/2).sum ≤
      ∑ i, -(quadraticTerm leaf i : ℝ)*he4Radius x i^2 := by
  have h := he4Gram_eliminate x (leaf.factors.map (realRow leaf))
  simp_rw [← cast_gram] at h
  simpa only [quadraticTerm, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_sum, neg_div, neg_neg] using h

private theorem pair_split (x : He4Config) (i j : Fin 4) :
    he4Pair x i j = 4 / ‖x i-x j‖ + (he4Radius x i^2 + he4Radius x j^2) / ‖x i-x j‖ := by
  rw [he4Pair, ← add_div, add_assoc]

private theorem sum_affine (box : He4Box) (leaf : He4Leaf) (x : He4Config)
    (hbox : box.Mem (he4Radius x)) (hmono : Monotone (he4Radius x))
    (hx : Function.Injective x)
    (h : ∀ p ∈ he4Pairs, checkPair box leaf p.1 p.2 = true) :
    (constantTerm box leaf : ℝ) +
      ∑ i, ((linearTerm box leaf i : ℝ)*he4Radius x i +
        (quadraticTerm leaf i : ℝ)*he4Radius x i^2 - he4Screen (he4Radius x i)) ≤
      he4SortedPotential x := by
  have pair (i j : Fin 4) (hne : i ≠ j) (hp : (i,j) ∈ he4Pairs) :=
    pair_check_sound box leaf x hbox i j hne hx (h (i,j) hp)
  have h01 := pair 0 1 (by decide) (by simp [he4Pairs])
  have h02 := pair 0 2 (by decide) (by simp [he4Pairs])
  have h03 := pair 0 3 (by decide) (by simp [he4Pairs])
  have h12 := pair 1 2 (by decide) (by simp [he4Pairs])
  have h13 := pair 1 3 (by decide) (by simp [he4Pairs])
  have h23 := pair 2 3 (by decide) (by simp [he4Pairs])
  have hG := gram_sum_bound x leaf
  have hM := mul_le_mul_of_nonneg_left
    (he4Moment_tangent (box.mid 0) (he4Radius x 0)) (show 0 ≤ (3/10 : ℝ) by norm_num)
  have hO := he4Outer_bound x hmono hx
  have hP12 := pair_split x 1 2
  have hP13 := pair_split x 1 3
  have hP23 := pair_split x 2 3
  simp only [he4SortedPotential, constantTerm, linearTerm, he4Pairs, Fin.sum_univ_four,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hG ⊢
  norm_num only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    ite_true, ite_false, eq_self] 
  push_cast
  rw [cast_moment, cast_force]
  cases ho : leaf.outer <;>
    simp [exteriorPair, ho] at h01 h02 h03 h12 h13 h23 ⊢
  · nlinarith only [h01,h02,h03,h12,h13,h23,hG,hM]
  · nlinarith only [h01,h02,h03,h12,h13,h23,hG,hM,hO,hP12,hP13,hP23]

theorem checkHe4Leaf_sound (box : He4Box) (leaf : He4Leaf) (x : He4Config)
    (hbox : box.Mem (he4Radius x)) (hmono : Monotone (he4Radius x))
    (hx : Function.Injective x) (h : checkHe4Leaf box leaf = true) :
    25 ≤ he4SortedPotential x := by
  simp only [checkHe4Leaf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpair, hcoords, h25⟩ := h
  have hc (i : Fin 4) := checkCoordinate_sound box leaf (he4Radius x) hbox i
    (hcoords i (by simp))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  have h25' : (25 : ℝ) ≤ (constantTerm box leaf : ℝ) + ∑ i, (leaf.lower i : ℝ) := by
    exact_mod_cast h25
  refine (h25'.trans (add_le_add le_rfl hs)).trans (sum_affine box leaf x hbox hmono hx ?_)
  rintro ⟨i,j⟩ hp
  exact hpair (i,j) hp

end W4Ionization.HeliumDianion
