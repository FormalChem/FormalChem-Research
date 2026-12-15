import Conjectures.CoupledCluster.CCH4FirstPrinciples

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace W4_CoupledCluster.CCH4PolyEnvelope
open CCH4 CCIntervalNorm CCIntervalNorm.PackedInt Matrix Set
open scoped Matrix.Norms.L2Operator

noncomputable section

def closedTube := Icc (2799/1000 : ℝ) (3501/1000)

def coord (r : ℝ) : ℝ :=
  ((3501/1000)^2 - r^2) / ((3501/1000)^2 - (2799/1000)^2)

theorem coord_mem {r : ℝ} (hr : r ∈ closedTube) : coord r ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := hr
  unfold coord
  constructor
  · apply div_nonneg _ (by norm_num)
    nlinarith
  · rw [div_le_iff₀ (by norm_num)]
    nlinarith

private def domain : RatInterval := ⟨2799/1000,3501/1000,by norm_num⟩

private theorem positive_check : ∀ p, (lambda ao p).ok domain = true ∧
    0 < ((lambda ao p).box domain).lo := by decide +kernel

theorem overlap_positive (r : ℝ) (hr : r ∈ closedTube) (p : AO) :
    0 < (lambda ao p).val r := by
  have hm : domain.Mem r := by
    simpa only [RatInterval.Mem,domain,Rat.cast_div,Rat.cast_ofNat] using And.intro hr.1 hr.2
  have hpos : (0:ℝ) < (((lambda ao p).box domain).lo:ℝ) :=
    by exact_mod_cast (positive_check p).2
  exact hpos.trans_le ((lambda ao p).sound hm (positive_check p).1).1.1

def outer (b q : Amp) : Mat 10 := fun i j => b i * q j
def revAmp (b : Amp) : Amp := WithLp.toLp 2 (fun i => b i.rev)

private def entry (b q : Amp) (i k l : Fin 10) : ℝ :=
  (if k = l.rev then q i else 0) - (if k = i then b l else 0) - (if l = i then b k else 0)

private theorem entry_symm (b q : Amp) (i k l : Fin 10) :
    entry b q i k l = entry b q i l k := by
  have he : k = l.rev ↔ l = k.rev := eq_comm.trans Fin.rev_eq_iff
  simp only [entry, he]
  ring

private theorem entry_dot (b q : Amp) (i j : Fin 10) :
    ∑ k, ∑ l, entry b q i k l * entry b q j k l =
      q i * (10*q j - 2*b j.rev) -
        2 * (b i.rev*q j - (if i = j then ‖b‖^2 else 0) - b j * b i) := by
  have htr : ∑ l : Fin 10, entry b q j l.rev l = 10*q j - 2*b j.rev := by
    simp [entry, Fin.rev_eq_iff, Finset.sum_sub_distrib]
    ring
  have hrow : ∑ l, b l * entry b q j i l =
      b i.rev*q j - (if i = j then ‖b‖^2 else 0) - b j * b i := by
    have he (l : Fin 10) : i = l.rev ↔ l = i.rev := eq_comm.trans Fin.rev_eq_iff
    simp only [entry, he, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hij : i = j <;> simp [hij, sq]
  conv_lhs => enter [2,k,2,l,1]; unfold entry
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k l => if k = l.rev then q i * entry b q j k l else 0)]
  rw [Finset.sum_comm (f := fun k l => if k = i then b l * entry b q j k l else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, htr, hrow]
  simp_rw [entry_symm b q j _ i]
  rw [hrow]
  ring

theorem curvature_gram_general (b q : Amp) :
    curvature b q * (curvature b q)ᵀ =
      (10:ℝ) • outer q q + (2:ℝ) • outer b b + (2 * ‖b‖^2) • (1 : Mat 10) -
      (2:ℝ) • (outer q (revAmp b) + outer (revAmp b) q) := by
  let e := (finTwoArrowEquiv (Fin 10)).symm.trans
    (finFunctionFinEquiv (m := 10) (n := 2))
  ext i j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have ha (k l : Fin 10) :
      (finFunctionFinEquiv (m := 10) (n := 2)).symm (e (k,l)) = ![k,l] :=
    finFunctionFinEquiv.symm_apply_apply _
  simp only [Matrix.transpose_apply, curvature, ha, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, outer]
  change ∑ k, ∑ l, entry b q i k l * entry b q j k l =
    10 * (q i*q j) + 2 * (b i*b j) + 2*‖b‖^2 * (if i = j then 1 else 0) -
      2 * (q i*b j.rev + b i.rev*q j)
  rw [entry_dot]
  split <;> ring

/-- Four-index character transform before division by the overlap factors. -/
def raw (r : ℝ) (p q u v : AO) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, (sign p a * sign q b * sign u c * sign v d : ℤ) *
    (coulomb ao a b c d).val r

private theorem raw_reduction (r : ℝ) (p q u v : AO) (h : CCH4.flip p q = CCH4.flip u v) :
    raw r p q u v = 4 * ∑ b, ∑ c, ∑ d,
      (sign q b * sign u c * sign v d : ℤ) * (coulomb ao 0 b c d).val r := by
  have hs : ∀ p q u v, CCH4.flip p q = CCH4.flip u v → ∀ a b c d,
      sign p a * sign q (CCH4.flip a b) * sign u (CCH4.flip a c) * sign v (CCH4.flip a d) =
      sign q b * sign u c * sign v d := by decide +kernel
  have hf : ∀ a b, CCH4.flip a (CCH4.flip a b) = b := by decide +kernel
  have hz : ∀ a, CCH4.flip a 0 = a := by decide +kernel
  rw [raw, show (4:ℝ) = ∑ _ : AO, (1:ℝ) by simp [AO], Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [one_mul]
  let e := Function.Involutive.toPerm (CCH4.flip a) (hf a)
  refine Fintype.sum_equiv e.symm _ _ fun b => Fintype.sum_equiv e.symm _ _ fun c =>
    Fintype.sum_equiv e.symm _ _ fun d => ?_
  have he (i : AO) : i = CCH4.flip a (e.symm i) := (e.apply_symm_apply i).symm
  conv_lhs => rw [he b, he c, he d, hs p q u v h]
  have hk := (key_symmetries 0 (e.symm b) (e.symm c) (e.symm d)).2.2 a
  rw [hz] at hk
  unfold coulomb
  rw [hk]

private theorem mul_eval (a b : G) (r : ℝ) : (a*b).val r = a.val r * b.val r := rfl

theorem moERI_raw (r : ℝ) (p q u v : AO) (h : CCH4.flip p q = CCH4.flip u v) :
    (moERI ao p q u v).val r = raw r p q u v / (16 *
      (Real.sqrt ((lambda ao p).val r) * Real.sqrt ((lambda ao q).val r) *
        Real.sqrt ((lambda ao u).val r) * Real.sqrt ((lambda ao v).val r))) := by
  rw [raw_reduction r p q u v h, moERI, ite_eq_left h]
  simp only [mul_eval, G.lit, G.recip, G.root, G.total_val,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast]
  ring

theorem moERI_swap (r : ℝ) (p q u v : AO) :
    (moERI ao p q u v).val r = (moERI ao q p u v).val r := by
  have hc : ∀ a b, CCH4.flip a b = CCH4.flip b a := by decide +kernel
  by_cases h : CCH4.flip p q = CCH4.flip u v
  · rw [moERI_raw r p q u v h, moERI_raw r q p u v ((hc q p).trans h), mul_comm
      (Real.sqrt ((lambda ao q).val r)) (Real.sqrt ((lambda ao p).val r))]
    refine congrArg (fun x : ℝ => x / _) ?_
    unfold raw
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [coulomb, (key_symmetries a b c d).1, mul_comm (sign p a) (sign q b)]
  · simp only [moERI, hc q p, ite_eq_right h]

theorem moERI_exchange (r : ℝ) (p q u v : AO) :
    (moERI ao p q u v).val r = (moERI ao u v p q).val r := by
  by_cases h : CCH4.flip p q = CCH4.flip u v
  · rw [moERI_raw r p q u v h, moERI_raw r u v p q h.symm]
    have hr : raw r p q u v = raw r u v p q := by
      unfold raw
      simp_rw [← Fintype.sum_prod_type']
      let e : (AO × AO × AO × AO) ≃ (AO × AO × AO × AO) :=
        ⟨fun ⟨a,b,c,d⟩ => (c,d,a,b), fun ⟨c,d,a,b⟩ => (a,b,c,d), fun _ => rfl, fun _ => rfl⟩
      refine Fintype.sum_equiv e _ _ fun ⟨a,b,c,d⟩ => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      simp only [coulomb, (key_symmetries a b c d).2.1, Int.cast_mul]
      ring
    rw [hr]
    ring
  · simp only [moERI, ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem double_swap (r : ℝ) (p q u v : AO) :
    (moERI ao p q u v).val r = (moERI ao q p v u).val r := by
  rw [moERI_swap r p q, moERI_exchange r q p, moERI_swap r u v, moERI_exchange]

private theorem cross_swap (r : ℝ) :
    (moERI ao 0 3 1 2).val r = (moERI ao 2 1 3 0).val r :=
  (double_swap r 0 3 1 2).trans (moERI_exchange r 3 0 2 1)

theorem h4_Q_eq_rev_B (r : ℝ) : (Q r : Fin 10 → ℝ) = (B r : Fin 10 → ℝ) ∘ Fin.rev := by
  funext i
  have hs (a b c d : G) (h₁ : a.val r = c.val r) (h₂ : b.val r = d.val r) :
      (G.lit 1 * (a-b)).val r = (G.lit 1 * (c-d)).val r := by
    change (G.lit 1).val r * (a.val r - b.val r) = (G.lit 1).val r * (c.val r - d.val r)
    rw [h₁, h₂]
  fin_cases i
  · exact hs (moERI ao 1 3 1 3) (G.lit 0) _ _
      (double_swap r 1 3 1 3) rfl
  · exact hs (moERI ao 1 2 1 2) (G.lit 0) _ _
      (double_swap r 1 2 1 2) rfl
  · exact hs (moERI ao 0 2 1 3) (moERI ao 0 3 1 2) _ _
      (double_swap r 0 2 1 3) (cross_swap r)
  · exact hs (moERI ao 0 2 1 3) (G.lit 0) _ _
      (double_swap r 0 2 1 3) rfl
  · exact hs (G.lit 0) (moERI ao 0 3 1 2) _ _
      rfl (cross_swap r)
  · exact hs (G.lit 0) (moERI ao 0 3 1 2) _ _
      rfl (cross_swap r)
  · exact hs (moERI ao 0 2 1 3) (G.lit 0) _ _
      (double_swap r 0 2 1 3) rfl
  · exact hs (moERI ao 0 2 1 3) (moERI ao 0 3 1 2) _ _
      (double_swap r 0 2 1 3) (cross_swap r)
  · exact hs (moERI ao 0 3 0 3) (G.lit 0) _ _
      (double_swap r 0 3 0 3) rfl
  · exact hs (moERI ao 0 2 0 2) (G.lit 0) _ _
      (double_swap r 0 2 0 2) rfl

theorem h4_hessian_gram_identity (r : ℝ) :
    C r * (C r)ᵀ = (6:ℝ) • outer (Q r) (Q r) + (2:ℝ) • outer (B r) (B r) +
      (2 * ‖B r‖^2) • (1 : Mat 10) := by
  have h : revAmp (B r) = Q r := by
    ext i
    exact (congrFun (h4_Q_eq_rev_B r) i).symm
  rw [C, curvature_gram_general, h]
  module

end

def scale : ℕ := 10^20
def precision : ℕ := 10^95

instance : NeZero scale := ⟨by decide⟩
instance : NeZero precision := ⟨by decide⟩

/-- Endpoints in units of 1/D. Enclosure implies the endpoints are ordered. -/
structure IntInterval (D : ℕ := scale) where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

namespace IntInterval

variable {D S : ℕ} {I J : IntInterval D} {x y : ℝ}

def Mem (I : IntInterval D) (x : ℝ) : Prop := I.lo ≤ x * D ∧ x * D ≤ I.hi

def add (I J : IntInterval D) : IntInterval D := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : IntInterval D) : IntInterval D := ⟨-I.hi, -I.lo⟩
def sub (I J : IntInterval D) := I.add J.neg
def point (a : ℤ) : IntInterval D := ⟨a * D, a * D⟩

theorem mem_point (a : ℤ) : (point (D := D) a).Mem a := by simp [Mem,point]
theorem mem_add (hx : I.Mem x) (hy : J.Mem y) : (I.add J).Mem (x+y) := by
  simpa only [Mem, add, Int.cast_add, add_mul] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem mem_neg (hx : I.Mem x) : I.neg.Mem (-x) := by
  simpa only [Mem, neg, Int.cast_neg, neg_mul] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
theorem mem_sub (hx : I.Mem x) (hy : J.Mem y) : (I.sub J).Mem (x-y) := by
  simpa only [sub, sub_eq_add_neg] using mem_add hx (mem_neg hy)

/-- Integer division by a positive denominator, with directed rounding. -/
def out (l u : ℤ) (d : ℕ) : IntInterval D := ⟨l/d, -((-u)/d)⟩

theorem out_mem {l u : ℤ} {d : ℕ} (hd : 0 < d)
    (hl : (l:ℝ) ≤ x * D * d) (hu : x * D * d ≤ u) : (out (D := D) l u d).Mem x := by
  have h (z : ℤ) : ((z / (d:ℤ) : ℤ) : ℝ) * d ≤ z := by
    exact_mod_cast Int.ediv_mul_le z (show (d:ℤ) ≠ 0 by positivity)
  have hd' : (0:ℝ) < d := by positivity
  refine ⟨le_of_mul_le_mul_right ((h l).trans hl) hd', ?_⟩
  apply le_of_mul_le_mul_right _ hd'
  simp only [out, Int.cast_neg, neg_mul]
  have hn := h (-u)
  rw [Int.cast_neg] at hn
  linarith

def rescale (S : ℕ) (I : IntInterval D) : IntInterval S := out (I.lo*S) (I.hi*S) D

def mul (I J : IntInterval D) : IntInterval D :=
  out (min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)))
      (max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))) D

private theorem affine {a b t s l u : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (h₁ : l ≤ a * s ∧ a * s ≤ u) (h₂ : l ≤ b * s ∧ b * s ≤ u) :
    l ≤ t * s ∧ t * s ≤ u := by
  rcases le_total 0 s with hs | hs
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha hs),
      (mul_le_mul_of_nonneg_right hb hs).trans h₂.2⟩
  · exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb hs),
      (mul_le_mul_of_nonpos_right ha hs).trans h₁.2⟩

theorem mem_rescale [NeZero D] (hx : I.Mem x) (S : ℕ) : (I.rescale S).Mem x := by
  apply out_mem (NeZero.pos D)
  · push_cast
    rw [mul_right_comm x]
    exact mul_le_mul_of_nonneg_right hx.1 (by positivity)
  · push_cast
    rw [mul_right_comm x]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity)

theorem mem_mul [NeZero D] (hx : I.Mem x) (hy : J.Mem y) : (I.mul J).Mem (x*y) := by
  refine out_mem (NeZero.pos D) ?_ ?_
  all_goals
    rw [mul_assoc (x*y), mul_mul_mul_comm x y]
    push_cast
  all_goals
    first
    | refine (affine hx.1 hx.2 (s := y * D) (u := max (max ((I.lo:ℝ)*J.lo) (I.lo*J.hi))
        (max (I.hi*J.lo) (I.hi*J.hi))) ?_ ?_).1
    | refine (affine hx.1 hx.2 (s := y * D) (l := min (min ((I.lo:ℝ)*J.lo) (I.lo*J.hi))
        (min (I.hi*J.lo) (I.hi*J.hi))) ?_ ?_).2
  all_goals
    rw [mul_comm _ (y * D)]
    apply affine hy.1 hy.2 <;> first | (rw [mul_comm (J.lo : ℝ)]; grind) | (rw [mul_comm (J.hi : ℝ)]; grind)

def posInv (I : IntInterval D) : IntInterval D :=
  ⟨(D:ℤ)^2 / I.hi, -(-((D:ℤ)^2) / I.lo)⟩

def inv (I : IntInterval D) : IntInterval D :=
  if I.hi < 0 then I.neg.posInv.neg else I.posInv

def div (I J : IntInterval D) := I.mul J.inv

theorem mem_posInv [NeZero D] (hp : 0 < I.lo) (hx : I.Mem x) : I.posInv.Mem x⁻¹ := by
  have hl : (0:ℝ) < I.lo := by exact_mod_cast hp
  have h := hl.trans_le hx.1
  have hu := h.trans_le hx.2
  have hx' : 0 < x := pos_of_mul_pos_left h (by positivity)
  have hh : (((D:ℤ)^2 / I.hi : ℤ) : ℝ) * I.hi ≤ (D:ℝ)^2 := by
    exact_mod_cast Int.ediv_mul_le ((D^2 : ℕ) : ℤ) (show I.hi ≠ 0 by exact_mod_cast hu.ne')
  have hm : ((-((D:ℤ)^2) / I.lo : ℤ) : ℝ) * I.lo ≤ -(D:ℝ)^2 := by
    exact_mod_cast Int.ediv_mul_le (-((D^2 : ℕ) : ℤ)) hp.ne'
  have he : x⁻¹ * D * (x * D) = (D:ℝ)^2 := by field_simp
  constructor
  · apply le_of_mul_le_mul_right _ hu
    exact hh.trans (he.symm.trans_le (mul_le_mul_of_nonneg_left hx.2 (by positivity)))
  · apply le_of_mul_le_mul_right _ hl
    simp only [posInv, Int.cast_neg, neg_mul]
    exact (mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ x⁻¹ * D by positivity)).trans
      (he.trans_le (by linarith))

theorem mem_inv [NeZero D] (hp : 0 < I.lo ∨ I.hi < 0) (hx : I.Mem x) : I.inv.Mem x⁻¹ := by
  unfold inv
  split
  · rename_i h
    simpa only [inv_neg, neg_neg] using mem_neg (mem_posInv (I := I.neg)
      (show 0 < -I.hi by omega) (mem_neg hx))
  · exact mem_posInv (hp.resolve_right (by assumption)) hx

theorem mem_div [NeZero D] (hp : 0 < J.lo ∨ J.hi < 0) (hx : I.Mem x) (hy : J.Mem y) :
    (I.div J).Mem (x/y) := by
  rw [div_eq_mul_inv]
  exact mem_mul hx (mem_inv hp hy)


def ceilSqrt (n : ℕ) : ℕ :=
  let k := n.sqrt
  if k*k = n then k else k+1

def sqrt (I : IntInterval D) : IntInterval D :=
  ⟨(I.lo.toNat * D).sqrt, ceilSqrt (I.hi.toNat * D)⟩

theorem mem_sqrt [NeZero D] (hp : 0 ≤ I.lo) (hx : I.Mem x) : I.sqrt.Mem (Real.sqrt x) := by
  have hl : (0:ℝ) ≤ I.lo := by exact_mod_cast hp
  have hh : 0 ≤ I.hi := by exact_mod_cast (hl.trans (hx.1.trans hx.2))
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (hl.trans hx.1) (by exact_mod_cast NeZero.pos D : (0:ℝ) < D)
  have hc (m : ℕ) : m ≤ (ceilSqrt m)^2 := by
    unfold ceilSqrt
    dsimp
    split
    · rw [sq]; exact le_of_eq (by symm; assumption)
    · exact (Nat.lt_succ_sqrt m).le.trans_eq (by rw [sq])
  have hL : (((I.lo.toNat*D).sqrt:ℝ))^2 ≤ I.lo * (D:ℝ) := by
    have h := Nat.sqrt_le' (I.lo.toNat*D)
    simpa only [Int.toNat_of_nonneg hp] using (show (((I.lo.toNat*D).sqrt:ℝ))^2 ≤ ((I.lo.toNat:ℤ):ℝ) * D by exact_mod_cast h)
  have hU : (I.hi:ℝ) * D ≤ (ceilSqrt (I.hi.toNat*D) : ℝ)^2 := by
    have h := hc (I.hi.toNat*D)
    simpa only [Int.toNat_of_nonneg hh] using
      (show ((I.hi.toNat:ℤ):ℝ) * D ≤ (ceilSqrt (I.hi.toNat*D) : ℝ)^2 by exact_mod_cast h)
  simp only [Mem, sqrt, Int.cast_natCast]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx', sq (D:ℝ), ← mul_assoc]
    exact hL.trans (mul_le_mul_of_nonneg_right hx.1 (by positivity))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx', sq (D:ℝ), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hx.2 (by positivity)).trans hU

def rat (q : ℚ) : IntInterval D := out (q.num*D) (q.num*D) q.den

theorem mem_rat (q : ℚ) : (rat (D := D) q).Mem q := by
  have he : (q:ℝ) * D * q.den = ((q.num * D : ℤ):ℝ) := by
    rw [mul_right_comm, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    push_cast
    rfl
  exact out_mem q.den_pos he.ge he.le

def fineToGrid (I : IntInterval precision) : IntInterval scale := I.rescale scale

theorem mem_fineToGrid {F : IntInterval precision} (h : F.Mem x) : F.fineToGrid.Mem x :=
  mem_rescale h scale

end IntInterval

noncomputable section
open MeasureTheory

def moment (T : ℝ) (n : ℕ) := ∫ t in (0 : ℝ)..1, t^(2*n) * Real.exp (-T*t^2)

theorem moment_base (T : ℝ) : moment T 0 = boysF0 T := by simp [moment, boysF0]

theorem moment_zero (n : ℕ) : moment 0 n = 1 / (2*(n:ℝ)+1) := by
  simp [moment, integral_pow]

theorem moment_nonneg (T : ℝ) (n : ℕ) : 0 ≤ moment T n :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ h =>
    mul_nonneg (pow_nonneg h.1 _) (Real.exp_nonneg _))

theorem boys_moment_recurrence (T : ℝ) (n : ℕ) :
    2*T*moment T (n+1) = (2*(n:ℝ)+1)*moment T n - Real.exp (-T) := by
  let f := fun k : ℕ => fun t : ℝ => t^(2*k) * Real.exp (-T*t^2)
  have hf (k) : Continuous (f k) := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => y^(2*n+1) * Real.exp (-T*y^2))
      ((2*(n:ℝ)+1)*f n t - 2*T*f (n+1) t) t := by
    convert! (hasDerivAt_pow (2*n+1) t).mul (((hasDerivAt_pow 2 t).const_mul (-T)).exp) using 1
    simp only [f, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.reduceSub, pow_succ, Nat.mul_add, Nat.mul_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (Continuous.intervalIntegrable (by unfold f; fun_prop) ..)
  rw [intervalIntegral.integral_sub (f := fun t => (2*(n:ℝ)+1)*f n t)
    (g := fun t => 2*T*f (n+1) t)
    ((continuous_const.mul (hf n)).intervalIntegrable ..)
    ((continuous_const.mul (hf (n+1))).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [one_pow, one_mul, mul_one, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero] at h
  change 2*T*(∫ t in (0:ℝ)..1, f (n+1) t) =
    (2*(n:ℝ)+1)*(∫ t in (0:ℝ)..1, f n t) - Real.exp (-T)
  linarith

def expCoeff (a b : ℝ) (n : ℕ) := Real.exp (-a) * b^n / n.factorial
def boysCoeff (c d : ℝ) (n : ℕ) := moment c n * d^n / n.factorial
def partialSum (p : ℕ → ℝ) (N : ℕ) (x : ℝ) := ∑ i ∈ Finset.range N, p i * x^i

theorem expCoeff_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ expCoeff a b n := by unfold expCoeff; positivity

theorem boysCoeff_nonneg (c : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ boysCoeff c d n := by
  unfold boysCoeff
  have := moment_nonneg c n
  positivity

private theorem exp_tail (a b x : ℝ) (N : ℕ) :
    Real.exp (-a+b*x) - partialSum (expCoeff a b) N x =
      Real.exp (-a) * ∑' i : ℕ, (b*x)^(i+N) / (i+N).factorial := by
  have he : Real.exp (b*x) = ∑' i : ℕ, (b*x)^i / i.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [Real.exp_add, he, ← (NormedSpace.expSeries_div_summable (b*x)).sum_add_tsum_nat_add N,
    mul_add, add_sub_right_comm, add_eq_right, sub_eq_zero, partialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, expCoeff]
  ring

theorem exp_enclosure (a : ℝ) {b x : ℝ} (hb : 0 ≤ b) (hx : x ∈ Icc (0:ℝ) 1) (N : ℕ) :
    0 ≤ Real.exp (-a+b*x) - partialSum (expCoeff a b) N x ∧
    Real.exp (-a+b*x) - partialSum (expCoeff a b) N x ≤
      Real.exp (-a+b) - partialSum (expCoeff a b) N 1 := by
  have h1 := exp_tail a b 1 N
  simp only [mul_one] at h1
  rw [exp_tail, h1]
  have h := hx.1
  refine ⟨mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun i => by positivity),
    mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)⟩
  refine Summable.tsum_le_tsum (fun i => ?_)
    ((summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable (b*x)))
    ((summable_nat_add_iff N).mpr (NormedSpace.expSeries_div_summable b))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hb hx.2) _) (by positivity)

private def pointTail (c d x : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(c*t^2)+d*t^2*x) - partialSum (expCoeff (c*t^2) (d*t^2)) N x

private theorem tail_continuous (c d x : ℝ) (N : ℕ) : Continuous (pointTail c d x N) := by
  unfold pointTail partialSum expCoeff
  fun_prop

private theorem integral_tail (c d x : ℝ) (N : ℕ) :
    (∫ t in (0:ℝ)..1, pointTail c d x N t) = boysF0 (c-d*x) - partialSum (boysCoeff c d) N x := by
  unfold pointTail partialSum
  rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) ..)
    (by exact Continuous.intervalIntegrable (by unfold expCoeff; fun_prop) ..)]
  congr 1
  · unfold boysF0
    congr 1
    ext t
    congr 1
    ring
  · rw [intervalIntegral.integral_finsetSum
      (fun i _ => Continuous.intervalIntegrable (by unfold expCoeff; fun_prop) ..)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [boysCoeff, moment, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_div]
    congr 1
    ext t
    rw [expCoeff, mul_pow, pow_mul, neg_mul]
    ring

theorem boys_enclosure (c : ℝ) {d x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Icc (0:ℝ) 1) (N : ℕ) :
    0 ≤ boysF0 (c-d*x) - partialSum (boysCoeff c d) N x ∧
    boysF0 (c-d*x) - partialSum (boysCoeff c d) N x ≤
      boysF0 (c-d) - partialSum (boysCoeff c d) N 1 := by
  have h1 := integral_tail c d 1 N
  rw [mul_one] at h1
  rw [← integral_tail, ← h1]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun t _ =>
      (exp_enclosure (c*t^2) (mul_nonneg hd (sq_nonneg t)) hx N).1)
  · apply intervalIntegral.integral_mono zero_le_one ((tail_continuous ..).intervalIntegrable ..)
      ((tail_continuous ..).intervalIntegrable ..)
    intro t
    simpa only [pointTail, mul_one] using
      (exp_enclosure (c*t^2) (mul_nonneg hd (sq_nonneg t)) hx N).2
end

/-- A 23-term series times a 23-term series has 45 coefficients. No high
coefficient is silently discarded in the packed comparison. -/
abbrev Row := Fin 23 → ℤ
abbrev ProductRow := Fin 45 → ℤ
set_option exponentiation.threshold 1024
def radix : ℤ := 2^512

def slot (i j : Fin 23) : Fin 45 := ⟨i.val+j.val, by omega⟩

noncomputable def convolution (a b : Row) : ProductRow :=
  fun k => ∑ i, ∑ j, if slot i j = k then a i * b j else 0

noncomputable def evalRow {n : ℕ} (a : Fin n → ℤ) (x : ℝ) := ∑ i, (a i:ℝ) * x^i.val

private theorem eval_conv {K : Type*} [CommRing K] (a b : Row) (x : K) :
    ∑ k, (convolution a b k : K) * x^k.val =
    (∑ i, (a i:K) * x^i.val) * (∑ j, (b j:K) * x^j.val) := by
  simp only [convolution, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simp only [slot, pow_add]
  ring

theorem eval_convolution (a b : Row) (x : ℝ) :
    evalRow (convolution a b) x = evalRow a x * evalRow b x := eval_conv a b x

theorem pack_convolution (a b : Row) :
    packRow radix (convolution a b) = packRow radix a * packRow radix b := by
  simp only [packRow_eq_sum]
  simpa only [Int.cast_id] using eval_conv a b radix

/-- Each coefficient uses at most 23 products, one per index of the left row. -/
theorem convolution_bound (a b : Row) (ha : ∀ i, |a i| ≤ 10^65)
    (hb : ∀ i, |b i| ≤ 10^65) (k : Fin 45) :
    |convolution a b k| ≤ 23 * 10^130 := by
  calc
    _ ≤ ∑ i : Fin 23, |∑ j, if slot i j = k then a i * b j else 0| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin 23, (10:ℤ)^130 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ∃ j, slot i j = k
      · obtain ⟨j,hj⟩ := h
        have he (l : Fin 23) : slot i l = k ↔ l = j := by
          rw [← hj, Fin.ext_iff, Fin.ext_iff]
          simp [slot]
        simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, abs_mul]
        exact (mul_le_mul (ha i) (hb j) (abs_nonneg _) (by positivity)).trans (by norm_num)
      · push Not at h
        simp [h]
    _ = _ := by simp

theorem convolution_digit_bound (a b : Row) (v : ProductRow)
    (ha : ∀ i, |a i| ≤ 10^65) (hb : ∀ i, |b i| ≤ 10^65)
    (hv : ∀ j, |v j| ≤ 10^140) (j : Fin 45) :
    |convolution a b j - v j| < (2:ℤ)^512 :=
  (abs_sub _ _).trans_lt ((add_le_add (convolution_bound a b ha hb j) (hv j)).trans_lt
    (by norm_num))

def checkProduct (a b : Row) (v : ProductRow) : Bool :=
  decide ((∀ i, |a i| ≤ 10^65) ∧ (∀ i, |b i| ≤ 10^65) ∧ (∀ k, |v k| ≤ 10^140) ∧
    packRow radix a * packRow radix b = packRow radix v)

theorem packed_product_sound {a b : Row} {v : ProductRow} (hc : checkProduct a b v = true) :
    convolution a b = v := by
  obtain ⟨ha,hb,hv,he⟩ := of_decide_eq_true hc
  apply packRow_injective_of_bound (r := radix) (by decide)
    (convolution_digit_bound a b v ha hb hv)
  exact (pack_convolution a b).trans he

def packFine (a : Fin 23 → IntInterval precision) : ℤ × ℤ :=
  (packRow radix fun i => (a i).fineToGrid.lo, packRow radix fun i => (a i).fineToGrid.hi)

namespace IntInterval
variable {D : ℕ}

def fromRat (I : RatInterval) : IntInterval D :=
  ⟨(rat (D := D) I.lo).lo, (rat (D := D) I.hi).hi⟩

theorem mem_fromRat {I : RatInterval} {x : ℝ} (hx : I.Mem x) :
    (fromRat (D := D) I).Mem x :=
  ⟨(mem_rat I.lo).1.trans (mul_le_mul_of_nonneg_right hx.1 (by positivity)),
    (mul_le_mul_of_nonneg_right hx.2 (by positivity)).trans (mem_rat I.hi).2⟩

def scaleBy (I : IntInterval D) (m : ℕ) : IntInterval D := ⟨I.lo*m, I.hi*m⟩

theorem mem_scaleBy {I : IntInterval D} {x : ℝ} (hx : I.Mem x) (m : ℕ) :
    (I.scaleBy m).Mem (m*x) := by
  simp only [Mem, scaleBy, Int.cast_mul, Int.cast_natCast]
  rw [mul_comm (m:ℝ) x, mul_right_comm x]
  exact ⟨mul_le_mul_of_nonneg_right hx.1 (by positivity),
    mul_le_mul_of_nonneg_right hx.2 (by positivity)⟩

/-- Directed division by a strictly positive rational, with one rounding. -/
def divideRat (I : IntInterval D) (q : ℚ) : IntInterval D :=
  out (I.lo * q.den) (I.hi * q.den) q.num.toNat

theorem mem_divideRat {I : IntInterval D} {x : ℝ} (hx : I.Mem x)
    {q : ℚ} (hq : 0 < q) : (I.divideRat q).Mem (x / q) := by
  have hm : 0 < q.num := Rat.num_pos.mpr hq
  have he : x / (q:ℝ) * D * q.num.toNat = x * D * q.den := by
    have h : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hm.le
    rw [h, Rat.cast_def]
    have hh : (0:ℝ) < q.num := by exact_mod_cast hm
    field_simp
  apply out_mem (show 0 < q.num.toNat by omega)
  · rw [he]
    push_cast
    exact mul_le_mul_of_nonneg_right hx.1 (by positivity)
  · rw [he]
    push_cast
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity)

end IntInterval

abbrev Fine := IntInterval precision
abbrev Grid := IntInterval scale


namespace Alternating

/-- The positive and negative numerators have a common denominator d.
The final summand has numerator c in absolute value. This evaluates both
alternating truncations exactly before outward rounding at 10⁻⁹⁵. -/
structure Pair where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def horner (k : ℕ) (q : ℚ) (i : ℕ) : ℕ → Pair
  | 0 => ⟨1,0,1,k*i+1⟩
  | m+1 =>
    let z := horner k q (i+1) m
    let h := q.den*(i+1)*z.d
    let t := (k*i+1)*q.num.toNat
    ⟨h+t*z.b,t*z.a,t*z.c,(k*i+1)*h⟩

def start (k : ℕ) (q : ℚ) : Fine :=
  let z := horner k q 0 (2*(18+2*⌈q⌉₊)+1)
  IntInterval.out (((z.a:ℤ)-z.b)*precision) (((z.a:ℤ)+z.c-z.b)*precision) z.d

private noncomputable def part (k : ℕ) (q : ℝ) (i m : ℕ) :=
  ∑ j ∈ Finset.range m, (-q)^j * (i.factorial:ℝ) /
    ((i+j).factorial * ((k:ℝ)*(i+j)+1))

private theorem part_succ (k : ℕ) (q : ℝ) (i m : ℕ) :
    part k q i (m+1) = 1/((k:ℝ)*i+1)-q/(i+1:ℝ)*part k q (i+1) m := by
  rw [part, Finset.sum_range_succ',part,mul_comm (q / _), Finset.sum_mul]
  rw [add_comm,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i+(j+1)=i+1+j by omega, Nat.factorial_succ i, pow_succ]
    push_cast
    field_simp
    ring


private theorem exact_pair (k : ℕ) {q : ℚ} (hq : 0 ≤ q) (i n : ℕ) :
    let z := horner k q i n
    0 < z.d ∧
    part k q i (n+1) * z.d = (z.a:ℝ) - z.b ∧
    part k q i n * z.d = (z.a:ℝ) - z.b - (-1:ℝ)^n*z.c := by
  induction n generalizing i with
  | zero =>
    simp [horner,part]
    field_simp
  | succ n ih =>
    obtain ⟨hd,h₁,h₂⟩ := ih (i+1)
    let z := horner k q (i+1) n
    have hh (m : ℕ) :
        part k q i (m+1) * (horner k q i (n+1)).d =
        (q.den:ℝ)*(i+1:ℝ)*z.d - (k*(i:ℝ)+1)*q.num.toNat*(part k q (i+1) m*z.d) := by
      have he : (q.num.toNat:ℝ) = q.num := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
      have hden := q.den_pos
      rw [he, part_succ, Rat.cast_def]
      simp only [horner, z, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    dsimp only
    refine ⟨?_,?_,?_⟩
    · have := q.den_pos
      simp only [horner]
      positivity
    · rw [hh (n+1)]
      unfold z
      rw [h₁]
      simp only [horner,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      ring
    · rw [hh n]
      unfold z
      rw [h₂]
      simp only [horner,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_succ]
      ring

private theorem covers (k : ℕ) {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    let z := horner k q 0 (2*n+1)
    let box : Fine := IntInterval.out (((z.a:ℤ)-z.b)*precision) (((z.a:ℤ)+z.c-z.b)*precision) z.d
    box.Mem (part k q 0 (2*n+1)) ∧ box.Mem (part k q 0 (2*n+1+1)) := by
  obtain ⟨hd,h₁,h₂⟩ := exact_pair k hq 0 (2*n+1)
  rw [pow_succ,pow_mul] at h₂
  norm_num at h₂
  let z := horner k q 0 (2*n+1)
  have hp : 0 ≤ (z.c:ℝ)*precision := by positivity
  have f₁ := congrArg (fun x : ℝ => x*precision) h₁
  have f₂ := congrArg (fun x : ℝ => x*precision) h₂
  dsimp only at f₁ f₂ ⊢
  unfold z at hp
  constructor <;> apply IntInterval.out_mem hd <;> push_cast <;> linarith only [hp,f₁,f₂]

private theorem exp_remainder (q : ℝ) (n : ℕ) :
    ∃ z : ℝ, Real.exp (-q) - part 0 q 0 (n+1) =
      (-q)^(n+1) * Real.exp (-q*z) / (n+1).factorial := by
  let f := fun t : ℝ => Real.exp (-q*t)
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have hn : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hn
    (hf.of_le (by simp)).contDiffOn
  have hp : taylorWithinEval f n (uIcc 0 1) 0 1 = part 0 q 0 (n+1) := by
    rw [taylor_within_apply, part]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
      ((hf.of_le (by simp)).contDiffAt) left_mem_uIcc, iteratedDeriv_exp_const_mul]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨z, ?_⟩
  rw [hp, iteratedDeriv_exp_const_mul] at hz
  simpa [f] using hz

theorem mem_exp {q : ℚ} (hq : 0 ≤ q) : (start 0 q).Mem (Real.exp (-q)) := by
  let n := 18+2*⌈q⌉₊
  have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hp := covers 0 hq n
  obtain ⟨z,hz⟩ := exp_remainder q (2*n+1)
  obtain ⟨w,hw⟩ := exp_remainder q (2*n)
  rw [show 2*n+1+1 = 2*(n+1) by omega, pow_mul] at hz
  rw [pow_succ, pow_mul] at hw
  have hl : part 0 q 0 (2*n+1+1) ≤ Real.exp (-q) := by
    apply sub_nonneg.mp
    rw [show 2*n+1+1 = 2*(n+1) by omega,hz]
    positivity
  have hu : Real.exp (-q) ≤ part 0 q 0 (2*n+1) := by
    apply sub_nonpos.mp
    rw [hw]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (neg_nonpos.mpr hq')) (Real.exp_nonneg _)) (by positivity)
  exact ⟨hp.2.1.trans (mul_le_mul_of_nonneg_right hl (by positivity)),
    (mul_le_mul_of_nonneg_right hu (by positivity)).trans hp.1.2⟩

theorem mem_boys {q : ℚ} (hq : 0 ≤ q) : (start 2 q).Mem (boysF0 q) := by
  let n := 18+2*⌈q⌉₊
  have hp := covers 2 hq n
  have he (m : ℕ) : part 2 q 0 (m+1) = boysTaylor (q:ℝ) m := by simp [part,boysTaylor]
  rw [he (2*n), he (2*n+1)] at hp
  have hh := boysF0_taylor_bounds (by exact_mod_cast hq : (0:ℝ) ≤ q) n
  exact ⟨hp.2.1.trans (mul_le_mul_of_nonneg_right hh.1 (by positivity)),
    (mul_le_mul_of_nonneg_right hh.2 (by positivity)).trans hp.1.2⟩
end Alternating

def expStart (T : ℚ) : Fine := Alternating.start 0 T
def boysStart (T : ℚ) : Fine := Alternating.start 2 T

theorem expStart_sound {T : ℚ} (h : 0 ≤ T) : (expStart T).Mem (Real.exp (-T)) :=
  Alternating.mem_exp h

theorem boysStart_sound {T : ℚ} (h : 0 ≤ T) : (boysStart T).Mem (boysF0 T) :=
  Alternating.mem_boys h

/-- Both endpoint errors of the initial intervals and of every recurrence
step propagate to the next moment. -/
def propagate (T : ℚ) (base decay : Fine) : ℕ → Fine
  | 0 => base
  | n+1 => (((propagate T base decay n).scaleBy (2*n+1)).sub decay).divideRat (2*T)

def boysMoment (T : ℚ) (n : ℕ) : Fine :=
  if T = 0 then .rat (1/(2*(n:ℚ)+1))
  else propagate T (boysStart T) (expStart T) n

theorem propagate_sound {T : ℚ} (h : 0 < T) {base decay : Fine}
    (hb : base.Mem (boysF0 T)) (he : decay.Mem (Real.exp (-T))) (n : ℕ) :
    (propagate T base decay n).Mem (moment T n) := by
  induction n with
  | zero => simpa only [propagate, moment_base] using hb
  | succ n ih =>
    have hT : (0:ℝ) < T := by exact_mod_cast h
    have hp := IntInterval.mem_divideRat (IntInterval.mem_sub
      (IntInterval.mem_scaleBy ih (2*n+1)) he) (show 0 < 2*T by positivity)
    push_cast at hp
    rw [← boys_moment_recurrence, mul_div_cancel_left₀ _ (by positivity)] at hp
    exact hp

theorem boysMoment_sound {T : ℚ} (h : 0 ≤ T) (n : ℕ) :
    (boysMoment T n).Mem (moment T n) := by
  rcases h.eq_or_lt with he|hp
  · subst T
    simpa [boysMoment, moment_zero] using
      (IntInterval.mem_rat (D := precision) (1/(2*(n:ℚ)+1)))
  · rw [boysMoment, ite_eq_right hp.ne']
    exact propagate_sound hp (boysStart_sound h) (expStart_sound h) n

def powerWeight (I : Fine) (b : ℚ) (n : ℕ) : Fine :=
  IntInterval.out (I.lo*b.num^n) (I.hi*b.num^n) (b.den^n*n.factorial)

theorem powerWeight_sound {I : Fine} {x : ℝ} (hx : I.Mem x) {b : ℚ} (hb : 0 ≤ b) (n : ℕ) :
    (powerWeight I b n).Mem (x * b^n / n.factorial) := by
  have hn : (0:ℝ) ≤ b.num := by exact_mod_cast Rat.num_nonneg.mpr hb
  have hd := b.den_pos
  have he : x * (b:ℝ)^n / n.factorial * precision * ((b.den:ℝ)^n*n.factorial) =
      x * precision * (b.num:ℝ)^n := by
    rw [Rat.cast_def, div_pow]
    field_simp
  apply IntInterval.out_mem (by positivity)
  · push_cast
    rw [he]
    exact mul_le_mul_of_nonneg_right hx.1 (pow_nonneg hn _)
  · push_cast
    rw [he]
    exact mul_le_mul_of_nonneg_right hx.2 (pow_nonneg hn _)

def expSeriesBox (a b : ℚ) (n : ℕ) : Fine := powerWeight (expStart a) b n
def boysSeriesBox (c d : ℚ) (n : ℕ) : Fine := powerWeight (boysMoment c n) d n

theorem expSeriesBox_sound {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (expSeriesBox a b n).Mem (expCoeff a b n) :=
  powerWeight_sound (expStart_sound ha) hb n

theorem boysSeriesBox_sound {c d : ℚ} (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    (boysSeriesBox c d n).Mem (boysCoeff c d n) :=
  powerWeight_sound (boysMoment_sound hc n) hd n

/-- The error and each monomial coefficient are in units of 10⁻²⁰. -/
structure Model where
  coeff : Row
  error : ℤ

set_option exponentiation.threshold 1024
namespace Model
def Mem (p : Model) (x y : ℝ) := |y*scale - evalRow p.coeff x| ≤ p.error

def add (p q : Model) : Model := ⟨fun i => p.coeff i + q.coeff i, p.error + q.error⟩
def neg (p : Model) : Model := ⟨fun i => -p.coeff i, p.error⟩
def sub (p q : Model) := p.add q.neg
def times (k : ℤ) (p : Model) : Model := ⟨fun i => k*p.coeff i, |k| * p.error⟩
def zero : Model := ⟨fun _ => 0, 0⟩

variable {p q : Model} {x y z : ℝ}
theorem mem_zero (x : ℝ) : zero.Mem x 0 := by simp [Mem, zero, evalRow]
theorem mem_add (hp : p.Mem x y) (hq : q.Mem x z) : (p.add q).Mem x (y+z) := by
  have he : evalRow (p.add q).coeff x = evalRow p.coeff x + evalRow q.coeff x := by
    simp [evalRow, add, add_mul, Finset.sum_add_distrib]
  rw [Mem, he, add_mul, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hp hq).trans_eq (Int.cast_add ..).symm)

theorem mem_neg (hp : p.Mem x y) : p.neg.Mem x (-y) := by
  have he : evalRow p.neg.coeff x = -evalRow p.coeff x := by
    simp [evalRow, neg, Finset.sum_neg_distrib]
  rw [Mem, he, neg_mul, neg_sub_neg, abs_sub_comm]
  exact hp

theorem mem_sub (hp : p.Mem x y) (hq : q.Mem x z) : (p.sub q).Mem x (y-z) := by
  rw [sub_eq_add_neg]
  exact mem_add hp (mem_neg hq)

theorem mem_times (hp : p.Mem x y) (k : ℤ) : (p.times k).Mem x (k*y) := by
  have he : evalRow (p.times k).coeff x = k*evalRow p.coeff x := by
    simp [evalRow, times, Finset.mul_sum, mul_assoc]
  rw [Mem, he, mul_assoc, ← mul_sub, abs_mul]
  simpa only [times, Int.cast_mul, Int.cast_abs] using mul_le_mul_of_nonneg_left hp
    (abs_nonneg (k:ℝ))
end Model

/-- Bounding the higher part in the local variable t ∈ [0,1]. -/
theorem bernstein2_enclosure_sound {a b c L U t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : a ∈ Icc L U) (h₁ : a + b/2 ∈ Icc L U) (h₂ : a+b+c ∈ Icc L U)
    (p : Fin 20 → ℝ) :
    a + b*t + c*t^2 + (∑ i, p i * t^(i.val+3)) ∈
      Icc (L - ∑ i, |p i|) (U + ∑ i, |p i|) := by
  have h : |∑ i, p i * t^(i.val+3)| ≤ ∑ i, |p i| := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have hw : 0 ≤ 2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  constructor
  · linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right h₀.1 (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_right h₁.1 hw, mul_le_mul_of_nonneg_right h₂.1 (sq_nonneg t)]
  · linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_right h₀.2 (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_right h₁.2 hw, mul_le_mul_of_nonneg_right h₂.2 (sq_nonneg t)]

/-- Exact Horner shift. The last component bounds every term of degree
at least three, including terms entering it at each multiplication. -/
structure Shift where
  a : ℤ
  b : ℤ
  c : ℤ
  rem : ℤ
  den : ℕ

namespace Shift

def step (l d : ℤ) (m : ℕ) (k : ℤ) (s : Shift) : Shift :=
  ⟨l*s.a + k*(s.den*m), l*s.b + d*s.a, l*s.c + d*s.b,
    (l+d)*s.rem + d*|s.c|, s.den*m⟩

def shift {n : ℕ} (l d : ℤ) (m : ℕ) (p : Fin n → ℤ) :=
  Fin.foldr n (fun i => step l d m (p i)) (⟨0,0,0,0,1⟩ : Shift)

def Valid (s : Shift) (t y : ℝ) : Prop :=
  0 < s.den ∧ |y*s.den - (s.a + s.b*t + s.c*t^2)| ≤ s.rem

theorem step_valid {l d k : ℤ} {m : ℕ} {s : Shift} {x t y : ℝ}
    (hl : 0 ≤ l) (hd : 0 ≤ d) (hm : 0 < m) (ht : t ∈ Icc (0:ℝ) 1)
    (he : x*m = l + d*t) (h : s.Valid t y) :
    (step l d m k s).Valid t (k+x*y) := by
  refine ⟨Nat.mul_pos h.1 hm, ?_⟩
  simp only [step, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Int.cast_abs]
  have hL : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hD : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hT := ht.1
  rw [show ((k:ℝ)+x*y)*(s.den*m:ℝ) - (l*(s.a:ℝ)+k*(s.den*(m:ℝ))+
      (l*(s.b:ℝ)+d*(s.a:ℝ))*t+(l*(s.c:ℝ)+d*(s.b:ℝ))*t^2) =
      (l+d*t)*(y*s.den - (s.a+s.b*t+s.c*t^2)) + d*t^3*s.c by
        linear_combination y * (s.den:ℝ) * he]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (l:ℝ)+d*t by positivity),
    abs_of_nonneg (show 0 ≤ (d:ℝ)*t^3 by positivity)]
  exact add_le_add (mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right hD ht.2)) h.2
    (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD (pow_le_one₀ hT ht.2)) (abs_nonneg _))

theorem shift_valid {l d : ℤ} {m n : ℕ} {x t : ℝ} (p : Fin n → ℤ)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (hm : 0 < m) (ht : t ∈ Icc (0:ℝ) 1)
    (he : x*m = l + d*t) : (shift l d m p).Valid t (evalRow p x) := by
  induction n with
  | zero => simp [shift, Valid, evalRow]
  | succ n ih =>
    have heval : evalRow p x = p 0 + x*evalRow (fun i => p i.succ) x := by
      simp [evalRow, Fin.sum_univ_succ, pow_succ, Finset.mul_sum, mul_comm, mul_assoc]
    rw [heval, shift, Fin.foldr_succ]
    exact step_valid hl hd hm ht he (ih _)
end Shift

namespace Shift

def lower (s : Shift) := min (2*s.a) (min (2*s.a + s.b) (2*(s.a+s.b+s.c)))
def upper (s : Shift) := max (2*s.a) (max (2*s.a + s.b) (2*(s.a+s.b+s.c)))

def bounds (s : Shift) (error : ℤ) : Grid :=
  IntInterval.out (s.lower - 2*s.rem - 2*error*s.den)
    (s.upper + 2*s.rem + 2*error*s.den) (2*s.den)

theorem bounds_sound {s : Shift} {t y z : ℝ} {error : ℤ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : s.Valid t y) (hz : |z*scale-y| ≤ error) : (s.bounds error).Mem z := by
  have h₀ : 2*(s.a:ℝ) ∈ Icc (s.lower:ℝ) s.upper := by
    simp only [lower, upper, mem_Icc, Int.cast_min, Int.cast_max, Int.cast_mul,
      Int.cast_add, Int.cast_ofNat]
    exact ⟨min_le_left .., le_max_left ..⟩
  have h₁ : 2*(s.a:ℝ) + s.b ∈ Icc (s.lower:ℝ) s.upper := by
    simp only [lower, upper, mem_Icc, Int.cast_min, Int.cast_max, Int.cast_mul,
      Int.cast_add, Int.cast_ofNat]
    exact ⟨(min_le_right ..).trans (min_le_left ..), (le_max_left ..).trans (le_max_right ..)⟩
  have h₂ : 2*((s.a:ℝ) + s.b + s.c) ∈ Icc (s.lower:ℝ) s.upper := by
    simp only [lower, upper, mem_Icc, Int.cast_min, Int.cast_max, Int.cast_mul,
      Int.cast_add, Int.cast_ofNat]
    exact ⟨(min_le_right ..).trans (min_le_right ..), (le_max_right ..).trans (le_max_right ..)⟩
  have hw : 0 ≤ 2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  apply IntInterval.out_mem (Nat.mul_pos (by decide) h.1)
  · push_cast
    linarith only [(abs_le.mp h.2).1, mul_le_mul_of_nonneg_right (abs_le.mp hz).1
      (Nat.cast_nonneg (α := ℝ) s.den), mul_le_mul_of_nonneg_right h₀.1 (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_right h₁.1 hw, mul_le_mul_of_nonneg_right h₂.1 (sq_nonneg t)]
  · push_cast
    linarith only [(abs_le.mp h.2).2, mul_le_mul_of_nonneg_right (abs_le.mp hz).2
      (Nat.cast_nonneg (α := ℝ) s.den), mul_le_mul_of_nonneg_right h₀.2 (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_right h₁.2 hw, mul_le_mul_of_nonneg_right h₂.2 (sq_nonneg t)]
end Shift

def Model.range (p : Model) (l u : ℤ) (m : ℕ) : Grid :=
  (Shift.shift l (u-l) m p.coeff).bounds p.error

theorem Model.range_sound {p : Model} {l u : ℤ} {m : ℕ} {x y : ℝ}
    (hp : p.Mem x y) (hl : 0 ≤ l) (hm : 0 < m) (hx : x*m ∈ Icc (l:ℝ) u) :
    (p.range l u m).Mem y := by
  have hd : l ≤ u := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨t, ht, he⟩ : ∃ t ∈ Icc (0:ℝ) 1, x*m = l + ((u-l:ℤ):ℝ)*t := by
    rcases hd.eq_or_lt with h | h
    · subst u
      exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [mul_zero,add_zero]; exact le_antisymm hx.2 hx.1⟩
    · have h' : (l:ℝ) < u := by exact_mod_cast h
      refine ⟨(x*m-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr hx.1) (by linarith),
        (div_le_one (by linarith : (0:ℝ) < u-l)).mpr (by linarith [hx.2])⟩, ?_⟩
      rw [Int.cast_sub, mul_div_cancel₀ _ (by linarith : (u:ℝ)-l ≠ 0)]
      ring
  exact Shift.bounds_sound ht (Shift.shift_valid p.coeff hl (sub_nonneg.mpr hd) hm ht he) hp

def intSum {n : ℕ} (a : Fin n → ℤ) : ℤ := Fin.foldr n (fun i s => a i + s) 0
theorem intSum_eq {n : ℕ} (a : Fin n → ℤ) : intSum a = ∑ i, a i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [Fin.sum_univ_succ, ← ih]; exact Fin.foldr_succ ..

def mass {n : ℕ} (a : Fin n → ℤ) := intSum (fun i => |a i|)

theorem evalRow_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {n : ℕ} (a : Fin n → ℤ) :
    |evalRow a x| ≤ (mass a:ℝ) := by
  simp only [mass, intSum_eq, Int.cast_sum, Int.cast_abs]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

/-- Centered radix digits. The packed equality and coefficient bounds are
checked separately, also for a supplied row of digits. -/
def digits (z : ℤ) : ProductRow := fun i =>
  let h := radix / 2
  ((z + h * ((radix^45-1)/(radix-1))) / radix^i.val) % radix - h

def pad (v : Row) : ProductRow := Fin.append v (fun _ : Fin 22 => 0)
theorem eval_pad (v : Row) (x : ℝ) : evalRow (pad v) x = evalRow v x := by
  rw [evalRow, Fin.sum_univ_add (a := 23) (b := 22)]
  simp [pad, evalRow]

namespace Model

def productDigits (a b : Model) := digits (packRow radix a.coeff * packRow radix b.coeff)

def diff (v : ProductRow) (c : Model) : ProductRow := fun k => v k - scale * pad c.coeff k

def uncertainty (a b : Model) : ℤ :=
  a.error * (mass b.coeff + b.error) + mass a.coeff * b.error

def mismatch (a b c : Model) : ℤ :=
  mass (diff (productDigits a b) c) + uncertainty a b

def productOK (a b : Model) : Bool := checkProduct a.coeff b.coeff (productDigits a b)

variable {a b c : Model} {x y z : ℝ}

theorem abs_bound (h : a.Mem x y) (hx : x ∈ Icc (0:ℝ) 1) :
    |y*scale| ≤ ((mass a.coeff + a.error : ℤ):ℝ) := by
  rw [Int.cast_add, add_comm]
  simpa only [sub_add_cancel] using
    (abs_add_le (y*scale - evalRow a.coeff x) (evalRow a.coeff x)).trans (add_le_add h (evalRow_bound hx _))

theorem mismatch_bound (ha : a.Mem x y) (hb : b.Mem x z) (hx : x ∈ Icc (0:ℝ) 1)
    (h : a.productOK b = true) (c : Model) :
    |y*z*scale*scale - evalRow c.coeff x*scale| ≤ (mismatch a b c:ℝ) := by
  have hp : evalRow (diff (productDigits a b) c) x =
      evalRow a.coeff x * evalRow b.coeff x - (scale:ℝ)*evalRow c.coeff x := by
    rw [← eval_convolution, packed_product_sound h, ← eval_pad c.coeff]
    simp only [diff, evalRow, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hd := evalRow_bound hx (diff (productDigits a b) c)
  rw [hp] at hd
  have h₁ := mul_le_mul ha (abs_bound hb hx) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ := mul_le_mul (evalRow_bound hx a.coeff) hb (abs_nonneg _)
    ((abs_nonneg _).trans (evalRow_bound hx a.coeff))
  rw [← abs_mul] at h₁ h₂
  rw [show y*z*scale*scale - evalRow c.coeff x*scale =
      (evalRow a.coeff x * evalRow b.coeff x - (scale:ℝ)*evalRow c.coeff x) +
      ((y*scale - evalRow a.coeff x)*(z*scale) + evalRow a.coeff x*(z*scale-evalRow b.coeff x))
      by ring]
  unfold mismatch uncertainty
  simp only [Int.cast_add, Int.cast_mul] at h₁ ⊢
  exact (abs_add_le _ _).trans (add_le_add hd ((abs_add_le ..).trans (add_le_add h₁ h₂)))

def mulOK (a b c : Model) := a.productOK b && decide (mismatch a b c ≤ c.error*scale)

theorem mul_sound (ha : a.Mem x y) (hb : b.Mem x z) (hx : x ∈ Icc (0:ℝ) 1)
    (h : mulOK a b c = true) : c.Mem x (y*z) := by
  simp only [mulOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  apply le_of_mul_le_mul_right _ hg
  rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg, sub_mul]
  exact (mismatch_bound ha hb hx h.1 c).trans (by exact_mod_cast h.2)

def exactPart (p : Model) : Model := ⟨p.coeff, 0⟩

def quotientOK (a b c : Model) (l : ℤ) := b.productOK c.exactPart &&
  decide (0 < l ∧ 0 ≤ c.error ∧ mismatch b c.exactPart a + a.error * scale ≤ c.error*l)

theorem quotient_sound (ha : a.Mem x y) (hb : b.Mem x z) (hx : x ∈ Icc (0:ℝ) 1)
    {l : ℤ} (hl : (l:ℝ) ≤ z*scale) (h : quotientOK a b c l = true) :
    c.Mem x (y/z) := by
  simp only [quotientOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨hc, h₁,h₂,h₃⟩ := h
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  have hz : (0:ℝ) < z*scale := lt_of_lt_of_le (by exact_mod_cast h₁) hl
  have hz' := pos_of_mul_pos_left hz hg.le
  have he : c.exactPart.Mem x (evalRow c.coeff x / scale) := by
    simp only [Mem, exactPart, div_mul_cancel₀ _ hg.ne', sub_self, abs_zero, Int.cast_zero, le_refl]
  have ht := mismatch_bound hb he hx hc a
  apply le_of_mul_le_mul_right _ hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by exact_mod_cast h₂ : (0:ℝ) ≤ c.error))
  rw [← abs_of_pos hz, ← abs_mul]
  rw [show (y/z*scale-evalRow c.coeff x)*(z*scale) =
    (y*scale-evalRow a.coeff x)*scale -
    (z*(evalRow c.coeff x/scale)*scale*scale-evalRow a.coeff x*scale) by field_simp; ring]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_pos hg, add_comm]
  exact (add_le_add ht (mul_le_mul_of_nonneg_right ha hg.le)).trans (by exact_mod_cast h₃)
end Model


namespace Model
/-- A certificate for the positive square root. The proposed root and
the true root have a sum at least l in grid units. -/
def sqrtOK (a b : Model) (l : ℤ) := b.exactPart.productOK b.exactPart &&
  decide (0 < l ∧ 0 ≤ b.error ∧
    mismatch b.exactPart b.exactPart a + a.error*scale ≤ b.error*l)

theorem sqrt_sound {a b : Model} {x y : ℝ} {l : ℤ}
    (ha : a.Mem x y) (hx : x ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (hl : (l:ℝ) ≤ evalRow b.coeff x) (h : a.sqrtOK b l = true) :
    b.Mem x (Real.sqrt y) := by
  simp only [sqrtOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨hc,h₁,h₂,h₃⟩ := h
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  have hh : (l:ℝ) ≤ Real.sqrt y*scale + evalRow b.coeff x :=
    hl.trans (le_add_of_nonneg_left (by positivity))
  have hz : 0 < Real.sqrt y*scale + evalRow b.coeff x :=
    lt_of_lt_of_le (by exact_mod_cast h₁) hh
  have he : b.exactPart.Mem x (evalRow b.coeff x / scale) := by
    simp only [Mem, exactPart, div_mul_cancel₀ _ hg.ne', sub_self, abs_zero, Int.cast_zero, le_refl]
  have ht := mismatch_bound he he hx hc a
  apply le_of_mul_le_mul_right _ hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by exact_mod_cast h₂ : (0:ℝ) ≤ b.error))
  rw [← abs_of_pos hz, ← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq, mul_pow, Real.sq_sqrt hy]
  rw [show y*scale^2 - evalRow b.coeff x^2 = (y*scale-evalRow a.coeff x)*scale -
    (evalRow b.coeff x/scale*(evalRow b.coeff x/scale)*scale*scale-evalRow a.coeff x*scale)
    by field_simp; ring]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_pos hg, add_comm]
  exact (add_le_add ht (mul_le_mul_of_nonneg_right ha hg.le)).trans (by exact_mod_cast h₃)
end Model

/-- Nonnegative low coefficients and an outward upper bound at 1. -/
structure Packet where
  code : ℤ
  top : ℤ

namespace Packet

def Valid (p : Packet) (n D : ℕ) (x y : ℝ) : Prop :=
  ∃ a : Fin n → ℤ, p.code = packRow radix a ∧ (∀ i, 0 ≤ a i) ∧
    evalRow a x ≤ y*D ∧ y*D - evalRow a x ≤ p.top - evalRow a 1

private theorem between {n : ℕ} {a : Fin n → ℤ} (ha : ∀ i, 0 ≤ a i) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ evalRow a x ∧ evalRow a x ≤ evalRow a 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast ha i) (pow_nonneg hx.1 _)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [one_pow, mul_one]
    exact mul_le_of_le_one_right (by exact_mod_cast ha i) (pow_le_one₀ hx.1 hx.2)

def add (p q : Packet) : Packet := ⟨p.code+q.code, p.top+q.top⟩
def mul (p q : Packet) : Packet := ⟨p.code*q.code, p.top*q.top⟩
def zero : Packet := ⟨0,0⟩

variable {p q : Packet} {n D E : ℕ} {x y z : ℝ}
theorem valid_zero : zero.Valid n D x 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp [zero, evalRow, packRow_eq_sum]

theorem valid_add (hp : p.Valid n D x y) (hq : q.Valid n D x z) :
    (p.add q).Valid n D x (y+z) := by
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ := hp
  obtain ⟨b,hb,hb₀,hb₁,hb₂⟩ := hq
  have he (t : ℝ) : evalRow (fun i => a i+b i) t = evalRow a t + evalRow b t := by
    simp [evalRow, add_mul, Finset.sum_add_distrib]
  refine ⟨fun i => a i+b i, ?_, fun i => add_nonneg (ha₀ i) (hb₀ i), ?_, ?_⟩
  · simp [add, ha, hb, packRow_eq_sum, add_mul, Finset.sum_add_distrib]
  · rw [he, add_mul]
    exact add_le_add ha₁ hb₁
  · simp only [he, add, Int.cast_add, add_mul]
    linarith

private theorem prod_bound {a b u v s t A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ u) (hv : b ≤ v)
    (hs : a ≤ s) (ht : b ≤ t) (hA : s-a ≤ A-u) (hB : t-b ≤ B-v) :
    a*b ≤ s*t ∧ s*t-a*b ≤ A*B-u*v := by
  have hut : t ≤ B := by linarith
  have hua : u ≤ A := by linarith
  refine ⟨mul_le_mul hs ht hb (ha.trans hs), ?_⟩
  have h₁ := mul_le_mul hA hut (hb.trans ht) (sub_nonneg.mpr hua)
  have h₂ := mul_le_mul hu hB (sub_nonneg.mpr ht) (ha.trans hu)
  linarith

theorem valid_mul (hp : p.Valid 23 D x y) (hq : q.Valid 23 E x z)
    (hx : x ∈ Icc (0:ℝ) 1) : (p.mul q).Valid 45 (D*E) x (y*z) := by
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ := hp
  obtain ⟨b,hb,hb₀,hb₁,hb₂⟩ := hq
  have hu := between ha₀ hx
  have hv := between hb₀ hx
  refine ⟨convolution a b, by rw [pack_convolution, ← ha, ← hb]; rfl, ?_, ?_⟩
  · intro k
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      ite_nonneg (mul_nonneg (ha₀ i) (hb₀ j)) le_rfl
  · simp only [mul, eval_convolution, Int.cast_mul, Nat.cast_mul, mul_mul_mul_comm y z]
    exact prod_bound hu.1 hv.1 hu.2 hv.2 ha₁ hb₁ ha₂ hb₂

def times (p : Packet) (a : Grid) : Packet := ⟨p.code * max 0 a.lo, p.top * a.hi⟩

theorem valid_times {I : Grid} (hp : p.Valid n D x y) (hI : I.Mem z)
    (hz : 0 ≤ z) (hx : x ∈ Icc (0:ℝ) 1) : (p.times I).Valid n (D*scale) x (y*z) := by
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ := hp
  have hu := between ha₀ hx
  let k := max 0 I.lo
  have hb : (0:ℝ) ≤ k := by exact_mod_cast (le_max_left 0 I.lo)
  have he (t : ℝ) : evalRow (fun i => a i*k) t = evalRow a t*k := by
    simp only [evalRow, Int.cast_mul, Finset.sum_mul, mul_right_comm _ (k:ℝ)]
  refine ⟨fun i => a i*k, ?_, fun i => mul_nonneg (ha₀ i) (le_max_left ..), ?_⟩
  · simp only [times, ha, packRow_eq_sum, Finset.sum_mul, k, mul_right_comm _ (max 0 I.lo)]
  · simp only [times, he, Int.cast_mul, Nat.cast_mul, mul_mul_mul_comm y z]
    have hk : (k:ℝ) ≤ z*scale := by
      simp only [k, Int.cast_max, Int.cast_zero]
      exact max_le (by positivity) hI.1
    exact prod_bound hu.1 hb hu.2 le_rfl ha₁ hk ha₂ (by linarith [hI.2] : z*scale-k ≤ (I.hi:ℝ)-k)

def total {m : ℕ} (p : Fin m → Packet) : Packet :=
  Fin.foldr m (fun i s => (p i).add s) zero

theorem valid_total {m : ℕ} {p : Fin m → Packet} {f : Fin m → ℝ}
    (h : ∀ i, (p i).Valid n D x (f i)) : (total p).Valid n D x (∑ i, f i) := by
  induction m with
  | zero => simpa [total] using (valid_zero (n := n) (D := D) (x := x))
  | succ m ih =>
    rw [total, Fin.foldr_succ, Fin.sum_univ_succ]
    exact valid_add (h 0) (ih (fun i => h i.succ))
end Packet


namespace Packet

def ofSeries (f : ℕ → Fine) (cap : Fine) : Packet :=
  ⟨packRow radix (fun i : Fin 23 => max 0 (f i.val).fineToGrid.lo), cap.fineToGrid.hi⟩

theorem ofSeries_sound {p : ℕ → ℝ} {f : ℕ → Fine} {x y ymax : ℝ} {cap : Fine}
    (hx : x ∈ Icc (0:ℝ) 1) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, (f i).Mem (p i))
    (hc : cap.Mem ymax)
    (ht : 0 ≤ y - partialSum p 23 x ∧ y - partialSum p 23 x ≤ ymax - partialSum p 23 1) :
    (ofSeries f cap).Valid 23 scale x y := by
  let a : Row := fun i => max 0 (f i.val).fineToGrid.lo
  have h₀ (i : Fin 23) : 0 ≤ p i.val * scale - a i := by
    rw [sub_nonneg]
    simp only [a, Int.cast_max, Int.cast_zero]
    exact max_le (mul_nonneg (hp _) (by positivity)) (IntInterval.mem_fineToGrid (hf _)).1
  have he (t : ℝ) : partialSum p 23 t * scale - evalRow a t =
      ∑ i : Fin 23, (p i.val * scale - a i) * t^i.val := by
    rw [partialSum, ← Fin.sum_univ_eq_sum_range, evalRow, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₁ : 0 ≤ partialSum p 23 x * scale - evalRow a x := by
    rw [he]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h₀ i) (pow_nonneg hx.1 _)
  have h₂ : partialSum p 23 x * scale - evalRow a x ≤ partialSum p 23 1 * scale - evalRow a 1 := by
    rw [he, he]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_pow, mul_one]
    exact mul_le_of_le_one_right (h₀ _) (pow_le_one₀ hx.1 hx.2)
  refine ⟨a,rfl,fun _ => le_max_left .., ?_, ?_⟩
  · linarith only [h₁, mul_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) scale)]
  · change _ ≤ (cap.fineToGrid.hi:ℝ) - _
    linarith only [h₂, mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α := ℝ) scale),
      (IntInterval.mem_fineToGrid hc).2]


private def natArg {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m+1 => f m.succ
private theorem natArg_eq {α : Type} (n : ℕ) (f : ℕ → α) : natArg n f = f n := by
  cases n <;> rfl

private def onRat (q : ℚ) (f : ℚ → Packet) : Packet :=
  natArg q.num.natAbs fun n => natArg q.den fun d => f ((n:ℚ) / d)
private theorem onRat_eq {q : ℚ} (h : 0 ≤ q) (f : ℚ → Packet) : onRat q f = f q := by
  rw [onRat,natArg_eq,natArg_eq]
  have he : (q.num.natAbs:ℚ) = q.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)]
  rw [he,Rat.num_div_den]

def fixed (i : Fine) : Packet := ⟨max 0 i.fineToGrid.lo,i.fineToGrid.hi⟩

private theorem fixed_sound {i : Fine} {z x : ℝ} (hi : i.Mem z) (hz : 0 ≤ z) :
    (fixed i).Valid 23 scale x z := by
  let p : Row := fun k => if k = 0 then max 0 i.fineToGrid.lo else 0
  have he (t : ℝ) : evalRow p t = ((max 0 i.fineToGrid.lo:ℤ):ℝ) := by
    simp [evalRow,p,ite_mul]
  have h := IntInterval.mem_fineToGrid hi
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [fixed,packRow_eq_sum,p,ite_mul]
  · intro k
    exact ite_nonneg (le_max_left ..) le_rfl
  · rw [he,Int.cast_max,Int.cast_zero]
    exact max_le (by positivity) h.1
  · rw [he,he]
    exact sub_le_sub h.2 le_rfl

def expBase (a b : ℚ) := if b = 0 then fixed (expStart a)
    else ofSeries (expSeriesBox a b) (expStart (a-b))
def boysBase (a b : ℚ) := if b = 0 then fixed (boysStart a)
    else ofSeries (boysSeriesBox a b) (boysStart (a-b))
def expPacket (a b : ℚ) := onRat a fun t => onRat b (expBase t)
def boysPacket (a b : ℚ) := onRat a fun t => onRat b (boysBase t)


theorem expPacket_sound {a b : ℚ} {x : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hx : x ∈ Icc (0:ℝ) 1) : (expPacket a b).Valid 23 scale x (Real.exp (-a+b*x)) := by
  have h : (0:ℝ) ≤ b := by exact_mod_cast hb
  rw [expPacket, onRat_eq (hb.trans ha), onRat_eq hb, expBase]
  split
  · rename_i he
    subst b
    simpa using fixed_sound (x := x) (expStart_sound ha) (Real.exp_nonneg _)
  apply ofSeries_sound hx (expCoeff_nonneg a h) (expSeriesBox_sound (hb.trans ha) hb)
    (expStart_sound (sub_nonneg.mpr ha))
  rw [Rat.cast_sub, neg_sub, sub_eq_neg_add (b:ℝ)]
  exact exp_enclosure a h hx 23

theorem boysPacket_sound {a b : ℚ} {x : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hx : x ∈ Icc (0:ℝ) 1) : (boysPacket a b).Valid 23 scale x (boysF0 (a-b*x)) := by
  have h : (0:ℝ) ≤ b := by exact_mod_cast hb
  rw [boysPacket, onRat_eq (hb.trans ha), onRat_eq hb, boysBase]
  split
  · rename_i he
    subst b
    have hz : 0 ≤ boysF0 a := by rw [← moment_base]; exact moment_nonneg _ _
    simpa using fixed_sound (x := x) (boysStart_sound ha) hz
  apply ofSeries_sound hx (boysCoeff_nonneg a h) (boysSeriesBox_sound (hb.trans ha) hb)
    (boysStart_sound (sub_nonneg.mpr ha))
  rw [Rat.cast_sub]
  exact boys_enclosure a h hx 23

def affine (a b : ℚ) : Packet :=
  ⟨packRow radix (fun i : Fin 23 => if i = 0 then (IntInterval.rat (D := scale) a).lo else
      if i = 1 then (IntInterval.rat (D := scale) b).lo else 0),
    (IntInterval.rat (D := scale) a).hi + (IntInterval.rat (D := scale) b).hi⟩

theorem affine_sound {x : ℝ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ Icc (0:ℝ) 1) :
    (affine a b).Valid 23 scale x (a+b*x) := by
  let A := IntInterval.rat (D := scale) a
  let B := IntInterval.rat (D := scale) b
  let p : Row := fun i => if i = 0 then A.lo else if i = 1 then B.lo else 0
  have hp (u : ℚ) (hu : 0 ≤ u) : 0 ≤ (IntInterval.rat (D := scale) u).lo :=
    Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.mpr hu) (by positivity)) (by positivity)
  have he (t : ℝ) : evalRow p t = A.lo + B.lo*t := by
    rw [evalRow, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hn : ∀ i : Fin 21, i.succ.succ ≠ (1 : Fin 23) := by decide +kernel
    simp [p, Fin.succ_ne_zero, hn]
  have hA : A.Mem a := IntInterval.mem_rat a
  have hB : B.Mem b := IntInterval.mem_rat b
  refine ⟨p,rfl,fun i => ?_, ?_, ?_⟩
  · unfold p
    split
    · exact hp a ha
    · split
      · exact hp b hb
      · exact le_rfl
  · rw [he]
    linarith only [hA.1, mul_le_mul_of_nonneg_right hB.1 hx.1]
  · rw [he, he]
    change _ ≤ ((A.hi+B.hi:ℤ):ℝ) - _
    rw [Int.cast_add]
    linarith only [hA.2,hB.2,mul_le_of_le_one_right (sub_nonneg.mpr hB.1) hx.2]

end Packet


namespace Packet

def rounded (p : Packet) : Model :=
  let q := digits p.code
  let a : Row := fun i => q (i.castLE (by decide)) / (scale:ℤ)^2
  ⟨a, -((intSum a * (scale:ℤ)^2 - p.top) / (scale:ℤ)^2)⟩

def check (p : Packet) (a : Model) : Bool :=
  let q := digits p.code
  decide (p.top < radix ∧ (∀ i, 0 ≤ (scale:ℤ)^2 * pad a.coeff i ∧
    (scale:ℤ)^2 * pad a.coeff i ≤ q i ∧ q i < radix) ∧
    packRow radix q = p.code ∧ p.top - intSum a.coeff * (scale:ℤ)^2 ≤ a.error * (scale:ℤ)^2)

theorem check_sound {p : Packet} {a : Model} {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (h : p.Valid 45 (scale*scale*scale) x y) (hc : p.check a = true) :
    a.Mem x y := by
  obtain ⟨q, hq, h₀,h₁,h₂⟩ := h
  simp only [check, decide_eq_true_eq] at hc
  obtain ⟨hu,hd,he,hm⟩ := hc
  have htop : evalRow q 1 ≤ p.top := by linarith
  have heq : q = digits p.code := by
    apply packRow_injective_of_bound (r := radix) (by decide) _ (hq.symm.trans he.symm)
    intro i
    have hi : (q i:ℝ) ≤ evalRow q 1 := by
      simp only [evalRow, one_pow, mul_one]
      exact Finset.single_le_sum (f := fun i => (q i:ℝ)) (fun j _ => by exact_mod_cast h₀ j)
        (Finset.mem_univ i)
    have hr : q i ≤ p.top := by exact_mod_cast hi.trans htop
    exact abs_sub_lt_iff.mpr ⟨by linarith [(hd i).1,(hd i).2.1], by linarith [(hd i).2.2,h₀ i]⟩
  have hsmall (i : Fin 45) : 0 ≤ q i - (scale:ℤ)^2 * pad a.coeff i := by
    rw [heq]
    exact sub_nonneg.mpr (hd i).2.1
  have hh := between hsmall hx
  have hm' : (p.top:ℝ) - evalRow a.coeff 1 * (scale:ℝ)^2 ≤ a.error * (scale:ℝ)^2 := by
    simp only [evalRow, one_pow, mul_one]
    rw [intSum_eq] at hm
    exact_mod_cast hm
  have hdiff (t : ℝ) : evalRow (fun i => q i - (scale:ℤ)^2 * pad a.coeff i) t =
      evalRow q t - (scale:ℝ)^2 * evalRow a.coeff t := by
    rw [← eval_pad a.coeff]
    simp only [evalRow, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hdiff, hdiff] at hh
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  push_cast at h₁ h₂
  have h₃ : 0 ≤ y*scale - evalRow a.coeff x := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < (scale:ℝ)^2 by positivity)
    linarith only [h₁,hh.1]
  rw [Model.Mem, abs_of_nonneg h₃]
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ)^2 by positivity)
  linarith only [hh.2,hm',h₂]
end Packet


private theorem times_val (a b : G) (r : ℝ) : (a*b).val r = a.val r * b.val r := rfl
private theorem plus_val (a b : G) (r : ℝ) : (a+b).val r = a.val r + b.val r := rfl
private theorem minus_val (a b : G) (r : ℝ) : (a-b).val r = a.val r - b.val r := rfl

namespace Atomic

def arg (w u v : ℚ) := w*(4*u^2 + v^2*(3501/1000)^2)
def slope (w v : ℚ) := w*v^2*((3501/1000)^2-(2799/1000)^2)

private theorem slope_bounds {w : ℚ} (h : 0 ≤ w) (u v : ℚ) :
    0 ≤ slope w v ∧ slope w v ≤ arg w u v := by
  have e : arg w u v - slope w v = w*(4*u^2 + v^2*(2799/1000)^2) := by
    unfold arg slope
    ring
  exact ⟨mul_nonneg (mul_nonneg h (sq_nonneg _)) (by norm_num),
    sub_nonneg.mp (by rw [e]; positivity)⟩

private theorem dist_val (r : ℝ) (w u v : ℚ) :
    (G.lit w * distSq u v).val r = arg w u v - slope w v * coord r := by
  simp only [times_val, distSq, plus_val, G.lit, G.radius, id_eq, arg, slope, coord]
  push_cast
  ring

def A₀ (a b : AO) (i j : Prim) := arg (reduced i j) (CCH4.x a-CCH4.x b) (CCH4.y a-CCH4.y b)
def B₀ (a b : AO) (i j : Prim) := slope (reduced i j) (CCH4.y a-CCH4.y b)
def pairFactor (i j : Prim) : Grid :=
  (IntInterval.rat (weight i * weight j)).mul
    ((IntInterval.rat ((4 * reduced i j / width i j)^3)).sqrt.sqrt)
def factor (w : ℚ) : Grid :=
  ((IntInterval.rat w).mul (IntInterval.fromRat RatInterval.pi).inv).sqrt.scaleBy 2

noncomputable def pairReal (i j : Prim) : ℝ :=
  ((weight i * weight j:ℚ):ℝ) *
    Real.sqrt (Real.sqrt ((((4 * reduced i j / width i j)^3:ℚ)):ℝ))

private theorem params : ∀ i j, 0 ≤ weight i * weight j ∧ 0 ≤ reduced i j ∧
    0 < width i j ∧ 0 ≤ (4 * reduced i j / width i j)^3 := by decide +kernel

private theorem rat_pos {w : ℚ} (h : 0 ≤ w) : 0 ≤ (IntInterval.rat (D := scale) w).lo :=
  Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.mpr h) (by positivity)) (by positivity)

private theorem pair_mem (i j : Prim) : (pairFactor i j).Mem (pairReal i j) := by
  exact IntInterval.mem_mul (IntInterval.mem_rat _) (IntInterval.mem_sqrt
    (Int.natCast_nonneg _) (IntInterval.mem_sqrt (rat_pos (params i j).2.2.2)
      (IntInterval.mem_rat _)))

private theorem pair_pos (i j : Prim) : 0 ≤ pairReal i j :=
  mul_nonneg (by exact_mod_cast (params i j).1) (Real.sqrt_nonneg _)

private theorem factor_mem {w : ℚ} (h : 0 ≤ w) (r : ℝ) :
    (factor w).Mem ((potentialFactor w).val r) := by
  let P := IntInterval.fromRat (D := scale) RatInterval.pi
  have hp : 0 < P.lo := by decide +kernel
  have hI : 0 ≤ ((IntInterval.rat w).mul P.inv).lo := by
    have h₁ := rat_pos h
    have h₂ : 0 ≤ (IntInterval.rat (D := scale) w).hi := by
      have hw : (0:ℝ) ≤ w := by exact_mod_cast h
      exact_mod_cast (mul_nonneg hw (Nat.cast_nonneg (α := ℝ) scale)).trans
        (IntInterval.mem_rat _).2
    have h₃ : 0 ≤ P.inv.lo := by decide +kernel
    have h₄ : 0 ≤ P.inv.hi := by decide +kernel
    exact Int.ediv_nonneg (le_min (le_min (mul_nonneg h₁ h₃) (mul_nonneg h₁ h₄))
      (le_min (mul_nonneg h₂ h₃) (mul_nonneg h₂ h₄))) (by positivity)
  have he := IntInterval.mem_scaleBy (IntInterval.mem_sqrt hI (IntInterval.mem_mul
    (IntInterval.mem_rat w) (IntInterval.mem_inv (.inl hp)
      (IntInterval.mem_fromRat RatInterval.mem_pi)))) 2
  simpa only [factor, P, potentialFactor, times_val, G.lit, G.root, G.recip, G.pi,
    Rat.cast_ofNat, Nat.cast_ofNat] using he

private theorem overlap_val (r : ℝ) (a b : AO) (i j : Prim) :
    (overlapTerm a b i j).val r = pairReal i j *
      Real.exp (-(A₀ a b i j:ℝ) + B₀ a b i j * coord r) := by
  rw [overlapTerm, times_val]
  change pairReal i j * Real.exp (-((G.lit _ * distSq _ _).val r)) = _
  rw [dist_val, neg_sub, sub_eq_neg_add]
  rfl

def expo (b : AO) (i j : Prim) := Packet.expPacket (A₀ 0 b i j) (B₀ 0 b i j)
def s (b : AO) := Packet.total fun i => Packet.total fun j =>
  ((expo b i j).mul (Packet.affine 1 0)).times (pairFactor i j)

def kin (b : AO) (positive : Bool) := Packet.total fun i => Packet.total fun j =>
  let k := if positive then Packet.affine 3 (2*B₀ 0 b i j) else Packet.affine (2*A₀ 0 b i j) 0
  ((expo b i j).mul k).times ((pairFactor i j).mul (.rat (reduced i j)))

def nuc (b : AO) := Packet.total fun i => Packet.total fun j => Packet.total fun c : AO =>
  let w := width i j
  let u := center CCH4.x 0 b i j - CCH4.x c
  let v := center CCH4.y 0 b i j - CCH4.y c
  ((expo b i j).mul (Packet.boysPacket (arg w u v) (slope w v))).times
    ((pairFactor i j).mul (factor w))

def rep (b c d : AO) := Packet.total fun i => Packet.total fun j =>
  Packet.total fun k => Packet.total fun l =>
  let w := width i j * width k l / (width i j + width k l)
  let u := center CCH4.x 0 b i j - center CCH4.x c d k l
  let v := center CCH4.y 0 b i j - center CCH4.y c d k l
  let e := Packet.expPacket (A₀ 0 b i j + A₀ c d k l) (B₀ 0 b i j + B₀ c d k l)
  (e.mul (Packet.boysPacket (arg w u v) (slope w v))).times
    (((pairFactor i j).mul (pairFactor k l)).mul (factor w))

def channel (i : Fin 31) (positive : Bool) : Packet :=
  let b := Fin.ofNat 4 i.val
  if i.val < 4 then if positive then s b else Packet.zero
  else if i.val < 8 then kin b positive
  else if i.val < 12 then if positive then Packet.zero else nuc b
  else if positive then
    let v := representative (Fin.ofNat 19 (i.val - 12))
    rep v.1 v.2.1 v.2.2
  else Packet.zero

abbrev verified (r : ℝ) (p : Packet) (y : ℝ) :=
  p.Valid 45 (scale*scale*scale) (coord r) y

private theorem expo_bounds (a b : AO) (i j : Prim) :
    0 ≤ B₀ a b i j ∧ B₀ a b i j ≤ A₀ a b i j :=
  slope_bounds (params i j).2.1 _ _

private theorem expo_sound {r : ℝ} (hr : r ∈ closedTube) (b : AO) (i j : Prim) :
    (expo b i j).Valid 23 scale (coord r)
      (Real.exp (-(A₀ 0 b i j:ℝ) + B₀ 0 b i j * coord r)) :=
  Packet.expPacket_sound (expo_bounds 0 b i j).1 (expo_bounds 0 b i j).2 (coord_mem hr)

private theorem s_sound {r : ℝ} (hr : r ∈ closedTube) (b : AO) :
    verified r (s b) ((overlap b).val r) := by
  simp only [overlap, G.total_val, s]
  refine Packet.valid_total fun i => Packet.valid_total fun j => ?_
  have h := Packet.valid_times (Packet.valid_mul (expo_sound hr b i j)
    (Packet.affine_sound (by norm_num : (0:ℚ) ≤ 1) (le_refl (0:ℚ)) (coord_mem hr)) (coord_mem hr))
    (pair_mem i j) (pair_pos i j) (coord_mem hr)
  rw [overlap_val, mul_comm (pairReal i j)]
  simpa only [Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, mul_one] using h

private noncomputable def kinVal (r : ℝ) (b : AO) (positive : Bool) : ℝ :=
  ∑ i, ∑ j, (overlapTerm 0 b i j).val r * reduced i j *
    if positive then 3+2*(B₀ 0 b i j:ℝ)*coord r else 2*(A₀ 0 b i j:ℝ)

private theorem kin_sound {r : ℝ} (hr : r ∈ closedTube) (b : AO) (t : Bool) :
    verified r (kin b t) (kinVal r b t) := by
  unfold kin kinVal
  refine Packet.valid_total fun i => Packet.valid_total fun j => ?_
  have hw : (0:ℝ) ≤ reduced i j := by exact_mod_cast (params i j).2.1
  have hb := expo_bounds 0 b i j
  have hh := IntInterval.mem_mul (pair_mem i j) (IntInterval.mem_rat (reduced i j))
  have hg := mul_nonneg (pair_pos i j) hw
  have hp := Packet.valid_times (Packet.valid_mul (expo_sound hr b i j)
    (Packet.affine_sound (by norm_num : (0:ℚ) ≤ 3) (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hb.1)
      (coord_mem hr)) (coord_mem hr)) hh hg (coord_mem hr)
  have hn := Packet.valid_times (Packet.valid_mul (expo_sound hr b i j)
    (Packet.affine_sound (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (hb.1.trans hb.2)) (le_refl (0:ℚ))
      (coord_mem hr)) (coord_mem hr)) hh hg (coord_mem hr)
  rw [overlap_val]
  cases t
  · convert! hn using 1
    push_cast
    ring
  · convert! hp using 1
    simp only [ite_true]
    push_cast
    ring

private theorem kin_eq (r : ℝ) (b : AO) :
    (kinetic b).val r = kinVal r b true - kinVal r b false := by
  simp only [kinetic, G.total_val, kinVal, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [times_val, times_val, minus_val, dist_val]
  simp only [A₀, B₀, show CCH4.x 0 = 0 from rfl, show CCH4.y 0 = 0 from rfl,
    zero_sub, arg, slope, neg_sq, G.lit, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  ring

private theorem boys_sound {r : ℝ} (hr : r ∈ closedTube) {w : ℚ} (hw : 0 ≤ w) (u v : ℚ) :
    (Packet.boysPacket (arg w u v) (slope w v)).Valid 23 scale (coord r)
      ((G.lit w * distSq u v).boys.val r) := by
  change Packet.Valid _ _ _ _ (boysF0 ((G.lit w * distSq u v).val r))
  rw [dist_val]
  exact Packet.boysPacket_sound (slope_bounds hw u v).1 (slope_bounds hw u v).2 (coord_mem hr)

private theorem factor_pos (r : ℝ) (w : ℚ) : 0 ≤ (potentialFactor w).val r := by
  rw [potentialFactor, times_val]
  exact mul_nonneg (by norm_num [G.lit]) (Real.sqrt_nonneg _)

private theorem nuc_sound {r : ℝ} (hr : r ∈ closedTube) (b : AO) :
    verified r (nuc b) (-((attraction b).val r)) := by
  simp only [attraction, G.total_val, ← Finset.sum_neg_distrib, nuc]
  refine Packet.valid_total fun i => Packet.valid_total fun j => ?_
  rw [times_val, times_val, times_val, G.total_val, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Packet.valid_total fun c => ?_
  have hw := (params i j).2.2.1.le
  have h := Packet.valid_times (Packet.valid_mul (expo_sound hr b i j)
    (boys_sound hr hw (center CCH4.x 0 b i j - CCH4.x c)
      (center CCH4.y 0 b i j - CCH4.y c)) (coord_mem hr))
    (IntInterval.mem_mul (pair_mem i j) (factor_mem hw r))
    (mul_nonneg (pair_pos ..) (factor_pos ..)) (coord_mem hr)
  rw [overlap_val]
  convert! h using 1
  rw [show (G.lit (-1)).val r = -1 by norm_num [G.lit]]
  ring

private theorem rep_sound {r : ℝ} (hr : r ∈ closedTube) (b c d : AO) :
    verified r (rep b c d) ((repulsion b c d).val r) := by
  simp only [repulsion, G.total_val, rep]
  refine Packet.valid_total fun i => Packet.valid_total fun j =>
    Packet.valid_total fun k => Packet.valid_total fun l => ?_
  have h₁ := expo_bounds 0 b i j
  have h₂ := expo_bounds c d k l
  have hw : 0 ≤ width i j * width k l / (width i j + width k l) := by
    have := (params i j).2.2.1
    have := (params k l).2.2.1
    positivity
  have h := Packet.valid_times (Packet.valid_mul
    (Packet.expPacket_sound (add_nonneg h₁.1 h₂.1) (add_le_add h₁.2 h₂.2) (coord_mem hr))
    (boys_sound hr hw (center CCH4.x 0 b i j - center CCH4.x c d k l)
      (center CCH4.y 0 b i j - center CCH4.y c d k l)) (coord_mem hr))
    (IntInterval.mem_mul (IntInterval.mem_mul (pair_mem i j) (pair_mem k l)) (factor_mem hw r))
    (mul_nonneg (mul_nonneg (pair_pos ..) (pair_pos ..)) (factor_pos ..)) (coord_mem hr)
  rw [eriTerm, times_val, times_val, times_val, overlap_val, overlap_val]
  convert! h using 1
  rw [Rat.cast_add, Rat.cast_add, neg_add, add_mul,
    show -(A₀ 0 b i j:ℝ) + -(A₀ c d k l:ℝ) +
      (B₀ 0 b i j * coord r + B₀ c d k l * coord r) =
      (-(A₀ 0 b i j:ℝ)+B₀ 0 b i j*coord r) + (-(A₀ c d k l:ℝ)+B₀ c d k l*coord r) by ring,
    Real.exp_add (-(A₀ 0 b i j:ℝ)+B₀ 0 b i j*coord r) (-(A₀ c d k l:ℝ)+B₀ c d k l*coord r)]
  ring

def model (i : Fin 31) := (channel i true).rounded.sub (channel i false).rounded
def check (i : Fin 31) := (channel i true).check (channel i true).rounded &&
  (channel i false).check (channel i false).rounded

theorem ao_checked {r : ℝ} (hr : r ∈ closedTube) (i : Fin 31) (f g : Model)
    (h : ((channel i true).check f && (channel i false).check g) = true) :
    (f.sub g).Mem (coord r) ((ao i).val r) := by
  obtain ⟨hp, hn⟩ := Bool.and_eq_true_iff.mp h
  have applyPackets {a b : ℝ} (ha : verified r (channel i true) a)
      (hb : verified r (channel i false) b) (he : (ao i).val r = a-b) :
      (f.sub g).Mem (coord r) ((ao i).val r) := by
    rw [he]
    exact Model.mem_sub (Packet.check_sound (coord_mem hr) ha hp)
      (Packet.check_sound (coord_mem hr) hb hn)
  let j := Fin.ofNat 4 i.val
  let v := representative (Fin.ofNat 19 (i.val - 12))
  by_cases he : i.val < 4
  · apply applyPackets (a := (overlap j).val r) (b := 0)
    · simpa only [channel,ite_eq_left he,ite_true] using s_sound hr j
    · simp [channel,he,verified,Packet.valid_zero]
    · simp [ao,he,j]
  by_cases hf : i.val < 8
  · apply applyPackets (a := kinVal r j true) (b := kinVal r j false)
    · simpa only [channel,ite_eq_right he,ite_eq_left hf] using kin_sound hr j true
    · simpa only [channel,ite_eq_right he,ite_eq_left hf] using kin_sound hr j false
    · simpa only [ao,ite_eq_right he,ite_eq_left hf] using kin_eq r j
  by_cases hg : i.val < 12
  · apply applyPackets (a := 0) (b := -((attraction j).val r))
    · simp [channel,he,hf,hg,verified,Packet.valid_zero]
    · simpa [channel,he,hf,hg,j] using nuc_sound hr j
    · simp [ao,he,hf,hg,j]
  · apply applyPackets (a := (repulsion v.1 v.2.1 v.2.2).val r) (b := 0)
    · simpa [channel,he,hf,hg,v] using rep_sound hr v.1 v.2.1 v.2.2
    · simp [channel,he,hf,hg,verified,Packet.valid_zero]
    · simp [ao,he,hf,hg,v]
theorem ao_enclosure {r : ℝ} (hr : r ∈ closedTube) (i : Fin 31) (h : check i = true) :
    (model i).Mem (coord r) ((ao i).val r) := ao_checked hr i _ _ h
end Atomic


namespace Model
def total {n : ℕ} (p : Fin n → Model) := Fin.foldr n (fun i s => (p i).add s) zero

theorem mem_total {n : ℕ} {p : Fin n → Model} {g : Fin n → ℝ} {x : ℝ}
    (h : ∀ i, (p i).Mem x (g i)) : (total p).Mem x (∑ i, g i) := by
  induction n with
  | zero => simpa [total] using mem_zero x
  | succ n ih =>
    rw [total, Fin.foldr_succ, Fin.sum_univ_succ]
    exact mem_add (h 0) (ih (fun i => h i.succ))

def product (p q : Model) : Model :=
  let z := productDigits p q
  let c : Model := ⟨fun i => z (i.castLE (by decide)) / scale, 0⟩
  ⟨c.coeff, -((-mismatch p q c) / scale)⟩

def lower (p : Model) := (p.range 0 1 1).lo
theorem lower_sound {p : Model} {x y : ℝ} (h : p.Mem x y) (hx : x ∈ Icc (0:ℝ) 1) :
    (p.lower : ℝ) ≤ y*scale :=
  (range_sound h le_rfl (by decide : 0 < (1:ℕ)) (by simpa using hx)).1

theorem root_lower (p : Model) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (p.exactPart.lower:ℝ) ≤ evalRow p.coeff x := by
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  have he : p.exactPart.Mem x (evalRow p.coeff x/scale) := by
    simp [Mem,exactPart,div_mul_cancel₀ _ hg.ne']
  simpa only [div_mul_cancel₀ _ hg.ne'] using lower_sound he hx
end Model

namespace Molecular

abbrev Labels := AO × AO × AO × AO
def label : Fin 19 → Labels :=
  ![(0,0,0,0),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,1),(0,1,2,3),
    (0,2,0,2),(0,2,1,3),(0,3,0,3),(0,3,1,2),(1,1,1,1),(1,1,2,2),(1,1,3,3),
    (1,2,1,2),(1,3,1,3),(2,2,2,2),(2,2,3,3),(2,3,2,3),(3,3,3,3)]

def index (p q u v : AO) : Fin 19 :=
  let a := min p q
  let b := max p q
  let c := min u v
  let d := max u v
  let key := fun i : Fin 19 => let t := label i
    t = (a,b,c,d) ∨ t = (c,d,a,b)
  Fin.foldr 19 (fun i s => if key i then i else s) 0

private theorem index_correct : ∀ p q u v, CCH4.flip p q = CCH4.flip u v →
    let t := label (index p q u v)
    t = (p,q,u,v) ∨ t = (q,p,u,v) ∨ t = (p,q,v,u) ∨ t = (q,p,v,u) ∨
    t = (u,v,p,q) ∨ t = (u,v,q,p) ∨ t = (v,u,p,q) ∨ t = (v,u,q,p) := by decide +kernel

private theorem allowed : ∀ i, let t := label i
    CCH4.flip t.1 t.2.1 = CCH4.flip t.2.2.1 t.2.2.2 := by decide +kernel

noncomputable def value (r : ℝ) (t : Labels) :=
  (moERI ao t.1 t.2.1 t.2.2.1 t.2.2.2).val r

theorem moERI_index (r : ℝ) (p q u v : AO) (h : CCH4.flip p q = CCH4.flip u v) :
    (moERI ao p q u v).val r = value r (label (index p q u v)) := by
  have sw (a b c d : AO) : (moERI ao a b c d).val r = (moERI ao a b d c).val r :=
    (moERI_exchange r a b c d).trans ((moERI_swap r c d a b).trans (moERI_exchange r d c a b))
  rcases index_correct p q u v h with he|he|he|he|he|he|he|he <;> rw [he]
  · rfl
  · exact moERI_swap ..
  · exact sw ..
  · exact double_swap ..
  · exact moERI_exchange ..
  · exact (moERI_swap r p q u v).trans (moERI_exchange ..)
  · exact (sw p q u v).trans (moERI_exchange ..)
  · exact (double_swap r p q u v).trans (moERI_exchange ..)

structure Data where
  atomic : Fin 31 → Model
  root : AO → Model
  one : AO → Model
  eri : Fin 19 → Model

def AtomicValid (z : Fin 31 → Model) : Prop :=
  ∀ r ∈ closedTube, ∀ i, (z i).Mem (coord r) ((ao i).val r)

theorem atomic_valid (h : ∀ i, Atomic.check i = true) : AtomicValid Atomic.model :=
  fun _ hr i => Atomic.ao_enclosure hr i (h i)

namespace Data
def eigen (z : Data) (p : AO) := Model.total fun i : AO =>
  (z.atomic (Fin.ofNat 31 i.val)).times (sign p i)
def core (z : Data) (p : AO) := Model.total fun i : AO =>
  ((z.atomic (Fin.ofNat 31 (4+i.val))).add (z.atomic (Fin.ofNat 31 (8+i.val)))).times (sign p i)
def numerator (z : Data) (q u v : AO) :=
  Model.total fun b => Model.total fun c => Model.total fun d =>
    (z.atomic (Fin.ofNat 31 (12+(key4 0 b c d).val))).times (sign q b * sign u c * sign v d)

def basicOK (z : Data) (p : AO) : Bool :=
  (z.eigen p).sqrtOK (z.root p) (z.root p).exactPart.lower &&
    (z.core p).quotientOK (z.eigen p) (z.one p) (z.eigen p).lower

def eriOK (z : Data) (i : Fin 19) : Bool :=
  let (p,q,u,v) := label i
  let a := (z.root p).product (z.root q)
  let b := (z.root u).product (z.root v)
  let c := a.product b
  let d := c.times 4
  (z.root p).mulOK (z.root q) a && (z.root u).mulOK (z.root v) b &&
    a.mulOK b c && (z.numerator q u v).quotientOK d (z.eri i) d.lower

def integral (z : Data) (p q u v : AO) :=
  if CCH4.flip p q = CCH4.flip u v then z.eri (index p q u v) else Model.zero

variable {z : Data} {r : ℝ}

theorem eigen_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube) (p : AO) :
    (z.eigen p).Mem (coord r) ((lambda ao p).val r) := by
  rw [lambda, walsh_val, eig]
  exact Model.mem_total fun i => Model.mem_times (h r hr _) _

theorem core_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube) (p : AO) :
    (z.core p).Mem (coord r) ((walsh (coreRow ao) p).val r) := by
  rw [walsh_val, eig]
  exact Model.mem_total fun i => Model.mem_times (Model.mem_add (h r hr _) (h r hr _)) _

theorem root_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube) (p : AO)
    (hp : z.basicOK p = true) :
    (z.root p).Mem (coord r) (Real.sqrt ((lambda ao p).val r)) :=
  Model.sqrt_sound (eigen_sound h hr p) (coord_mem hr) (overlap_positive r hr p).le
    (Model.root_lower _ (coord_mem hr)) (Bool.and_eq_true_iff.mp hp).1

theorem one_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube) (p : AO)
    (hp : z.basicOK p = true) :
    (z.one p).Mem (coord r) ((moOne ao p).val r) := by
  have he := eigen_sound h hr p
  rw [moOne, times_val]
  simpa only [div_eq_mul_inv, G.recip] using Model.quotient_sound (core_sound h hr p) he (coord_mem hr)
    (Model.lower_sound he (coord_mem hr)) (Bool.and_eq_true_iff.mp hp).2

theorem eri_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube)
    (hb : ∀ p, z.basicOK p = true) (i : Fin 19) (hi : z.eriOK i = true) :
    (z.eri i).Mem (coord r) (value r (label i)) := by
  have he := allowed i
  unfold eriOK at hi
  generalize label i = t at hi he ⊢
  obtain ⟨p,q,u,v⟩ := t
  simp only [Bool.and_eq_true_iff] at hi
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hi
  have hs (a : AO) := root_sound h hr a (hb a)
  have hx := coord_mem hr
  have hd := Model.mem_times (Model.mul_sound (Model.mul_sound (hs p) (hs q) hx h₁)
    (Model.mul_sound (hs u) (hs v) hx h₂) hx h₃) 4
  have hn : (z.numerator q u v).Mem (coord r) (∑ b, ∑ c, ∑ d,
      (sign q b * sign u c * sign v d : ℤ) * (coulomb ao 0 b c d).val r) :=
    Model.mem_total fun _ => Model.mem_total fun _ => Model.mem_total fun _ =>
      Model.mem_times (h r hr _) _
  have hc := Model.quotient_sound hn hd hx (Model.lower_sound hd hx) h₄
  change (z.eri i).Mem _ ((moERI ao p q u v).val r)
  rw [moERI_raw r p q u v he, raw_reduction r p q u v he]
  have scale_div (x a b c d : ℝ) :
      4 * x / (16 * (a * b * c * d)) = x / ((↑(4 : ℤ) : ℝ) * (a * b * (c * d))) := by
    push_cast
    rw [show (16:ℝ) = 4*4 by norm_num]
    simp only [mul_assoc]
    rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [scale_div]
  exact hc

theorem integral_sound (h : AtomicValid z.atomic) (hr : r ∈ closedTube)
    (hb : ∀ p, z.basicOK p = true) (hi : ∀ i, z.eriOK i = true) (p q u v : AO) :
    (z.integral p q u v).Mem (coord r) ((moERI ao p q u v).val r) := by
  by_cases he : CCH4.flip p q = CCH4.flip u v
  · rw [integral, ite_eq_left he, moERI_index r p q u v he]
    exact eri_sound h hr hb _ (hi _)
  · rw [integral, ite_eq_right he, moERI, ite_eq_right he]
    simpa [G.lit] using Model.mem_zero (coord r)

def directM (z : Data) (p q u v : ℕ) :=
  if p%2 = u%2 ∧ q%2 = v%2 then
    z.integral (spatial p) (spatial u) (spatial q) (spatial v) else Model.zero

def antisymM (z : Data) (p q u v : ℕ) :=
  (z.directM p q u v).sub (z.directM p q v u)

def overList (l : List ℕ) (f : ℕ → Model) := l.foldr (fun i s => (f i).add s) Model.zero

def energyM (z : Data) (a : Det) :=
  overList a.occ fun p => (z.one (spatial p)).add
    (overList (a.occ.filter (p < ·)) fun q => z.antisymM p q p q)

def ham (z : Data) (a b : Det) :=
  if irrep a = irrep b ∧ spinDown a = spinDown b then
    match differences a.occ b.occ, differences b.occ a.occ with
    | [], [] => z.energyM a
    | [p,q], [u,v] => (z.antisymM p q u v).times (phase a b)
    | _, _ => Model.zero
  else Model.zero

def sourceM (z : Data) (i : Fin 10) := z.ham (active i) ref
def linearM (z : Data) (i j : Fin 10) :=
  (z.ham (active i) (active j)).sub (if i = j then z.energyM ref else Model.zero)

def curvatureM (z : Data) (i : Fin 10) (k : Fin (10^2)) :=
  let p := (finFunctionFinEquiv (m := 10) (n := 2)).symm k
  ((if p 0 = (p 1).rev then z.sourceM i.rev else Model.zero).sub
    (if p 0 = i then z.sourceM (p 1) else Model.zero)).sub
    (if p 1 = i then z.sourceM (p 0) else Model.zero)

structure Valid (z : Data) : Prop where
  atomicOK : AtomicValid z.atomic
  basic : ∀ p, z.basicOK p = true
  eri : ∀ i, z.eriOK i = true

private theorem direct_sound (h : z.Valid) (hr : r ∈ closedTube) (p q u v : ℕ) :
    (z.directM p q u v).Mem (coord r) ((direct ao p q u v).val r) := by
  unfold directM direct
  split
  · exact integral_sound h.atomicOK hr h.basic h.eri ..
  · simpa [G.lit] using Model.mem_zero (coord r)

private theorem antisym_sound (h : z.Valid) (hr : r ∈ closedTube) (p q u v : ℕ) :
    (z.antisymM p q u v).Mem (coord r) ((antisym ao p q u v).val r) :=
  Model.mem_sub (direct_sound h hr p q u v) (direct_sound h hr p q v u)

private theorem list_sound {f : ℕ → Model} {g : ℕ → G}
    (h : ∀ i, (f i).Mem (coord r) ((g i).val r)) (l : List ℕ) :
    (overList l f).Mem (coord r) ((sumList l g).val r) := by
  induction l with
  | nil => simpa [sumList,overList,G.lit] using Model.mem_zero (coord r)
  | cons i l ih => exact Model.mem_add (h i) ih

private theorem energy_sound (h : z.Valid) (hr : r ∈ closedTube) (a : Det) :
    (z.energyM a).Mem (coord r) ((energy ao a).val r) := by
  unfold energyM energy
  refine list_sound (fun p => ?_) _
  rw [plus_val]
  exact Model.mem_add (one_sound h.atomicOK hr _ (h.basic _))
    (list_sound (fun q => antisym_sound h hr p q p q) _)

theorem ham_sound (h : z.Valid) (hr : r ∈ closedTube) (a b : Det) :
    (z.ham a b).Mem (coord r) ((hamiltonian ao a b).val r) := by
  unfold ham hamiltonian
  split
  · split
    · rename_i h₁ h₂
      rw [h₁,h₂]
      exact energy_sound h hr a
    · rename_i p q u v h₁ h₂
      rw [h₁,h₂]
      dsimp only
      rw [times_val]
      simpa only [G.lit, Rat.cast_intCast] using
        Model.mem_times (antisym_sound h hr p q u v) (phase a b)
    · simpa [G.lit] using Model.mem_zero (coord r)
  · simpa [G.lit] using Model.mem_zero (coord r)

theorem source_sound (h : z.Valid) (hr : r ∈ closedTube) (i : Fin 10) :
    (z.sourceM i).Mem (coord r) (B r i) := ham_sound h hr (active i) ref

theorem coupling_sound (h : z.Valid) (hr : r ∈ closedTube) (i : Fin 10) :
    (z.sourceM i.rev).Mem (coord r) (Q r i) := by
  rw [congrFun (h4_Q_eq_rev_B r) i]
  exact source_sound h hr _

theorem linear_sound (h : z.Valid) (hr : r ∈ closedTube) (i j : Fin 10) :
    (z.linearM i j).Mem (coord r) (A r i j) := by
  unfold linearM A linear
  rw [minus_val]
  apply Model.mem_sub (ham_sound h hr ..)
  split
  · exact energy_sound h hr _
  · simpa [G.lit] using Model.mem_zero (coord r)

theorem curvature_sound (h : z.Valid) (hr : r ∈ closedTube) (i : Fin 10) (k : Fin (10^2)) :
    (z.curvatureM i k).Mem (coord r) (C r i k) := by
  unfold curvatureM C curvature
  dsimp only
  refine Model.mem_sub (Model.mem_sub ?_ ?_) ?_
  · split
    · exact coupling_sound h hr i
    · exact Model.mem_zero _
  all_goals split
            · exact source_sound h hr _
            · exact Model.mem_zero _
end Data
end Molecular

namespace Boxes
abbrev Idx := Fin 10
abbrev IMat := Matrix Idx Idx ℤ
abbrev GMat := Matrix Idx Idx Grid

def exactGrid (a : ℤ) : Grid := ⟨a,a⟩
noncomputable def decode (a : ℤ) := (a:ℝ)/scale

theorem exact_mem (a : ℤ) : (exactGrid a).Mem (decode a) := by
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  simp [IntInterval.Mem,exactGrid,decode,div_mul_cancel₀ _ hg.ne']

def total {n : ℕ} (p : Fin n → Grid) : Grid :=
  ⟨intSum (fun i => (p i).lo), intSum (fun i => (p i).hi)⟩

theorem mem_total {n : ℕ} {p : Fin n → Grid} {f : Fin n → ℝ}
    (h : ∀ i, (p i).Mem (f i)) : (total p).Mem (∑ i, f i) := by
  simp only [IntInterval.Mem,total,intSum_eq,Int.cast_sum,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum (fun i _ => (h i).1),Finset.sum_le_sum (fun i _ => (h i).2)⟩

def magnitude (a : Grid) := max (-a.lo) a.hi
def squares (b : Idx → Grid) := intSum (fun i => magnitude (b i) ^ 2)
def frob (M : GMat) := intSum (fun i => squares (M i))

def Encloses (M : GMat) (A : Mat 10) := ∀ i j, (M i j).Mem (A i j)

private theorem sq_le {b : Idx → Grid} {v : Idx → ℝ} (h : ∀ i, (b i).Mem (v i)) :
    (∑ i, v i ^ 2) * (scale : ℝ)^2 ≤ squares b := by
  simp only [squares,intSum_eq,Int.cast_sum,Int.cast_pow,Finset.sum_mul,← mul_pow]
  refine Finset.sum_le_sum fun i _ => ?_
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self _)
  simp only [magnitude,Int.cast_max,Int.cast_neg,abs_le]
  exact ⟨by linarith [(h i).1, le_max_left (-(b i).lo:ℝ) (b i).hi],
    (h i).2.trans (le_max_right ..)⟩

theorem frob_sound {g : GMat} {G : Mat 10} (h : Encloses g G)
    {bound : ℚ} (hb : 0 ≤ bound)
    (hcheck : (frob g:ℚ) ≤ (bound*scale)^2) : frobeniusNorm G ≤ (bound:ℝ) := by
  have he : (frob g:ℝ) ≤ ((bound:ℝ)*scale)^2 := by exact_mod_cast hcheck
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  rw [mul_pow] at he
  rw [frobeniusNorm_eq, Real.sqrt_le_iff]
  refine ⟨by exact_mod_cast hb, le_of_mul_le_mul_right (le_trans ?_ he)
    (show 0 < (scale:ℝ)^2 by positivity)⟩
  simp only [frob,intSum_eq,Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [Finset.sum_mul] using (sq_le (h i))

def mv (M : GMat) (v : Idx → Grid) : Idx → Grid := fun i =>
  total fun k => (M i k).mul (v k)
def minus (M N : GMat) : GMat := fun i j => (M i j).sub (N i j)
def diag (q : ℚ) : GMat := fun i j => if i = j then .rat q else .point 0
def view (M : IMat) : GMat := fun i j => exactGrid (M i j)
noncomputable def matrix (M : IMat) : Mat 10 := fun i j => decode (M i j)

theorem view_sound (M : IMat) : Encloses (view M) (matrix M) := fun i j => exact_mem (M i j)

theorem minus_sound {M N : GMat} {A B : Mat 10} (ha : Encloses M A) (hb : Encloses N B) :
    Encloses (minus M N) (A - B) := fun i j => IntInterval.mem_sub (ha i j) (hb i j)

theorem diag_sound (q : ℚ) : Encloses (diag q) ((q:ℝ) • (1 : Mat 10)) := by
  intro i j
  by_cases he : i = j
  · simpa [diag,he] using IntInterval.mem_rat (D := scale) q
  · simpa [diag,he] using IntInterval.mem_point (D := scale) 0

private theorem mv_sound (K : IMat) {b : Idx → Grid} {v : E 10}
    (h : ∀ i, (b i).Mem (v i)) (i : Idx) :
    (mv (view K) b i).Mem (matCLM (matrix K) v i) := by
  have apply_matrix (M : Mat 10) : matCLM M v i = ∑ j, M i j * v j := rfl
  rw [apply_matrix]
  exact mem_total (p := fun j => (view K i j).mul (b j)) (f := fun j => matrix K i j * v j)
    (fun j => IntInterval.mem_mul (view_sound K i j) (h j))

theorem source_norm {r : ℝ} {b : Idx → Grid} {K : IMat}
    (h : ∀ i, (b i).Mem (B r i))
    (hc : (squares (mv (view K) b):ℚ) ≤ ((346/1000:ℚ)*scale)^2) :
    ‖matCLM (matrix K) (B r)‖ ≤ 346/1000 := by
  have h₀ (i : Idx) : (mv (view K) b i).Mem (matCLM (matrix K) (B r) i) :=
    mv_sound K (v := B r) h i
  have ht : (squares (mv (view K) b):ℝ) ≤ ((346/1000:ℝ)*scale)^2 := by
    have he : (((squares (mv (view K) b):ℚ)):ℝ) ≤ ((((346/1000:ℚ)*scale)^2:ℚ):ℝ) := Rat.cast_le.mpr hc
    norm_num at he ⊢
    exact he
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [mul_pow] at ht
  exact le_of_mul_le_mul_right ((sq_le h₀).trans ht) (by positivity)

end Boxes
open Boxes

/-- The amplitude and linear part are shared across all geometry boxes. -/
structure Envelope where
  b : Idx → Model
  a : Idx → Idx → Model

def Envelope.Valid (e : Envelope) : Prop := ∀ r ∈ closedTube,
  (∀ i, (e.b i).Mem (coord r) (B r i)) ∧ (∀ i j, (e.a i j).Mem (coord r) (A r i j))

def Molecular.Data.envelope (z : Molecular.Data) : Envelope := ⟨z.sourceM,z.linearM⟩

theorem Molecular.Data.envelope_sound {z : Molecular.Data} (h : z.Valid) : z.envelope.Valid :=
  fun _ hr => ⟨z.source_sound h hr, z.linear_sound h hr⟩

/-- Geometry endpoints in bohr. The integer endpoints l,u enclose m times
the reversed coordinate. Both K and the Cholesky factor L are in 10⁻²⁰ units. -/
structure BoxCert where
  rL : ℚ
  rR : ℚ
  l : ℤ
  u : ℤ
  m : ℕ
  K : IMat
  L : IMat

namespace BoxCert

def abscissa (r : ℚ) := ((3501/1000)^2 - r^2) / ((3501/1000)^2 - (2799/1000)^2)
def geometry (c : BoxCert) := decide (
  (2799/1000:ℚ) ≤ c.rL ∧ c.rL ≤ c.rR ∧ c.rR ≤ 3501/1000 ∧ 0 < c.m ∧
  0 ≤ c.l ∧ c.l ≤ abscissa c.rR*c.m ∧ abscissa c.rL*c.m ≤ c.u ∧ c.u ≤ (c.m:ℤ))

theorem geometry_sound {c : BoxCert} (hg : c.geometry = true)
    {r : ℝ} (hr : r ∈ Icc (c.rL:ℝ) c.rR) :
    r ∈ closedTube ∧ 0 ≤ c.l ∧ 0 < c.m ∧ coord r * c.m ∈ Icc (c.l:ℝ) c.u := by
  obtain ⟨hL,_,hR,hm,hl,h₁,h₂,_⟩ := of_decide_eq_true hg
  have hlo : (2799/1000:ℝ) ≤ c.rL := by
    rw [← show (((2799/1000:ℚ)):ℝ) = 2799/1000 by norm_num]
    exact Rat.cast_le.mpr hL
  have hup : (c.rR:ℝ) ≤ 3501/1000 := by
    rw [← show (((3501/1000:ℚ)):ℝ) = 3501/1000 by norm_num]
    exact Rat.cast_le.mpr hR
  have ha (t : ℚ) : (abscissa t:ℝ) = coord t := by unfold abscissa coord; push_cast; rfl
  have hw {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : coord t ≤ coord s := by
    unfold coord
    exact div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  have h₃ : (c.l:ℝ) ≤ (abscissa c.rR:ℝ)*c.m := by exact_mod_cast h₁
  have h₄ : (abscissa c.rL:ℝ)*c.m ≤ c.u := by exact_mod_cast h₂
  rw [ha] at h₃ h₄
  exact ⟨⟨hlo.trans hr.1,hr.2.trans hup⟩,hl,hm,
    h₃.trans (mul_le_mul_of_nonneg_right (hw (by linarith [hr.1]) hr.2) (by positivity)),
    (mul_le_mul_of_nonneg_right (hw (by linarith) hr.1) (by positivity)).trans h₄⟩
end BoxCert

namespace Fast
open Boxes

/-- Terms 10 through 22 are charged at their full absolute coefficient mass.
Horner shifting keeps the cubic and higher remainders of terms 0 through 9. -/
def amplified (l u : ℤ) (m : ℕ) (p : Model) : Shift :=
  let s := Shift.shift l (u-l) m (fun i : Fin 10 => p.coeff (i.castLE (by decide)))
  let e := p.error + mass (fun i : Fin 13 => p.coeff (Fin.natAdd 10 i))
  ⟨s.a,s.b,s.c,s.rem+e*m^10,m^10⟩
def row (K : IMat) (p : Idx → Idx → Shift) (m : ℕ) (i j : Idx) : Shift :=
  ⟨intSum fun k => K i k * (p k j).a,
   intSum fun k => K i k * (p k j).b,
   intSum fun k => K i k * (p k j).c,
   intSum fun k => |K i k| * (p k j).rem, m^10*scale⟩

def residualGrid (K : IMat) (e : Envelope) (l u : ℤ) (m : ℕ) : GMat :=
  let p := fun i j => amplified l u m (e.a i j)
  fun i j =>
    let d := (row K p m i j).bounds 0
    let a := if i = j then (scale:ℤ) else 0
    ⟨a-d.hi,a-d.lo⟩

def mag (x : Grid) := (magnitude x).toNat
def nsum (p : Idx → ℕ) := Fin.foldr 10 (fun i r => p i + r) 0


def tri (f : Idx → Idx → ℕ) : ℕ :=
  nsum fun i => nsum fun j =>
    if i.val < j.val then 2*f i j else if i.val = j.val then f i j else 0

def residualSize (R : GMat) := tri fun i j =>
  (nsum fun k => mag (R i k) * mag (R j k))^2

def gramSize (G : GMat) := tri fun i j => mag (G i j)^2

def dot (K : IMat) (i j : Idx) := intSum fun k => K i k * K j k

def gramGrid (K : IMat) : GMat :=
  fun i j => IntInterval.out (dot K i j) (dot K i j) scale

def gramDiff (K L : IMat) (b : Idx → Grid) : GMat :=
  let z := total fun i => (b i).mul (b i)
  let u := mv (view K) b
  let v := mv (view K) (fun i => b i.rev)
  let g : GMat := fun i j =>
    ((((v i).mul (v j)).scaleBy 6).add (((u i).mul (u j)).scaleBy 2)).add
      ((z.scaleBy 2).mul (gramGrid K i j))
  minus g (minus (Boxes.diag ((137/100)^2)) (gramGrid L))

/-- The factor L approximates the Cholesky factor of the gap at 1.37.
The reserved Gram error is 1.38² − 1.37². -/
def verify (c : BoxCert) (b : Idx → Grid) (d : GMat) : Bool :=
  c.geometry &&
    decide (residualSize d ≤ (scale^2/10000)^2 ∧
      (squares (mv (view c.K) b):ℚ) ≤ ((346/1000:ℚ)*scale)^2 ∧
      (gramSize (gramDiff c.K c.L b):ℚ) ≤ ((275/10000:ℚ)*scale)^2)

end Fast

open Fast
def BoxCert.check (c : BoxCert) (e : Envelope) : Bool :=
  Fast.verify c (fun i => (amplified c.l c.u c.m (e.b i)).bounds 0)
    (residualGrid c.K e c.l c.u c.m)

namespace Fast

private theorem den_shift {n : ℕ} (l d : ℤ) (m : ℕ) (p : Fin n → ℤ) :
    (Shift.shift l d m p).den = m^n := by
  induction n with
  | zero => simp [Shift.shift]
  | succ n ih =>
    rw [Shift.shift, Fin.foldr_succ, pow_succ]
    exact congrArg (· * m) (ih (fun i => p i.succ))


private theorem tail_bound {p : Model} {x y : ℝ} (hp : p.Mem x y) (hx : x ∈ Icc (0:ℝ) 1) :
    |y*scale - evalRow (fun i : Fin 10 => p.coeff (i.castLE (by decide))) x| ≤
      ((p.error + mass (fun i : Fin 13 => p.coeff (Fin.natAdd 10 i)):ℤ):ℝ) := by
  let f := fun i : Fin 10 => p.coeff (i.castLE (by decide))
  let g := fun i : Fin 13 => p.coeff (Fin.natAdd 10 i)
  have he : evalRow p.coeff x = evalRow f x + ∑ i : Fin 13, (g i:ℝ) * x^(10+i.val) := by
    rw [evalRow,Fin.sum_univ_add (a := 10) (b := 13)]
    rfl
  have hg : |∑ i : Fin 13, (g i:ℝ) * x^(10+i.val)| ≤ (mass g:ℝ) := by
    simp only [mass,intSum_eq,Int.cast_sum,Int.cast_abs]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  rw [Int.cast_add]
  have hb := (abs_add_le ..).trans (add_le_add hp hg)
  rw [he,← sub_sub,sub_add_cancel] at hb
  exact hb

private theorem amp_sound {p : Model} {x y t : ℝ} {l u : ℤ} {m : ℕ}
    (hp : p.Mem x y) (hx : x ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) (hd : l ≤ u) (hm : 0 < m)
    (ht : t ∈ Icc (0:ℝ) 1) (he : x*m = l + ((u-l:ℤ):ℝ)*t) :
    (amplified l u m p).Valid t (y*scale) := by
  have h := (Shift.shift_valid (fun i : Fin 10 => p.coeff (i.castLE (by decide))) hl (sub_nonneg.mpr hd) hm ht he).2
  rw [den_shift] at h
  refine ⟨by change 0 < m^10; positivity, ?_⟩
  have ht' := mul_le_mul_of_nonneg_right (tail_bound hp hx) (Nat.cast_nonneg (α := ℝ) (m^10))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m^10)), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m^10))] at ht'
  simp only [amplified, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hb := (abs_add_le ..).trans (add_le_add h ht')
  rw [sub_mul] at hb
  convert! hb using 2 <;> push_cast <;> ring

private theorem row_sound {p : Idx → Idx → Shift} {m : ℕ} {t : ℝ} {A : Mat 10}
    (K : IMat) (hm : 0 < m)
    (h : ∀ i j, (p i j).Valid t (A i j * scale))
    (hd : ∀ i j, (p i j).den = m^10) (i j : Idx) :
    (row K p m i j).Valid t ((matrix K * A) i j * scale) := by
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  refine ⟨Nat.mul_pos (pow_pos hm 10) (NeZero.pos _), ?_⟩
  simp only [row,intSum_eq, Matrix.mul_apply, Boxes.matrix, decode, Nat.cast_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_abs, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun k _ => ?_
  have hs := (h k j).2
  rw [hd] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs (abs_nonneg (K i k:ℝ))
  rw [← abs_mul] at h₁
  convert! h₁ using 2
  field_simp

private theorem position {l u : ℤ} {m : ℕ} {r : ℝ}
    (hx : coord r*m ∈ Icc (l:ℝ) u) :
    ∃ t ∈ Icc (0:ℝ) 1, coord r*m = l + ((u-l:ℤ):ℝ)*t := by
  have hd : l ≤ u := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc (0:ℝ) 1, coord r*m = l + ((u-l:ℤ):ℝ)*t := by
    rcases hd.eq_or_lt with h | h
    · subst u
      exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [mul_zero,add_zero]; exact le_antisymm hx.2 hx.1⟩
    · have h' : (l:ℝ) < u := by exact_mod_cast h
      refine ⟨(coord r*m-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr hx.1) (by linarith),
        (div_le_one (by linarith : (0:ℝ) < u-l)).mpr (by linarith [hx.2])⟩, ?_⟩
      rw [Int.cast_sub, mul_div_cancel₀ _ (by linarith : (u:ℝ)-l ≠ 0)]
      ring
  exact ⟨t, ht, ht'⟩

theorem residualGrid_sound {e : Envelope} (he : e.Valid) {r : ℝ} (hr : r ∈ closedTube)
    (K : IMat) {l u : ℤ} {m : ℕ} (hl : 0 ≤ l) (hm : 0 < m)
    (hx : coord r*m ∈ Icc (l:ℝ) u) :
    Encloses (residualGrid K e l u m) (1 - matrix K * A r) := by
  have hd : l ≤ u := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨t,ht,ht'⟩ := position hx
  have hp (i j : Idx) := amp_sound ((he r hr).2 i j) (coord_mem hr) hl hd hm ht ht'
  intro i j
  have h := row_sound K hm hp (fun _ _ => rfl) i j
  have hh := Shift.bounds_sound ht h (show |(matrix K * A r) i j * scale -
    (matrix K * A r) i j * scale| ≤ ((0:ℤ):ℝ) by simp)
  rw [Matrix.sub_apply, Matrix.one_apply]
  let a : Grid := ⟨if i = j then scale else 0, if i = j then scale else 0⟩
  have ha : a.Mem (if i = j then 1 else 0) := by
    split <;> rename_i ha <;> simp [a,ha,IntInterval.Mem]
  simpa only [residualGrid, a, IntInterval.sub,IntInterval.add,IntInterval.neg,
    sub_eq_add_neg] using IntInterval.mem_sub ha hh

private theorem nsum_eq (v : Idx → ℕ) : nsum v = ∑ i, v i := by
  have h {n : ℕ} (f : Fin n → ℕ) :
      Fin.foldr n (fun i r => f i + r) 0 = ∑ i, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.foldr_succ, Fin.sum_univ_succ, ih]
  exact h v

private theorem mag_sound {a : Grid} {x : ℝ} (h : a.Mem x) :
    |x*scale| ≤ mag a := by
  have h₁ : |x*scale| ≤ (magnitude a:ℝ) := by
    simp only [magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨by linarith [h.1,le_max_left (-(a.lo:ℝ)) a.hi],h.2.trans (le_max_right ..)⟩
  exact h₁.trans (by exact_mod_cast Int.self_le_toNat _)


private theorem tri_bound {f : Idx → Idx → ℝ} {g : Idx → Idx → ℕ}
    (hs : ∀ i j, f i j = f j i) (h : ∀ i j, f i j ≤ g i j) :
    ∑ i, ∑ j, f i j ≤ (tri g:ℝ) := by
  let a (i j : Idx) : ℕ := if i.val < j.val then 2*g i j else if i.val = j.val then g i j else 0
  have he (i j : Idx) : 2*f i j ≤ (a i j:ℝ) + a j i := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · simpa only [a,ite_eq_left h',ite_eq_right (not_lt.mpr h'.le),ite_eq_right h'.ne',
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_add,add_zero] using mul_le_mul_of_nonneg_left (h i j)
        (by norm_num : (0:ℝ) ≤ 2)
    · have hh := Fin.ext h'
      subst j
      simp only [a,lt_self_iff_false,ite_false,ite_true]
      linarith [h i i]
    · rw [hs i j]
      simpa only [a,ite_eq_left h',ite_eq_right (not_lt.mpr h'.le),ite_eq_right h'.ne',
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_add,add_zero] using mul_le_mul_of_nonneg_left (h j i)
        (by norm_num : (0:ℝ) ≤ 2)
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  rw [Finset.sum_comm (f := fun i j => (a j i:ℝ))] at hm
  change _ ≤ ((nsum (fun i => nsum fun j => a i j)):ℝ)
  simp only [nsum_eq,Nat.cast_sum]
  linarith

private theorem tri_frob {G : Mat 10} {g : GMat} (h : Encloses g G) (hs : Gᵀ = G)
    {b : ℚ} (hb : 0 ≤ b) (hc : (gramSize g:ℚ) ≤ (b*scale)^2) :
    frobeniusNorm G ≤ (b:ℝ) := by
  have he : (gramSize g:ℝ) ≤ ((b:ℝ)*scale)^2 := by exact_mod_cast hc
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  rw [mul_pow] at he
  rw [frobeniusNorm_eq, Real.sqrt_le_iff]
  refine ⟨by exact_mod_cast hb,le_of_mul_le_mul_right (le_trans ?_ he)
    (show 0 < (scale:ℝ)^2 by positivity)⟩
  simp only [Finset.sum_mul,← mul_pow]
  apply tri_bound
  · intro i j
    rw [show G i j = G j i by simpa only [Matrix.transpose_apply] using congrFun (congrFun hs j) i]
  · intro i j
    simpa only [sq_abs,Nat.cast_pow] using pow_le_pow_left₀ (abs_nonneg _) (mag_sound (h i j)) 2

theorem residual_bound {M : Mat 10} {R : GMat} (h : Encloses R M)
    (hc : residualSize R ≤ (scale^2/10000)^2) : ‖matCLM M‖ ≤ 1/100 := by
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  have hm (i j : Idx) : |(M*Mᵀ) i j * (scale:ℝ)^2| ≤
      (nsum (fun k => mag (R i k)*mag (R j k)):ℝ) := by
    rw [Matrix.mul_apply, Finset.sum_mul, nsum_eq, Nat.cast_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.transpose_apply, sq, mul_mul_mul_comm, abs_mul, Nat.cast_mul]
    exact mul_le_mul (mag_sound (h i k)) (mag_sound (h j k)) (abs_nonneg _) (by positivity)
  have hf : frobeniusNorm (M*Mᵀ) ≤ 1/10000 := by
    rw [frobeniusNorm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((scale:ℝ)^2)^2 by positivity)
    have ht : (residualSize R:ℝ) ≤ (((1:ℝ)/10000)*scale^2)^2 := by
      have h₁ : (residualSize R : ℝ) ≤ (((scale^2/10000:ℕ):ℝ))^2 := by exact_mod_cast hc
      exact h₁.trans (by norm_num [scale])
    rw [mul_pow] at ht
    apply le_trans _ ht
    simp only [Finset.sum_mul]
    apply tri_bound
    · intro i j
      rw [show (M*Mᵀ) i j = (M*Mᵀ) j i by
        simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]]
    · intro i j
      have h' := pow_le_pow_left₀ (abs_nonneg _) (hm i j) 2
      simpa only [sq_abs,mul_pow,Nat.cast_pow] using h'
  have hle := opNorm_le_of_gram_frobenius M 0 0 (μ := 0) le_rfl
    (by norm_num : (0:ℝ) ≤ 1/10000) (D := fun _ => 0) (fun _ => le_rfl)
    (by simp) (by simpa using hf)
  exact hle.trans (Real.sqrt_le_iff.mpr (by norm_num))

theorem gramGrid_sound (M : IMat) : Encloses (gramGrid M) (Boxes.matrix M * (Boxes.matrix M)ᵀ) := by
  intro i j
  have hg : (0:ℝ) < scale := by exact_mod_cast NeZero.pos scale
  have he : (Boxes.matrix M * (Boxes.matrix M)ᵀ) i j * scale * scale = (dot M i j:ℝ) := by
    simp only [dot, intSum_eq, Matrix.mul_apply, Matrix.transpose_apply, Boxes.matrix, decode,
      Finset.sum_mul,Int.cast_sum,Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  exact IntInterval.out_mem (NeZero.pos scale) he.ge he.le

private theorem outer_map (K : Mat 10) (b : Amp) :
    K * outer b b * Kᵀ = outer (matCLM K b) (matCLM K b) := by
  ext i j
  change _ = (∑ k, K i k*b k)*(∑ l, K j l*b l)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, outer, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mapped_gram (K : Mat 10) (r : ℝ) :
    (K * C r)*(K * C r)ᵀ =
      (6:ℝ) • outer (matCLM K (Q r)) (matCLM K (Q r)) +
      (2:ℝ) • outer (matCLM K (B r)) (matCLM K (B r)) +
      (2*‖B r‖^2) • (K*Kᵀ) := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc K, h4_hessian_gram_identity]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one, outer_map]

theorem gramDiff_sound {r : ℝ} {K L : IMat} {b : Idx → Grid}
    (h : ∀ i, (b i).Mem (B r i))
    (hc : (gramSize (gramDiff K L b):ℚ) ≤ ((275/10000:ℚ)*scale)^2) :
    ‖matCLM (Boxes.matrix K * C r)‖ ≤ 138/100 := by
  let G := ((137/100:ℝ)^2) • (1 : Mat 10) - Boxes.matrix L * (Boxes.matrix L)ᵀ
  have hg : Encloses (minus (Boxes.diag ((137/100)^2)) (gramGrid L)) G := by
    have hdiag := diag_sound ((137/100)^2)
    rw [show ((((137/100)^2:ℚ)):ℝ) = (137/100:ℝ)^2 by norm_num] at hdiag
    exact minus_sound hdiag (gramGrid_sound L)
  have hb (i : Idx) : (mv (view K) b i).Mem (matCLM (Boxes.matrix K) (B r) i) :=
    mv_sound K (v := B r) h i
  have hq (i : Idx) : (mv (view K) (fun i => b i.rev) i).Mem (matCLM (Boxes.matrix K) (Q r) i) := by
    have hv (j : Idx) : (b j.rev).Mem (Q r j) := by
      rw [congrFun (h4_Q_eq_rev_B r) j]
      exact h _
    exact mv_sound K (v := Q r) (b := fun j => b j.rev) hv i
  have ht : Encloses (gramDiff K L b) ((Boxes.matrix K * C r)*(Boxes.matrix K * C r)ᵀ - G) := by
    rw [mapped_gram, EuclideanSpace.real_norm_sq_eq]
    apply minus_sound _ hg
    intro i j
    have hn := mem_total (fun k => IntInterval.mem_mul (h k) (h k))
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer, sq,
      Nat.cast_ofNat] using IntInterval.mem_add (IntInterval.mem_add
        (IntInterval.mem_scaleBy (IntInterval.mem_mul (hq i) (hq j)) 6)
        (IntInterval.mem_scaleBy (IntInterval.mem_mul (hb i) (hb j)) 2))
        (IntInterval.mem_mul (IntInterval.mem_scaleBy hn 2) (gramGrid_sound K i j))
  have hf := tri_frob ht (by simp [G,Matrix.transpose_smul]) (b := 275/10000) (by norm_num) hc
  have hle := opNorm_le_of_gram_frobenius (Boxes.matrix K * C r) G (Boxes.matrix L)
    (μ := 137/100) (by norm_num) (by norm_num : (0:ℝ) ≤ 275/10000)
    (D := fun _ => 1) (fun _ => zero_le_one) (by simp [G]) (by simpa using hf)
  exact hle.trans (Real.sqrt_le_iff.mpr (by norm_num))

end Fast

/-- The same preconditioner works throughout the closed box. -/
theorem patch_of_box_cert {e : Envelope} (he : e.Valid) (c : BoxCert)
    (hc : c.check e = true) : ∀ r ∈ Icc (c.rL:ℝ) c.rR, Patch r := by
  intro r hr
  simp only [BoxCert.check, Fast.verify,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  obtain ⟨hg,ha,hb,hc⟩ := hc
  obtain ⟨ht,hl,hm,hx⟩ := BoxCert.geometry_sound hg hr
  have hd : c.l ≤ c.u := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨t,ht0,ht'⟩ := position hx
  have h (i : Idx) := Shift.bounds_sound ht0
    (amp_sound ((he r ht).1 i) (coord_mem ht) hl hd hm ht0 ht')
    (show |B r i * scale - B r i * scale| ≤ ((0:ℤ):ℝ) by simp)
  exact ⟨Boxes.matrix c.K, residual_bound (residualGrid_sound he ht c.K hl hm hx) ha,
    source_norm h hb,gramDiff_sound h hc⟩


namespace Shared

/-- Coefficients in units of 10⁻²⁰, with an offset of 2⁷⁹ per 80-bit word. -/
def unpack (n : ℕ) (err : ℤ) : Model :=
  ⟨fun j => ((((n >>> (80*j.val)) % (2^80)):ℕ):ℤ) - 2^79,err⟩

def positive : Fin 31 → Model :=
  ![unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937857002265935004538133928 1015001,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856948543704380447204005 1015001,
    unpack 39279145022753842117127946834093115372684668357325770037620177888803486331935424671416727872918104762057066493733025222937498963394012799400789265647090733438607606989638639384657668483316969772847341320705053869835641368901464995739454385885042997605275394599101293485845236401236852253140818577587585084861947138908155643698584191351151783489057535592134495225249254079545185538292859418894876905706707818471775638988245767057372770899638918040658096598760666120993420701844961653308823685358596056938588150147256200190585055125494256416122260606197659 1143184,
    unpack 39279145022753844447374589062018862839151859427317131812539610388418229497991299031571798511330719180825526255243522008393404635550322530183135003769983859129095288979445189437156481529058483494179826632503395889241520640235738674125223117687449462642374196247000341433206558573081126702634301110049865744114148461812850489091508936982855860061239891428311427030122252632158189200181521617007472596148340694708373919480015600751830255960893481410104712246693323744690369394915019569404225749414573278947012381819233976462444010225770308876822325735957392 18262796,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856978269122995097401312 1015001,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856924718636664811499068 1015001,
    unpack 39279145022753842313810921225926007807992541391261006924733088575743912580808132050295306961093194475665549375853916353046105375900817803111509354213050268618014192315921792293204255455928553062694101630988955516185409978349304881782585420789992881725022386355937406148634517808760841602698377319929514196439581979830305634139165748196864070353351852422617154337460610612730564238094669519628470094904392034088971704571050517422108503913929248563901195626554895328272548941300537666730030779130492928314157240035433884513568561929665793711713920576798976 2675847,
    unpack 39279145022754029877691576947064949986013840710668893334294843913675925462012436527237321528805112603699269704942321363568154826910216106360071581537265028127851326929810702386498459042551627111315075359882732137295289867057568249101438319132140272674669056597503480786568776920229995934745574280201568412334033055425304411064847672832434239037386861913663704472663273461899656162441047348087518707337371931795260570093758569979792458155765487668947669225928028308403207228025243277582478212939956037811583549007254742363992489717848966867025092069375924 1465080595,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856979726529429530879864 1015001,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856930583679463256499751 1015001,
    unpack 39279145022753842118458841014957687087739850679101833105400262318951356658114212205805878995174308548035463895092590986875235657373363983296041989591626029877444051436513250180753496824716995943344938116078433123448483449470094794133217863567445528021939139929616009741313516657348558070692853844972723302438007462195804974237627486266625891103401702750911892403765833412462000046129305826319520648429064638000797289015171621826562459104047921122796251146949730718419876762209912664613641666425648398702753679467726098287009753421399281366809161779874878 1148703,
    unpack 39279145022753845056370803066487321480574612304971752380475694464876536556495888127225784934227550198676542622657779594023165384266133336521368553874553363920774579693254727444845288945700267721878993943133132791387056685162469714908165590595050554454497321585271375025275367135427460410846108219217050138431409301554124830039324404951679207485591718902192118365487853495079693995079299846573604860248314130093307781468650618098574660240021166167861999829966887325981094378919132125498643042759585302756602629383242985419578673595271372109823999326300665 23918068,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856948210942088737924070 1015001,
    unpack 39279145022753843262948688611011550973775095205225466186698601226979573497721168128510628768248988569000362015348390679834502501729792948017074432394056919509930219539853574989320319565135802129372930243219934725809158661974737324595131855838636382934123162580118952925757725117485591332558469564386202214687626690238328625183318407534530984171965911378394163829979964239274023850378957089870209353345649478894854700391428442661350898054553731327745831527003857227491811674923243873556539101209564444514291941747228921835479442212928137877566173627516256 9742101,
    unpack 39279145022753842200063493995515977561671112428361453240798998555329673974971847800315504949764045665538226337392140192604128068318848182716386882185678247248164278480704058136426962512004839308546443223989062168910804148583095960762429945840990089095462147535621154732928291468967618449670019726524195363444061679231927301553178708166238701271923238381054515379346037459420148973324718134910091696013041167058960831713187760321083780077824845367137851399665493682179448630324625674996179263888908795098850591357036363769941494137879505120296870386145544 1689926,
    unpack 39279145022753842116887578806408038922609522378481992396823146378601476160388774268450303183951825264265532944346527548750070557666587015328575555865539049787068257797944598693605577706210274959165247283169075987036435889964367854491990200548054177582830761209835498820647866380321780832565689495634363680007597669154779871395228041417977441687677706562648250957609812231939701266765127857131943746300335281840996284398100467821404920639992945182835376152174187728595164360759048126966567438750181607935662862372232194766447089935588458661311341381994633 1136246,
    unpack 39279145022753842181137257300358027740047086282372934673643693253161376271491072999475692355724383143365533046437005294949930933784477849884888882312207108904865457189415391711721209582359463017934915418821765043271047689272793060271076837044385214256107294483997331771537146751441381110235156260763515656400928102496453074128317749153504309799427381946427329142536043327318463693620648378892219418014453952993008481886104643184980061931543206012098233134328916843420451900245535054917443862088829204541067661898173463524685162813306290007914463862840845 1578959,
    unpack 39279145022753842911740588636497767449497253251990146616753450379872483293483537236693566737382138072596500783804949608983644796054662708707329601486450341482016281175350106565071902927102441394204600127537836497212645310892915702192624793580769810907275377763771491360371655713582437077599336237934576468278959425145343183797863824193359253866719178198282066982671864452331754604426774429005671973572754113160743502772493532294682122215496274017453471669367699406106476307721868129251444842432195968973136837885763484293254914213587483800279108722810432 6836592,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856915781348585071796121 1015001,
    unpack 39279145022753842124335738569921360801810232633771263793103055652093367922713260211589881504007694922381614671150098929251005043517771029992254189501483526539380754606649082556354224793603661857264011301718393746505095918877859584648206357517229282131448672219346605357807546220578555416404743920819261062358601213601224080376087244698965837482343917918826649886479018367683853865556845911415967962727402956987096856261577492462107760599053101160055935841370810044037299859848529950388936039576121799715705616622075932392863770922414769125301248290353997 1185252,
    unpack 39279145022753842961932538951697920183099258307256165599143721701672365481425277181546114794469342540657022976655937801533846712129436696090075981539342521312545303867331188721870180683314227233254884764796546637035128327599827906487554434487624832392358289004157757728621787726694860249138458785082464263182432916626480733602876882042259854663412911563159114404589991628680298513152159916169168924816898916232958040895119988693197384532082536870888827678548142111071001079996146057877324573520878730744396072342096561266524761242763428754444383118081473 7578148,
    unpack 39279145022753842126763007274468714313477443143300148582427292753485566435714328553581726567776044390294240743781313291309329924413172586182334720239349337000357724489261744312883295194822695071424219147151425357529637979667450990630280558046848760533358316437151594981935003087429236986147297953685882881223851686185467392598406431070118150237047970831420907051437867512398028183325545085307590489142446217407522065122552906452912793600547876413109751711538995313548826668803577881005975883244888883552516464884371981804325571588166931665475916722083074 1203357,
    unpack 39279145022753842121930628691392015148882043736897185492236677400427474426807571172279460261149973657543831218673423449650560350373636505707233159273007025865250969505986175689943502241089905087598059116225405909400299008009796352196879025652170321966064452813707901345745281825842959193502381490941830956378436851539088325623945254411263532521895780396705806155620259162319003747791859998437748308069403285425507411399507253732525992883865281334129094045970758579176314944771943326656598370309158159769688185860976440769920914969969515218845905645488705 1162045,
    unpack 39279145022753842953526805991113150191352546684085614649841612957438414703092190588517604837858324582249658164023490832350198213697990258442157683497282728240704017241589213339580312782810559461261024769195294356285547243283248850643484938324915918348085064701202908607238956952262604304193264517342088214161190181010507512762288913362820292187973881366351072180841311871419453520652549403410410958965969484149287208292488926920526235954641113846470472175887439694582043093774418272697890961807169193657775845853710621165801284907732565591142253358800752 8062100,
    unpack 39279145022753842139957580948827939289892390935599259794249048434041391101329973062866237214858533540336045379107574683801695686595348402550753233355277029045524778587315084112678763932610221892565373328560880326755099568162780423939805086167567680857273536621080720313095234585110380944066683556278778762319843095768640514146378408880349360816283366040441254235667057136551180700433829548335423252698102857696922749269866774844403356346457592440381960162570211577384538788187530884072902189666150079414848254240754738365580273664501029175327594431468682 1281495,
    unpack 39279145022753846981706748155365189673397313627593921426163490880542016111845388617659843455617917357613135072720454370558403703079914729869359512850107760498354051924036719406878984138754510175830818795672738256487490389459878737244908898978028161012022446477821651911100199807660816246932383280526770976662319697233402531652987394633139793816790657233978993650072595708670820572231660707991239142695635336651423011764911925936861694092405658097296717626906544103152214976266263480377775892925078194339243600253031193513667204706128167543790729713072567 42748497,
    unpack 39279145022753844231799428487736044388610332002766282617542751391823702729612445434699557446825784617867834290013949936076758824903532077728264963210868949750096071591241786712976031766398837538489712353443098531175002544701177363337870716019494816272953962882428748568893089438244874823168428390663521611369404785910474183069318124117531405785189986992591688514265827107406604967879218680027661521384026005255289875067647885934302100057294390151317980387516332012818611641685218463076610305885306955218944560029847490490540687819361066924033787555100619 19171329]

def negative : Fin 31 → Model :=
  ![Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856915611372123596906088 1015001,
    unpack 39279145022753842350330291050964983046457767548124111197436167936098985240308082641743065277879546983005777909493328954668076529138912326538354819582954245818872564895249981308108012744846942011020838338720524170089020201726554143754476203050471315244360749622894290851578567254984851349754120292289789564937189636388244150887744362648251606840161826594274487926561179727845886131426511811758832668353435764899019014507520483740796910036050579271451129533020254205080055023918865070843102129952680813103673890018691966349626924192661541289376975798705966 2855878,
    unpack 39279145022754009834448996499994953150322242412141588162641962297193005723466153712024410687257660080184885159577405958982848627497974103365440213142102316467785978291687824142008769839153612929147257195930845044317050268680076778000489570163459509157664547793067582055877434908541246040753967273090270110109386273736594548458090278076501481051598531605037131765735461091492304902612144931671683433057755534487198380893912124479105144713118614670698459650354360923967933282397758332947395145316894573314151367396319154255779567302870972869938433503249403 1233347542,
    unpack 39279145022753849303950480186593647254638561071104490363543982374016767769283412762712540394500818787163704336896653838673711424699055347481018849402272662786336817694149289182004999710333987950910411773576522079854786012119010700427597353142756132391374602549731396619414246016360166240627626819813342823099646356983638519079524970935076308334621961630060480155089516025750631187488790971571922290906626927064899777094452727097261520128516747996662214867913194158717534107705050049198513639596112352505490404874604111966051420291029097711828246910181109 59027245,
    unpack 39279145022753843438735175267023742042101300040846164337696238134988261657296559449856807986552417154945103134063810810073607281345013421554838686901985190138743188414162278895098902533916577384983780179944765723724535627042000564693881331283607912287850529444735038770358514453096035416223153431101071303429140709773821881508071650094038041609670903108117536685933119646824474848827692410268600824297900958485088883192394356182241673340050983958072660867861863078719065692081665367511328675354518966560458569284553440312859138092323850659853101603865596 11712976,
    unpack 39279145022753843602224098320091900163435765238031126903987316948689640163550839582093023206877495519882646448023145358530747595716920354343769130785707285437429280162141419730137544639677775503003564729783336455403538652099924072656692063215384412414734996200047998346429126824970435052006655491147136941045147247908666890979450146036744519891091762252309376374414528608833695284885003215153304562293101957891090201114889098291678549420596143127572719046990614978959266568695697590615425225324645466140953229653059800675455083011081734097542647966721119 13378271,
    unpack 39279145022753860174035882897323276209435125712223462826897244019131527741857878433061548648488820393497303003576278663390833687255022375367598397323813124015754063929411494925794710859287210465198532312125613603541574884110362638540031732359572582072457712241936182434919316989169141124787010340595420783721865299376026145486689129601447794495138502653009764485015463627352741962982431079462939853949019056003041199070079978038893553939214121920317673068916967749465502194783380506634901398187125687136304607730464575852637381149925104437937386998501810 154762132,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero,
    Model.zero]

def root : Fin 4 → Model :=
  ![unpack 39279145022753842797883017094942507524106376801211341066316663742244117576588002922128866953620513033802390596831758781828942496603377198143009616667169496426902179029711388416956259634490924297248098271197120995512864300146655378562071086956524830556288385068003358621026432265346795977046939681098292388016279775689701256830934165631753949052197097791219174678568202610503429925860971605706348385568274576409979339016376081384344672322490184288472242201323269482614128322522216173683592656604390165090749815002730873410190028896424738913545778401732322 1000000000,
    unpack 39279145022753834319864392035234427690354172681530120338094698262746929410153726726006816337870804751273163087244216554503905821013468578943621393667020993319905953341366284383446211869818892488347368461793235592190731981703317511717400656079268340224421919511969512085172323254810520890317609924116563720835344898389449013275180444781324810017171776291340366407922391282194801853977388203342327486657116174489889125710347860431657802440759289050077462298113352036494787494106947771787752258514279604659473935908419601377597510927454652857789698144704479 1000000000,
    unpack 39279145022753843256746101800909298409265100550598239323465424695757469444024450437476946635705805792678738386458792511926449085459091027156113398480531476312820202162596259877775064869409353767288665760916712214409837779402935817144491927630672952930323830260396145045599126269535659615135903366203281173300097782034230637321661233470127917700163343256174100589733373774737533445944263394915284771118436292199212327333533758736788660783396475088376625109006392017188889116266698489472207613396756357628248093293540079962645909941459302134609318872388194 1000000000,
    unpack 39279145022753835727071750212779741321758554371163065139930553881021995994071012186796181879102309103954034436816534423570639407880413371492255296471051528649203197577701088420973753353762210958527981734630925619986058404909973639810570029438009249737972374816234830370592187749604862218753178507662923352871292854858591552037208250066537097620808132055557017602874074007175221909282149764791677748780883839577590537860513391225428661594637344405075692555421017435525496408602196758280433795499572112610234081346325081837615931185313434025894102432450421 1000000000]

def one : Fin 4 → Model :=
  ![unpack 39279145022753844897606388651657466495950424997869080062956738378560380805798127281509572001223151529753004676349728989704504842835920202199321155456149118919095132429593293503278173961307531159177774298353091695922208077490105699057068651856088591585520895108748899361761844002373449927663400366046511392608004115581327440174482800395896340795848137363902087602651127518067035066217165000239075568121130142751839936837691599209986973489822112020626890903833808314129927654494311088147476392923946279354529351951366520265020010202926730788601413590942769 30000000000,
    unpack 39279145022753871696482387111657224319391968117137596935198043887255705057763000056848887994111322617778001595227987144391101193813113250278283884571784784852240371341142546396380662368474607813791651317999360637007331223466585139735812773349490552600367176379778181606491128270946801723341052439759737041976760202671719617373564592331944642959662039623402346906943834649882962667438444322081923886133462482905789099102921240403682577785631616807615117555294121651686100433905385191808087780376303070497190030368562813486366838230169051597604907879511573 30000000000,
    unpack 39279145022753857693262710981708120292242503618498852075932383642637078925884949911839775647455112345809580689986543408095321678514729507546537920690443400406520828577742306348847169678048162891614414366938521447907756341222486156412584989877032775838234215109970464296979257525664358671952905932483623982498751842075675650137666336769367067900541989544445442902679994109669016445694124479377649668453435109139599323636508818051433405111203651393425276057803917262986597267328520969607890000349680176763512875453889626343235963445816045472280877893961607 30000000000,
    unpack 39279145022753889934288740524033371601093166720052609447278983152256298173410789846842120316407239250864041701552789629020997026674219407405674064542403704772974171738257228458731739895159461213667037945983827884834706318548228000535501551922372780173992683159575527744156635882416360261121020423078721353125623222701132094709065425665000366216421760140564152007476571566211640627784277184372512496330455965101417820505988948525120029120090803939149359819212530702734777535388597650700212907666837332487716615318697964812838177874147770890575382021622319 30000000000]

def eri : Fin 19 → Model :=
  ![unpack 39279145022753842467409210047624945556216069925704671544229514321228131136037215689208147397249479899696594598539584517691690186728132609877550720644649723859290192702140800075601035137637904854450758036221690206715252599072947512491283932387816168824007737390601667286672717909398509515940669951211740589699967019196754737487614552660169757026038640933882747692844159549779928359918963094243690931427977271380140878399092305103096806343847728260280459972779348584641411938932780198448402712444271349185450373185085744129210699115359946954005275675234370 50000000000,
    unpack 39279145022753842561073138024065583293866345923608652017817769100563168936751284510659300841193154218802023841804302997033418668418321675046641621207939652925077060595586870600229451816243569721881414227178983691833104450080296055133051559622354037484687777009861439892751165080235535533349423518085287878002834730657461892877318718641178353032031968716020667638192078273206704496845230743357285542914827577601677168682950443937107241031382861705998351225572656167546928832055724062906525083018618619207227864734873378016940862733029118536192596095487384 50000000000,
    unpack 39279145022753842840359342168945700998537802266802903161281151692214097536303830973619337208017697899203949932254409603159511629071614372257634749104435685206890245343175982194110867846322560544786999823156547039114926286218356453999951385002664571143487215451326013377297239886269935654481252332700229113273570878610621042405233785259000000200368426914997133555511375062177589282970544091328063478044196709037078733886168026634701292983018417950253728465458565706912558909799261348976001890797999473781931307230807522208368324371420605706282616526140831 50000000000,
    unpack 39279145022753842559220569194307852957237091255307773172063911774141754743652546011249159865623091970476325328950990954512822170974192110461676687059769388700648765190574786316373131024239247083243289646842412990812582126567003007771049092731646233745619880726653509299093428341781360226982972099745198060083685440646449188212337505037378408381032299888727122824844553558799581109897920558006741761697591423944255509381592083131006979026855292216580597724841852946465112532562420015472244358694913410478993043633414428474597929617433239063470109575402463 50000000000,
    unpack 39279145022753842023178553395197613929930383758370830368048394370547569562743116209222456608408662455536514300174101247398286569022289224390384866341772249767029393656864112837382107086943355873506667611576053988313229607829838516687072229911901594775562217479039856907302892080475716763008983902892862868919089235289884085821610418461487970901437547767811132211581334354667619965308419984898274128434474516493099661277096820272587455453077477796308214439441694875450665864407700660049681091825596518106287810108756718752209683858246544446561715848121573 50000000000,
    unpack 39279145022753842026709019722348250191780243463170171855251897351616488147607341472985322203622445506626072397602219337876929462503753133572421219243065054001983192639288443684073653985572957814501978270391492295362825100858384904187735546064743929629552699883418616832148994772095745930706092550971020074768679982085420599246037371835060567014230205866659677862211491966955238539176063899914755277575400060833823350316446663191122577935786686299981690514469022007054599517107492367695038627462573505117253578615147379055254272289915113542604833642635854 50000000000,
    unpack 39279145022753842617199299925161617751532260479270789181652447823281291008541124511399271151088557300568723320603992342785643831233274270117264640390250140305967620166549703327816147767458577988695847568999220407075468667740942804390411670690873110737282229759210103812825928279247176994780739184066506734345343466906439094460858282010170715678306958315565736768664974790081631095315718764548740929687705503036521582408910715906362191718567763519166634795979064939075891755984413194945074543434411015139657720572570724712480678334035928897426559340338117 50000000000,
    unpack 39279145022753842673022971107448776600899158524091101920804967218570527048181053827286884579022139541283868933984965502604693634668108087432043074450493218300873451374710798665352351840751094155304393046493929688281780369601964246206594230281141270963961848253639160758455688052669289993826631148934921715982138574796625873629080694912451394157985781511959923918619847666143506274841333157308013138011152478573890137146220151940520321628810906400300994286287464575073999535862253438721539211008688354348078608372237486548046621547273905765688189810705136 50000000000,
    unpack 39279145022753842034642659219528835157899468537155939982854417848296244032784513192617507684966333074196025795595569173794273657399909499137027437050259785569646756192837382853868621290532985933733898943879347679510118437433668637766841584868156522770137402856405233255490314613162026834411809266022955540388364614587762590316887836134066424272077486616522704839977995331422618213356656621095431204125619454833505492164405011380176952459740787787185154467593118150049062135980968139178283031639013203287952171499791063677924602884585676606598829729249750 50000000000,
    unpack 39279145022753842028239408319269373596949220465673023227306272427306324193743424236987715661165698972200154177645969836563288926859525725553967515457592863810904251273116459386311280448108731777662563032861689943113799242405346233597739657147259579967295959473844140164136082880677246063273935355446236802557986570313788060877540571311921241540756774594393636395999197280071297862882792971620485232997904704917573511360571825831065095717971871393898828652532187440223158637576830203909776362459605186942713232947192686029489776781042503675129130735504839 50000000000,
    unpack 39279145022753842965586535860256864185309781279892596149037727935794801574854797852179079572622488161269744798239266084335513315486883707487471772834078882801680576257808553155560758321481142454034284194969040519207948030702565554610057535553423290964379153093554089049755670201454204823441480836988697485262342275308231222280110652283291799397071937816539562442161599356971521200522936865523512544429101292196831095500349977488114582264441314130134478027798117000592088236677520286903598147765753260973249756209264226482763585129362082113000269788686738 50000000000,
    unpack 39279145022753842945798444298597922485516958870048828943704675152485526930213383745644091705504200727605140627179080264452994269031764813901848972347083507556300034540727802338139034505029384866163430561509638611650552387383705844510379809765849460020948408048705819222249899720596691177450576703257980611296464141322259205830475290637002733367612044653437489616504683404319912983617209017624360543838853278501666968850858417798264022276418171910826204684821174924934496881699338503288551946109622810286681903324520978749988242971017120655433943124627814 50000000000,
    unpack 39279145022753843316976195247950454036030243230498087785713076002880851837098676252567236858966620896870637243554819841291365102438279464093244140767392839885716538299430309028603306380236212647522623572948835109214185349075943148999008470225278829202693903525240403967300118671490315497576263132466185968716730552309683563488994678473269475437323023735348220223145560774667044800556514133744471320558262392521578177412347772904927076742009940384270400501998691060984068327774192682385132690337004947417796083869335929156593399677272331605246830852222310 50000000000,
    unpack 39279145022753842013805629917158213529176339304471511948544207225735420586501106737555813184460000436349232186554397345337674019033906587330179973402793159983979104409271308974660279412093460237606441442826212266349185596865102573102506918849227141671064684813832497662777441131925277655236244864195840946537777661805949078987309453461131382457740129334178640992113832224844561445489950450524472610235198302427361426392911307235600198688530886008427423003830766026653582182601418645828475612498522090040293546877080766445547093406002126443809875434697623 50000000000,
    unpack 39279145022753843279440573575123722484311223685341945123361015064205563967118266868455873972022181970173914421286631493598824109414751104145866827541827870784060621233413610087599608482972519579244040698067789829871452361319138054118663079651032376332768328296995625413013935966031223258832899325892794414931609334702898139679295155019608104385839020495725565639095912095410193927039498234031780459414746006834902600389768289848868847795748797382352918108295581232254871766933460945741166723429258468587045301804858931733342781819115812017148992693862492 50000000000,
    unpack 39279145022753843296129613607091131072307811633176273389872631806598414704338399885271765156295625739621904631885215729396954838640048995039041138902500572420704291649715655949923034437402162714001726343141812751284414070140467413312684707346174920663671654511205359351154822377321297950422925485527843907780032439155565503697310335474549453615090434968310076284687901918345229767974403970556676893980341350328652008576181956756049749889955456524199818688501295243561376337896834645626419772994002804904331312262739292932128586421366184937482102776087359 50000000000,
    unpack 39279145022753843035738324884229139764298194995751394305982926083027734782506858906035299527886480637964401565700555619807647910328871624597825558429408619055507305216319291209693606747818133867862056363281279633993526480469172170272662389382537186583040811006560804448648706776759928810892284750101625239391738163836439098726997685304944679751421934687765177433318780379871390508205441348125629499128750135163062191143688464731034172651011010834115494008336112731440019713771452425053611948812736092170741898045247317436408359731002566000435136801388367 50000000000,
    unpack 39279145022753842015988631680351632903013600327870636992486026954256223555941191418075513806188531758534831492891717636175929213819849079239013548747485137856569863521743065439632911346037368479255194847046086551439301734725997765040583899432109392564052820828736070973884932945690053593490166492774627391263339194374155157914846005490195862948729238444407204764527797801408109968625345119679192983178812955237837957352531121314664690656151024126820666324920939371261902448072711167467664507563581971229663978169544651493269621787405195292755227586078785 50000000000,
    unpack 39279145022753843850361231345523140781456995765879661208632057710811235102810320987746870198250861920912206916471715420125120494344790837870006536510990799318205976733162391262848342705685167630364852900935481771360513872855485068372588601593668833536042953235461680207375824189820291840092591895336051749717634772794865872906473239240453754131777102465286026720253452926944679662625312237279887979371187731342480717829402101588211810873160703529181896234785062798320303757624040550978296144567767237694948552516907077868205305482984789278423677856910493 50000000000]


def z : Molecular.Data := ⟨fun i => (positive i).sub (negative i),root,one,eri⟩

def atomicCheck (i : Fin 31) := (Atomic.channel i true).check (positive i) &&
  (Atomic.channel i false).check (negative i)

theorem atomic_sound (h : ∀ i, atomicCheck i = true) : Molecular.AtomicValid z.atomic :=
  fun _ hr i => Atomic.ao_checked hr i _ _ (h i)


theorem overlap_and_one : ∀ i, z.basicOK i = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem two_electron : ∀ i, z.eriOK i = true := by decide +kernel

def envelope : Envelope := z.envelope

theorem valid_of_checks (h : ∀ i, atomicCheck i = true) : z.Valid :=
  ⟨atomic_sound h, overlap_and_one, two_electron⟩
end Shared


namespace Shared

set_option maxHeartbeats 120000000 in
private theorem first : ∀ i : Fin 12, atomicCheck (i.castLE (by decide)) = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem middle : ∀ i : Fin 10, atomicCheck (Fin.ofNat 31 (12+i.val)) = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem last : ∀ i : Fin 9, atomicCheck (Fin.ofNat 31 (22+i.val)) = true := by
  decide +kernel

theorem all_checks : ∀ i, atomicCheck i = true := by
  intro i
  by_cases h : i.val < 12
  · exact first ⟨i.val,h⟩
  by_cases g : i.val < 22
  · let j : Fin 10 := ⟨i.val - 12, by omega⟩
    have he : Fin.ofNat 31 (12+j.val) = i := by
      ext
      change (12+(i.val-12))%31 = i.val
      rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt i.isLt]
    exact he ▸ middle j
  · let j : Fin 9 := ⟨i.val - 22, by omega⟩
    have he : Fin.ofNat 31 (22+j.val) = i := by
      ext
      change (22+(i.val-22))%31 = i.val
      rw [Nat.add_sub_of_le (by omega),Nat.mod_eq_of_lt i.isLt]
    exact he ▸ last j

theorem valid : z.Valid := valid_of_checks all_checks
theorem envelope_valid : envelope.Valid := z.envelope_sound valid

/-- Identical amplitude and matrix entries use one of 23 shared rows. -/
def bank : Fin 23 → Model :=
  ![unpack 39279145022753842617199299925161617751532260479270789181652447823281291008541124511399271151088557300568723320603992342785643831233274270117264640390250140305967620166549703327816147767458577988695847568999220407075468667740942804390411670690873110737282229759210103812825928279247176994780739184066506734345343466906439094460858282010170715678306958315565736768664974790081631095315718764548740929687705503036521582408910715906362191718567763519166634795979064939075891755984413194945074543434411015139657720572570724712480678334035928897426559340338117 50000000000,
    unpack 39279145022753842034642659219528835157899468537155939982854417848296244032784513192617507684966333074196025795595569173794273657399909499137027437050259785569646756192837382853868621290532985933733898943879347679510118437433668637766841584868156522770137402856405233255490314613162026834411809266022955540388364614587762590316887836134066424272077486616522704839977995331422618213356656621095431204125619454833505492164405011380176952459740787787185154467593118150049062135980968139178283031639013203287952171499791063677924602884585676606598829729249750 50000000000,
    unpack 39279145022753842759752551160037054743950981595820994401574286035147590679913509413004523955155436548534873488560583530874139855321286693749341647356521888868133296554374341995191973255489725374554964463433013625456498374424416651083891194791063680232981006494765257059860735602227922891857227735967737662660208894968774158930589979601324612750508026940257546349444683700678157187038479083106485981218742907536524582133370055625780009145830058978557407314669891308430241391177400698032446926104327576997298030241847338021213945704088304356494056614196521 100000000000,
    unpack 39279145022753842673022971107448776600899158524091101920804967218570527048181053827286884579022139541283868933984965502604693634668108087432043074450493218300873451374710798665352351840751094155304393046493929688281780369601964246206594230281141270963961848253639160758455688052669289993826631148934921715982138574796625873629080694912451394157985781511959923918619847666143506274841333157308013138011152478573890137146220151940520321628810906400300994286287464575073999535862253438721539211008688354348078608372237486548046621547273905765688189810705136 50000000000,
    unpack 39279145022753842201698568424445929883052866609132808188844910060460451457208335408422994413432292986702163286797205893102181368165882938188564661269650204945423941632443546045990523277585994216163705866739857817463235252050251043352333586167104398505334275956096332766946177979794511859335128529511868695914127210658084631480559140689667678725801265450988881257648869349140599687277084823217430919413085562842842401334871633201584470752010176550411654709297040906935642348207124722531591792650883632241152076686412388975824425094671300856740864342487609 50000000000,
    unpack 39279145022753842013805629917158213529176339304471511948544207225735420586501106737555813184460000436349232186554397345337674019033906587330179973402793159983979104409271308974660279412093460237606441442826212266349185596865102573102506918849227141671064684813832497662777441131925277655236244864195840946537777661805949078987309453461131382457740129334178640992113832224844561445489950450524472610235198302427361426392911307235600198688530886008427423003830766026653582182601418645828475612498522090040293546877080766445547093406002126443809875434697623 50000000000,
    unpack 39279145022753843279440573575123722484311223685341945123361015064205563967118266868455873972022181970173914421286631493598824109414751104145866827541827870784060621233413610087599608482972519579244040698067789829871452361319138054118663079651032376332768328296995625413013935966031223258832899325892794414931609334702898139679295155019608104385839020495725565639095912095410193927039498234031780459414746006834902600389768289848868847795748797382352918108295581232254871766933460945741166723429258468587045301804858931733342781819115812017148992693862492 50000000000,
    unpack 39279145022753870092649108645633302416787483179693406122225997754720797560283125162701830393950573525076652161579364787119160973212777157268429227524594544005422061972402218958692878700935936170265900568714059052026655016903190498685913695356759705935443264323809294207503902403285985676315889427754196025034758553060502797796340929546126309161433659035137568370910933650474163928814150897824995279517124377335673530562448740370772228533096255376744367412792711457357143679711473463290046763974609280578585321721444606007521596586082614099239822189296509 1040000000000,
    unpack 39279145022753842015988631680351632903013600327870636992486026954256223555941191418075513806188531758534831492891717636175929213819849079239013548747485137856569863521743065439632911346037368479255194847046086551439301734725997765040583899432109392564052820828736070973884932945690053593490166492774627391263339194374155157914846005490195862948729238444407204764527797801408109968625345119679192983178812955237837957352531121314664690656151024126820666324920939371261902448072711167467664507563581971229663978169544651493269621787405195292755227586078785 50000000000,
    unpack 39279145022753842761282939756958178149119958598323845773628661110837426726049592177006917412698690014108955268604334029560499319677059285730887943571049698677054355188202357697429599718025499337715549225903211273207472515971377980493895305873579330570724266085190780391847823710809423024425070540442954390449515483197141620562093179078185287277034595667991504883232389013794216510745208154812215936641247551620274743177495218265722526928015244072474545452733056741598800511646738534247184661101359258822757684573892644995449450195215694489018353707065506 100000000000,
    unpack 39279145022753842026709019722348250191780243463170171855251897351616488147607341472985322203622445506626072397602219337876929462503753133572421219243065054001983192639288443684073653985572957814501978270391492295362825100858384904187735546064743929629552699883418616832148994772095745930706092550971020074768679982085420599246037371835060567014230205866659677862211491966955238539176063899914755277575400060833823350316446663191122577935786686299981690514469022007054599517107492367695038627462573505117253578615147379055254272289915113542604833642635854 50000000000,
    unpack 39279145022753842023178553395197613929930383758370830368048394370547569562743116209222456608408662455536514300174101247398286569022289224390384866341772249767029393656864112837382107086943355873506667611576053988313229607829838516687072229911901594775562217479039856907302892080475716763008983902892862868919089235289884085821610418461487970901437547767811132211581334354667619965308419984898274128434474516493099661277096820272587455453077477796308214439441694875450665864407700660049681091825596518106287810108756718752209683858246544446561715848121573 50000000000,
    unpack 39279145022753842114968988371857651740001043537402915708075591243883387825475879822705355037298995979451158732221587864832735147512704331871266088363621534378164096452780002716150901862847362996913134449800773880288517247227798638475036621657181989236315117714970236465541130430235878961304531942479052749236056890485936346179049856000794460133279020022691258826824033314605948775079938897418958076205495133880207956347721729516324783234991023972155241680914614173579400492891977463220684077555244409591932654816802537502657100937856902265934997538996224 0,
    unpack 39279145022753934082373901950194923035421362195560477702078610402813069320113575901074083812535381125888498465336846930529860478100868366951873878240173287353333414763404223027365756762510730172895847819871971809166653092130570097913853033929040634882906194087087825437807547064651588817631221612191513101119505946106515365398408159331410730732526001728900010148668989312416124492303489472003759429180553517537701719806872601350422457182007058619100405541674140024608138251194164847387509705230743816248563254028932538933631994503158141929343721917489313 1040000000000,
    unpack 39279145022753842203228957021367053288221843611635659560899285136150287503344418172425387870975546452276245066840956391788540832521655530170110957484178014754345000266271561748228149740121768179324290629210055465214209393597212372762337697249620048843077535546521856098933266088376011991902971333987085423703433798886452093112062340166528353252327834178722839791436574662256659010983813894923160874835590206926592562378996795841526988534195361644328792847360206340104201468676462558746329527647915314066611731018457695950059929585798690989265161435356594 50000000000,
    unpack 39279145022753842113438599774936528334832066534900064336021216168193551779339797058702961579755742513877076952177837366146375683156931739889719792149093724569243037818951987013913275400311589033752549687330576232537543105680837309065032510574666338898571858124544713133554042321654378828736689138003836021446750302257568884547546656523933785606752451294957300293036328001489889451373209825713228120782990489796457795303596566876382265452805838878238103542851448740410841372422639627005946342558212727766473000484757230528421596446729512133410700446127239 100000000000,
    unpack 39279145022753874737499301643082944463406505833433657230719734335289551376641845849925729480593665540343501434913685069172686745629800982304527101768364322665644060976682951076889968442974618058925748965911669900338627128843442101329285069030475311727503338391039407771749520745120919840845750578168302411722793368173506421648856222523211700065992147025591177278182132829260073745855843063057408430656547786504495869200533506234531862964633409933611850921484850960535480317373581597259206122019923382223827107713028933529443839819902763751676727375567121 1040000000000,
    unpack 39279145022753874728218197581945142609274682078047672659855530586061679876040533547050379025764526243869589245829537433614954852038123199466718106404568764735617457553181437525376086173328896240347271037828250494231854437100507172187592694657102634625916289028577604734669590026199385707696846843616996184979079521443833996081115356879697727186341317287108168422199437429068624020943001096014971727909017500974566569272845129206006857925590238061128154214423601030545404311271606639769793077271566578231533177614458473651451449174966700440584965645820106 1040000000000,
    unpack 39279145022753842213949345063363670576988486746935194423665155533510552095010568227335196268409460200367485971551458093489541081205559584503518627979757930899758329383816939992668892379657357514571074052555461209137732759729599511909489343882254585908577414601204401957197327914781704329118897392183478107208774586597717534443253706511393057317828801600975312889120268827803787581534532675158723169232177312522577955342912337717984875813831023817489817036908288975896898537711243758973703647546906847954201331464060423512044580088308609239114767491913663 50000000000,
    unpack 39279145022753842206759423348517689550071703316435001048102788117219206088208643436188253466189329503365803164269074482267183726003119439352147310385470818989298799248695892594919696638751370120319601288025493772263804886625758760263001013402462383697068017950900616023779368779996041159600079982065242629553024545681988606536489293540100949365120492277571385442066732274544277584851457809939642023976515751267316251418346638760062111016904570148002268922387533471708135121376254266391687063284892301077577499524848356253104518017467260085308279229870875 50000000000,
    unpack 39279145022753872880026613218346851060507005755062390286240692772606489519666762097368554772080120483672209486088880116362434587823913911670794048925543699199215076755326815938489230625524244843747723157466800203144237442339197524547866448032580811997067818642609606427097481526008289943731262463876491522628268996228208431245159209445116713852012954426518211846530378099843978657434391169054354153167383748364009305031482442066552969559545350955221178781572839035917285106936119284090310454545432387833075873613900647329099685312402762576418118775566870 1040000000000,
    unpack 39279145022753814368176037378386173748182216824386190177024598086586020197817550813266332309598098045409763076325294271032274958260302831349556490158388803155125012288871890810103775357201012473770085164915788285768642746907535550592128646468317168123099425798523872275054767942132766006493488272578450263028166461720709273957617567440818063352664428716944619215932561080607281783529422149625752128407694997134411737039971403602588340787210889069145567593106281669361750788778287452030230470630142590287733850097039794510928210263142172618399165293477613 1040000000000,
    unpack 39279145022753879445017903714182859097095466998446271179204323287718001872249234573828944252123612774643884020847458147007773825561064968675436333972115162233209191030368327779742329725224544297987515425783279441619966326283171442229396667367850916009807975528910044827486507622351761685244122567843831021373927509391588123825934419863711176036225072699164008795797939906097973113988265979960021455290334046106616722502859444419716872481191889694846250356512318639880912475685171497085305552016672705018416613836811203520239930064375265806335180048845433 1040000000000]
def aIndex : Idx → Idx → Fin 23 :=
    ![![7,8,3,9,10,10,9,3,11,12],
      ![8,13,4,14,15,15,14,4,12,11],
      ![3,4,16,6,5,1,0,12,4,3],
      ![9,14,6,17,18,19,12,0,14,9],
      ![10,15,5,18,20,12,19,1,15,10],
      ![10,15,1,19,12,20,18,5,15,10],
      ![9,14,0,12,19,18,17,6,14,9],
      ![3,4,12,0,1,5,6,16,4,3],
      ![11,12,4,14,15,15,14,4,21,8],
      ![12,11,3,9,10,10,9,3,8,22]]

def compressed : Envelope :=
  let b : Idx → Fin 23 := ![0,1,2,3,4,4,3,2,5,6]
  ⟨fun i => bank (b i),fun i j => bank (aIndex i j)⟩

def same (a b : Model) := decide (a.error = b.error ∧ ∀ i, a.coeff i = b.coeff i)

private theorem same_eq {a b : Model} (h : same a b = true) : a = b := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  cases a
  cases b
  exact congr (congrArg Model.mk (funext h₂)) h₁

set_option maxHeartbeats 12000000 in
private theorem compress_check : (∀ i, same (compressed.b i) (envelope.b i) = true) ∧
    (∀ i j, same (compressed.a i j) (envelope.a i j) = true) := by decide +kernel

theorem compress_eq : compressed = envelope := by
  have hb : compressed.b = envelope.b := funext fun i => same_eq (compress_check.1 i)
  have ha : compressed.a = envelope.a := funext fun i => funext fun j => same_eq (compress_check.2 i j)
  exact congr (congrArg Envelope.mk hb) ha

def memo {α : Type} (f : Fin 23 → α) (k : Fin 23) :=
  match k.val with
  | 0 => f 0
  | n+1 => f (Fin.ofNat 23 (n+1))

def cacheR (K : IMat) (l u : ℤ) (m : ℕ) : GMat :=
  let p := fun i j => memo (fun k => Fast.amplified l u m (bank k)) (aIndex i j)
  fun i j =>
    let d := (Fast.row K p m i j).bounds 0
    let a := if i = j then (scale:ℤ) else 0
    ⟨a-d.hi,a-d.lo⟩

private theorem memo_eq {α : Type} (f : Fin 23 → α) (k : Fin 23) : memo f k = f k := by
  have hk : Fin.ofNat 23 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  suffices memo f k = f (Fin.ofNat 23 k.val) by simpa only [hk] using this
  unfold memo
  cases k.val <;> rfl

theorem cacheR_eq (K : IMat) (l u : ℤ) (m : ℕ) :
    cacheR K l u m = Fast.residualGrid K compressed l u m := by
  simp only [cacheR, memo_eq]
  rfl

def check (c : BoxCert) : Bool :=
  Fast.verify c (fun i => (Fast.amplified c.l c.u c.m (compressed.b i)).bounds 0)
    (cacheR c.K c.l c.u c.m)

theorem check_eq (c : BoxCert) : check c = c.check envelope := by
  rw [check,cacheR_eq,compress_eq]
  rfl


/-- For each rational interval, enclose m times the coordinate from
right to left. Supply K and L as signed grid integers. A typical K is
the inverse of the average of the two endpoint A matrices. L approximates
the Cholesky factor of 1.37² I − (K C)(K C)ᵀ at the midpoint. Only the
residual bounds in the checker matter. WP-4 can apply
`Shared.patch c (by decide +kernel)` without expanding the AO integrals. -/
theorem patch (c : BoxCert) (hc : check c = true) :
    ∀ r ∈ Icc (c.rL:ℝ) c.rR, Patch r :=
  patch_of_box_cert envelope_valid c ((check_eq c).symm.trans hc)

end Shared
end W4_CoupledCluster.CCH4PolyEnvelope
