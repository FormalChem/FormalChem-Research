import OrderedGapBridge
import FiniteArithmetic

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite
open Finset MvPolynomial
open AllNCubic

private theorem guard_succ (w k : ℕ) :
    guard w (k+1) = 2^w + 2^(w+1)*guard w k := by
  let b := 2^(w+1)
  have hb : 1 < b := Nat.one_lt_two_pow (by omega)
  have geom (i : ℕ) : (b^i-1)/(b-1) = ∑ j ∈ range i, b^j := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    simpa [mul_comm] using (geom_sum_mul_of_one_le hb.le i).symm
  simp only [guard, pow_mul]
  change _ / (b-1) * _ = _ + b * (_ / (b-1) * _)
  rw [geom,geom,geom_sum_succ]
  ring

private theorem guard_lt (w k : ℕ) : guard w k < 2^((w+1)*k) := by
  induction k with
  | zero => simp [guard]
  | succ k ih =>
    rw [guard_succ,Nat.mul_succ,pow_add 2 ((w+1)*k) (w+1)]
    have h0 : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide +kernel) (by omega)
    nlinarith [Nat.mul_le_mul_left (2^(w+1)) (Nat.succ_le_of_lt ih)]

private theorem guard_append (w k j : ℕ) :
    guard w (k+j) = 2^((w+1)*k)*guard w j+guard w k := by
  induction k with
  | zero => simp [guard]
  | succ k ih =>
    rw [Nat.succ_add,guard_succ,ih,guard_succ,Nat.mul_succ,pow_add]; ring

theorem signedDigits_append (w k j : ℕ) (a b : ℤ) (ha : signedDigits w k a = true)
    (hb : signedDigits w j b = true) (hlo : a < (2:ℤ)^((w+1)*k)) :
    signedDigits w (k+j) (a+2^((w+1)*k)*b) = true := by
  simp only [signedDigits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ha hb ⊢
  have ha0 : 0 ≤ a := of_decide_eq_true (show decide (0 ≤ a) = true by simpa using ha.1)
  have hb0 : 0 ≤ b := of_decide_eq_true (show decide (0 ≤ b) = true by simpa using hb.1)
  constructor
  · positivity
  · let e := (w+1)*k
    have hid : (a+2^e*b).toNat = 2^e*b.toNat+a.toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (by positivity)]
      push_cast
      rw [Int.toNat_of_nonneg ha0,Int.toNat_of_nonneg hb0]; ring
    have hal : a.toNat < 2^e := by
      have ht : (a.toNat:ℤ) < ((2^e:ℕ):ℤ) := by
        rw [Int.toNat_of_nonneg ha0]; exact_mod_cast hlo
      exact_mod_cast ht
    rw [hid,guard_append]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ hal,
      Nat.testBit_two_pow_mul_add _ (guard_lt w k),Nat.zero_testBit]
    by_cases hi : i < e
    · simpa [e,hi,Nat.testBit_and] using congrArg (fun z : ℕ => z.testBit i) ha.2
    · simpa [e,hi,Nat.testBit_and] using congrArg (fun z : ℕ => z.testBit (i-e)) hb.2

private def horner (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + b * horner b l

private theorem horner_nonneg (w : ℕ) (l : List ℤ)
    (hbound : ∀ a ∈ l, |a| < (2:ℤ)^w)
    (h : signedDigits w l.length (horner (2^(w+1)) l) = true) :
    ∀ a ∈ l, 0 ≤ a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let b := 2^(w+1)
    let t := horner (b:ℕ) l
    let x := a + (b:ℤ)*t
    have hb : 0 < b := by dsimp [b]; positivity
    have ha := abs_lt.mp (hbound a (by simp))
    have hh : 0 ≤ x ∧ x.toNat &&& guard w (l.length+1) = 0 := by
      change (decide (0 ≤ x) && (x.toNat &&& guard w (l.length+1) == 0)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨of_decide_eq_true h.1,h.2⟩
    have hx : (x.toNat:ℤ) = x := Int.toNat_of_nonneg hh.1
    have low : ¬ x.toNat.testBit w := by
      have hbit := congrArg (fun z : ℕ => z.testBit w) hh.2
      have hg : (guard w (l.length+1)).testBit w = true := by
        rw [guard_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right (by decide +kernel : 1 < 2) (by omega : w < w+1))]
        simp
      simpa [Nat.testBit_and,hg] using hbit
    have hm : (x.toNat % b : ℕ) = (a % (b:ℤ)).toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mod,hx,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hb.ne'))]
      simp [x]
    have hsmall : x.toNat % b < 2^w := by
      by_contra! hf
      have hmax := Nat.mod_lt x.toNat hb
      have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hf hmax
      simp [b,Nat.testBit_mod_two_pow,low] at bit
    have hbase : (b:ℤ) = 2^w + 2^w := by simp [b,pow_succ]; ring
    have han : 0 ≤ a := by
      by_contra! hn
      have hc : a % (b:ℤ) = a+b := by
        rw [← Int.add_emod_right a (b:ℤ), Int.emod_eq_of_lt] <;> omega
      rw [hm,hc] at hsmall
      have he : ((2^w:ℕ):ℤ) = 2^w := by push_cast; rfl
      omega
    have hlt : a < b := by omega
    have ht : 0 ≤ t := by
      by_contra! hn
      have : (b:ℤ)*t ≤ (b:ℤ)*(-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      dsimp [x] at hh
      linarith
    have hdiv : x.toNat / b = t.toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_div,hx,Int.toNat_of_nonneg ht]
      rw [show x = a+(b:ℤ)*t by rfl, Int.add_mul_ediv_left a t (by exact_mod_cast hb.ne'),Int.ediv_eq_zero_of_lt han hlt,zero_add]
    have htmask : t.toNat &&& guard w l.length = 0 := by
      have hgdiv : guard w (l.length+1) / b = guard w l.length := by
        rw [guard_succ, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt]
        · simp
        · dsimp [b]; exact Nat.pow_lt_pow_right (by decide +kernel) (by omega)
      have hshift := congrArg (fun z : ℕ => z >>> (w+1)) hh.2
      rw [Nat.shiftRight_and_distrib] at hshift
      simp only [Nat.shiftRight_eq_div_pow,Nat.zero_div] at hshift
      change x.toNat / b &&& guard w (l.length+1) / b = 0 at hshift
      rwa [hdiv,hgdiv] at hshift
    have htail := ih (fun z hz => hbound z (by simp [hz])) (by
      simpa [signedDigits,decide_eq_true_eq,t,b] using And.intro ht htmask)
    simpa [han] using And.intro han htail

private def digitIndex (r : ℕ) (e : Fin 3 →₀ ℕ) := e 1 + r * e 2

private noncomputable def exps (d r i : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d-i%r-i/r,i%r,i/r]

private theorem total_of_mem {p : CubicPoly} {d : ℕ} (hp : p.IsHomogeneous d)
    {e : Fin 3 →₀ ℕ} (he : e ∈ p.support) : e 0 + e 1 + e 2 = d := by
  have hh : e.degree = d := by
    by_contra h; exact (mem_support_iff.mp he) (hp.coeff_eq_zero h)
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hh

private theorem unpack {e : Fin 3 →₀ ℕ} {d r : ℕ} (ht : e 0 + e 1 + e 2 = d) (hr : d < r) :
    exps d r (digitIndex r e) = e := by
  have h1 : e 1 < r := by omega
  have h2 : 0 < r := by omega
  ext i
  fin_cases i <;> simp [exps,digitIndex,Nat.add_mul_div_left _ _ h2,Nat.div_eq_of_lt h1,
    Nat.mod_eq_of_lt h1]
  omega

private noncomputable def digit (p : CubicPoly) (d r i : ℕ) : ℤ :=
  if i%r+i/r ≤ d then p.coeff (exps d r i) else 0

private theorem digit_at {p : CubicPoly} {d r : ℕ} (hp : p.IsHomogeneous d) (hr : d < r)
    {e : Fin 3 →₀ ℕ} (he : e ∈ p.support) : digit p d r (digitIndex r e) = p.coeff e := by
  have h := total_of_mem hp he
  have h1 : e 1 < r := by omega
  rw [digit,unpack h hr,ite_eq_left_iff]
  intro hn
  exfalso; apply hn
  simp [digitIndex,Nat.add_mul_div_left _ _ (by omega : 0 < r),
    Nat.mod_eq_of_lt h1,Nat.div_eq_of_lt h1]
  omega

private theorem horner_range (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    horner b ((List.range n).map f) = ∑ i ∈ range n, f i * b^i := by
  induction n generalizing f with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, horner, ih, sum_range_succ']
    simp [mul_sum,pow_succ]
    ring_nf

private theorem packed_value (p : CubicPoly) {d r slots : ℕ} (hp : p.IsHomogeneous d)
    (hr : d < r) (hs : d*r+d < slots) (b : ℤ) :
    eval ![1,b,b^r] p = horner b ((List.range slots).map (digit p d r)) := by
  classical
  rw [horner_range,eval_eq']
  let idx := digitIndex r
  have hinj : Set.InjOn idx (p.support : Set (Fin 3 →₀ ℕ)) := by
    intro e he f hf h
    exact (unpack (total_of_mem hp he) hr).symm.trans ((congrArg (exps d r) h).trans
      (unpack (total_of_mem hp hf) hr))
  have hsub : p.support.image idx ⊆ range slots := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have h := total_of_mem hp he
    have hmul := Nat.mul_le_mul_left r (show e 2 ≤ d by omega)
    apply mem_range.mpr
    dsimp [idx,digitIndex]; nlinarith
  rw [← Finset.sum_subset hsub (f := fun i => digit p d r i*b^i) (by
    intro i _ hi
    suffices h : digit p d r i = 0 by simp [h]
    unfold digit
    split <;> rename_i hc
    · by_contra hn
      apply hi
      refine mem_image.mpr ⟨_,mem_support_iff.mpr hn,?_⟩
      simp [idx,digitIndex,exps,Nat.mod_add_div]
    · rfl), Finset.sum_image hinj]
  apply sum_congr rfl
  intro e he
  rw [digit_at hp hr he]
  simp [idx,digitIndex,Fin.prod_univ_three,pow_add,pow_mul]

/-- A signed packed evaluation with clear guard bits certifies each coefficient,
including the homogeneous terms supported on the face where the center is zero. -/
theorem homogeneous_packed_nonneg (p : CubicPoly) (d r w slots : ℕ)
    (hp : p.IsHomogeneous d) (hr : d < r) (hs : d*r+d < slots)
    (hb : ∀ e, |p.coeff e| < (2:ℤ)^w)
    (hc : signedDigits w slots (eval ![1,2^(w+1),(2^(w+1):ℤ)^r] p) = true) :
    ∀ e ∈ p.support, 0 ≤ p.coeff e := by
  classical
  rw [packed_value p hp hr hs] at hc
  let l := (List.range slots).map (digit p d r)
  have hf := horner_nonneg w l (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    unfold digit; split
    · apply hb
    · simp) (by simpa [l] using hc)
  intro e he
  rw [← digit_at hp hr he]
  apply hf
  apply List.mem_map.mpr
  refine ⟨digitIndex r e, List.mem_range.mpr ?_, rfl⟩
  have h := total_of_mem hp he
  have hm := Nat.mul_le_mul_left r (show e 2 ≤ d by omega)
  dsimp [digitIndex]; nlinarith

end RefinedBMV.AllNCubicFinite
