import Stage8Universal.D512.Analytic.AxisConversion
import Stage8Universal.D512.Analytic.BasisBound

namespace Stage8Universal.D512.Basis.AxisCheck
open Stage8Universal.Core Contraction
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def signed (z : Bool × Nat) : Int :=
  if z.1 then -(z.2 : Int) else (z.2 : Int)

private theorem limbParts_signed (r : Row) (idx : Nat) :
    signed (limbParts (rowLimb r idx)) = rowVal r idx := by
  unfold signed limbParts rowVal rowLimb offset
  set l := Nat.land (Nat.shiftRight r.1 (144*(idx+1))) (2^144-1) with hl
  by_cases h : 2^61 ≤ l
  · have hc : ((l - 2^61 : Nat) : Int) = (l : Int) - (2^61 : Int) := by
      exact Nat.cast_sub h
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    rw [hc]
    push_cast
    ring
  · have hlt : l < 2^61 := Nat.lt_of_not_ge h
    have hc : ((2^61 - l : Nat) : Int) = (2^61 : Int) - (l : Int) := by
      exact Nat.cast_sub (le_of_lt hlt)
    simp only [h, ↓reduceIte]
    rw [hc]
    push_cast
    ring

def closeOK (r : Row) (idx : Nat) (z : Bool × Nat) : Bool :=
  let l := rowLimb r idx
  let a := limbParts l
  decide (z.2 ≤ 2^60) &&
    (if a.1 == z.1 then
      decide ((if a.2 ≤ z.2 then z.2 - a.2 else a.2 - z.2) ≤ 1)
    else decide (a.2 + z.2 ≤ 1))

private theorem closeOK_props {r : Row} {idx : Nat} {z : Bool × Nat}
    (h : closeOK r idx z = true) :
    z.2 ≤ 2^60 ∧ |rowVal r idx - signed z| ≤ 1 ∧ |rowVal r idx| ≤ 2^60 + 1 := by
  unfold closeOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hz, hc⟩ := h
  rw [decide_eq_true_eq] at hz
  let a := limbParts (rowLimb r idx)
  have ha : signed a = rowVal r idx := limbParts_signed r idx
  have hclose : |rowVal r idx - signed z| ≤ 1 := by
    by_cases hs : a.1 = z.1
    · have hb : (a.1 == z.1) = true := beq_iff_eq.mpr hs
      rw [hb] at hc
      have hc' : (if a.2 ≤ z.2 then z.2 - a.2 else a.2 - z.2) ≤ 1 := by
        have hp : decide ((if a.2 ≤ z.2 then z.2 - a.2 else a.2 - z.2) ≤ 1) = true := by
          simpa only [ite_true] using hc
        exact of_decide_eq_true hp
      rw [← ha]
      unfold signed
      rw [hs]
      cases z.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]
        by_cases hle : a.2 ≤ z.2
        · rw [ite_eq_left hle] at hc'; constructor <;> omega
        · rw [ite_eq_right hle] at hc'; constructor <;> omega
      | true =>
        simp only [↓reduceIte]
        rw [abs_le]
        by_cases hle : a.2 ≤ z.2
        · rw [ite_eq_left hle] at hc'; constructor <;> omega
        · rw [ite_eq_right hle] at hc'; constructor <;> omega
    · have hb : (a.1 == z.1) = false := beq_false_of_ne hs
      rw [hb] at hc
      have hc' : a.2 + z.2 ≤ 1 := by
        have hp : decide (a.2 + z.2 ≤ 1) = true := by
          simpa only [Bool.false_eq_true, ↓reduceIte] using hc
        exact of_decide_eq_true hp
      rw [← ha]
      unfold signed
      cases ha1 : a.1 <;> cases z1 : z.1 <;> simp_all <;>
        (rw [abs_le]; constructor <;> omega)
  have hsz : |signed z| = z.2 := by
    unfold signed
    cases z.1 <;> simp [abs_of_nonneg]
  have hb : |rowVal r idx| ≤ 2^60 + 1 := by
    have ht := abs_add_le (rowVal r idx - signed z) (signed z)
    have : rowVal r idx = (rowVal r idx - signed z) + signed z := by ring
    rw [this]
    rw [hsz] at ht
    omega
  exact ⟨hz, hclose, hb⟩

private theorem idx_p0 (rev : Bool) (n p : Nat) :
    (if rev then n - 1 - (p + 0) else p + 0) = (if rev then n - 1 - p else p) := by
  cases rev <;> simp

private theorem idx_shift (rev : Bool) (n p j : Nat) :
    (if rev then n - 1 - (p + (j + 1)) else p + (j + 1)) =
    (if rev then n - 1 - ((p + 1) + j) else (p + 1) + j) := by
  have h : p + (j + 1) = (p + 1) + j := by omega
  rw [h]

private theorem closeN_spec {r : Row} {rev : Bool} {n : Nat} :
    ∀ (zs : List (Bool × Nat)) (p sumL : Nat),
    closeN r rev n p sumL zs = true →
    p + zs.length = n →
    (∀ j (hj : j < zs.length),
      let idx := if rev then n - 1 - (p + j) else p + j
      (zs[j]'hj).2 ≤ 2^60 ∧ |rowVal r idx - signed (zs[j]'hj)| ≤ 1) ∧
    sumL + ((List.range zs.length).map (fun j =>
        rowLimb r (if rev then n - 1 - (p + j) else p + j))).sum =
      (r.2 >>> 61) + (n - n/2) * offset ∧
    (r.2 &&& (2^61 - 1) = 0) := by
  intro zs
  induction zs with
  | nil =>
    intro p sumL h hp
    simp only [closeN, List.length_nil, Nat.add_zero] at h hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    subst hp
    refine ⟨?_, ?_, h.2⟩
    · intro j hj; simp at hj
    · simpa using h.1
  | cons z zs ih =>
    intro p sumL h hp
    have hlen : p + 1 + zs.length = n := by simp at hp; omega
    unfold closeN at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hok, hrec⟩ := h
    have hok' : closeOK r (if rev then n - 1 - p else p) z = true := by
      unfold closeOK
      exact hok
    have hz := closeOK_props hok'
    have hi := ih (p + 1) (sumL + rowLimb r (if rev then n - 1 - p else p)) hrec hlen
    obtain ⟨hhead, hsum, hlow⟩ := hi
    have hsum' : sumL + rowLimb r (if rev then n - 1 - p else p) +
        ((List.range zs.length).map (fun j =>
          rowLimb r (if rev then n - 1 - ((p + 1) + j) else (p + 1) + j))).sum =
        (r.2 >>> 61) + (n - n/2) * offset := hsum
    refine ⟨?_, ?_, hlow⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hidx : (if rev then n - 1 - (p + 0) else p + 0) =
            (if rev then n - 1 - p else p) := idx_p0 rev n p
        rw [hidx]
        exact ⟨hz.1, hz.2.1⟩
      | succ j =>
        have hj' : j < zs.length := by simpa using hj
        have h := hhead j hj'
        have hidx : (if rev then n - 1 - (p + (j + 1)) else p + (j + 1)) =
            (if rev then n - 1 - ((p + 1) + j) else (p + 1) + j) := idx_shift rev n p j
        simp only [List.getElem_cons_succ]
        rw [hidx]
        exact h
    · have hmap : (List.range (zs.length + 1)).map (fun j =>
          rowLimb r (if rev then n - 1 - (p + j) else p + j)) =
          rowLimb r (if rev then n - 1 - (p + 0) else p + 0) ::
          (List.range zs.length).map (fun j =>
            rowLimb r (if rev then n - 1 - ((p + 1) + j) else (p + 1) + j)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j hj
        simp only [Function.comp]
        exact congrArg (rowLimb r) (idx_shift rev n p j)
      simp only [List.length_cons]
      rw [hmap, List.sum_cons]
      have hidx : (if rev then n - 1 - (p + 0) else p + 0) =
          (if rev then n - 1 - p else p) := idx_p0 rev n p
      rw [hidx]
      simpa only [Nat.add_assoc] using hsum' 

private theorem forward_digits_b (b : Nat) :
    ∀ (N r : Nat),
      r = r % b + b * (∑ i ∈ Finset.range N, ((r / b^(i+1)) % b) * b^i)
          + (r / b^(N+1)) * b^(N+1) := by
  intro N
  induction N with
  | zero =>
    intro r
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have h := Nat.div_add_mod r b
    have hb : b^(0+1) = b := by simp
    rw [hb]
    simpa only [Nat.mul_comm, Nat.add_comm] using h.symm
  | succ N ih =>
    intro r
    have h := ih r
    let q := r / b^(N+1)
    have hq : q = q % b + b * (q / b) := by
      have h2 := Nat.div_add_mod q b
      omega
    have hqd : q / b = r / b^(N+2) := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul]
      congr 1
    have hqmul : q * b^(N+1) = (q % b) * b^(N+1) + (r / b^(N+2)) * b^(N+2) := by
      conv_lhs => rw [hq]
      rw [add_mul, hqd]
      congr 1
      have hpow : b * b^(N+1) = b^(N+2) := by
        have hN2 : N + 2 = N + 1 + 1 := by omega
        rw [hN2]
        exact (pow_succ' b (N+1)).symm
      calc b * (r / b^(N+2)) * b^(N+1)
          = (r / b^(N+2)) * (b * b^(N+1)) := by ring
        _ = (r / b^(N+2)) * b^(N+2) := by rw [hpow]
    have hq4 : r / b^(N+1) * b^(N+1) = q * b^(N+1) := rfl
    rw [hq4, hqmul] at h
    have hsum : ∑ i ∈ Finset.range (N+1), ((r / b^(i+1)) % b) * b^i =
        (∑ i ∈ Finset.range N, ((r / b^(i+1)) % b) * b^i) +
          ((r / b^(N+1)) % b) * b^N := by
      rw [Finset.sum_range_succ]
    rw [hsum]
    have hmul : b * (((r / b^(N+1)) % b) * b^N) = ((r / b^(N+1)) % b) * b^(N+1) := by
      calc b * (((r / b^(N+1)) % b) * b^N)
          = ((r / b^(N+1)) % b) * (b * b^N) := by ring
        _ = ((r / b^(N+1)) % b) * b^(N+1) := by rw [pow_succ']
    have hq' : q % b = (r / b^(N+1)) % b := rfl
    rw [hq'] at h
    have h' : r = r % b + (b * (∑ i ∈ Finset.range N, ((r / b^(i+1)) % b) * b^i) +
        ((r / b^(N+1)) % b) * b^(N+1)) + (r / b^(N+2)) * b^(N+2) := by
      omega
    conv_lhs => rw [h']
    rw [mul_add, hmul]

private theorem forward_digits (w : Nat) :
    ∀ (N r : Nat),
      r = r % (2^w) + (2^w) * forward w N (fun k => (r / (2^w)^(k+1)) % (2^w))
          + (r / (2^w)^(N+1)) * (2^w)^(N+1) := by
  intro N r
  have h := forward_digits_b (2^w) N r
  simpa only [forward, Finset.mul_sum] using h

private theorem rowLimb_eq_mod (r : Row) (k : Nat) :
    rowLimb r k = (r.1 / 2^(144*(k+1))) % 2^144 := by
  unfold rowLimb
  have hs : Nat.shiftRight r.1 (144 * (k + 1)) = r.1 >>> (144 * (k + 1)) := rfl
  rw [hs, Nat.shiftRight_eq_div_pow, Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod]

private theorem foldr_encode_eq (n : Nat) (f : Nat → Int) :
    (vec n f).foldr (fun (z : Int) (w : Nat) => (z + (offset : Int)).toNat + (w <<< 144)) 0 =
      forward 144 n (fun i => (f i + (offset : Int)).toNat) := by
  induction n generalizing f with
  | zero => simp [vec, forward]
  | succ n ih =>
    have hv : vec (n+1) f = f 0 :: vec n (fun i => f (i+1)) := by
      simp [vec, List.range_succ_eq_map, Function.comp_def]
    rw [hv]
    change (f 0 + (offset : Int)).toNat +
        ((vec n (fun i => f (i+1))).foldr (fun (z : Int) (w : Nat) =>
          (z + (offset : Int)).toNat + (w <<< 144)) 0 <<< 144) = _
    rw [ih (fun i => f (i+1)), Nat.shiftLeft_eq]
    unfold forward
    rw [Finset.sum_range_succ']
    simp only [Nat.pow_zero, mul_one]
    rw [add_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← pow_succ]

private theorem vec_sum (n : Nat) (f : Nat → Int) :
    (vec n f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [vec, ← List.sum_toFinset f List.nodup_range, List.toFinset_range]

private theorem rowVal_add_offset (r : Row) (k : Nat) :
    ((rowVal r k : Int) + (offset : Int)).toNat = rowLimb r k := by
  unfold rowVal rowLimb offset
  have h : 0 ≤ ((Nat.land (Nat.shiftRight r.1 (144*(k+1))) (2^144-1) : Nat) : Int) := by positivity
  omega

private theorem row_encode {r : Row} {n index : Nat} {rev : Bool} {zs : List (Bool × Nat)}
    (hlen : zs.length = n) (heven : n - n/2 = n/2)
    (hhead : r.1 &&& (2^144 - 1) = index + 1)
    (htop : r.1 >>> (144*(n+1)) = 0)
    (hclose : closeN r rev n 0 0 zs = true) :
    r = encode index (vec n (fun k => rowVal r k)) := by
  have hs := closeN_spec zs 0 0 hclose (by omega)
  obtain ⟨hpoint, hsum, hlow⟩ := hs
  have hfirst : r.1 = index + 1 + 2^144 *
      forward 144 n (fun k => rowLimb r k) := by
    have hd := forward_digits 144 n r.1
    let b := 2^144
    have hmod : r.1 % b = index + 1 := by
      rw [Nat.and_two_pow_sub_one_eq_mod] at hhead
      exact hhead
    have hdiv : r.1 / b^(n+1) = 0 := by
      have := htop
      rw [Nat.shiftRight_eq_div_pow] at this
      rw [show 2^(144*(n+1)) = (2^144)^(n+1) by rw [← pow_mul]] at this
      exact this
    have hlimb : ∀ k, (r.1 / b^(k+1)) % b = rowLimb r k := by
      intro k
      change (r.1 / (2^144)^(k+1)) % 2^144 = rowLimb r k
      rw [← pow_mul, ← rowLimb_eq_mod r k]
    have hd' : r.1 = index + 1 + b * forward 144 n (fun k => rowLimb r k) := by
      rw [hd, hmod, hdiv]
      simp only [zero_mul, add_zero]
      have hf : forward 144 n (fun k => (r.1 / b^(k+1)) % b) =
          forward 144 n (fun k => rowLimb r k) := by
        unfold forward
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only
        rw [hlimb k]
      rw [hf]
    simpa [b] using hd'
  have hsumlimb : ((∑ k ∈ Finset.range n, rowLimb r k : Nat) : Int) =
      (∑ k ∈ Finset.range n, rowVal r k) + (n : Int) * (offset : Int) := by
    have hcast : ((∑ k ∈ Finset.range n, rowLimb r k : Nat) : Int) =
        ∑ k ∈ Finset.range n, (rowLimb r k : Int) := by
      push_cast; rfl
    rw [hcast]
    have hterm : ∀ k ∈ Finset.range n, (rowLimb r k : Int) =
        rowVal r k + (offset : Int) := by
      intro k _
      have := rowVal_add_offset r k
      have hnonneg : 0 ≤ rowVal r k + (offset : Int) := by
        unfold rowVal
        have hl : 0 ≤ ((Nat.land (Nat.shiftRight r.1 (144*(k+1))) (2^144-1) : Nat) : Int) := by
          positivity
        omega
      have hcast2 : ((((rowVal r k : Int) + (offset : Int)).toNat : Nat) : Int) =
          rowVal r k + (offset : Int) := Int.toNat_of_nonneg hnonneg
      rw [this] at hcast2
      exact hcast2
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumN : ((∑ k ∈ Finset.range n, rowLimb r k : Nat) : Int) =
      ((r.2 >>> 61 : Nat) : Int) + ((n - n/2 : Nat) : Int) * (offset : Int) := by
    have hs' := hsum
    simp only [Nat.zero_add] at hs'
    have hperm : ((List.range n).map (fun j =>
        rowLimb r (if rev then n - 1 - j else j))).sum =
        ((List.range n).map (fun j => rowLimb r j)).sum := by
      cases rev with
      | false => simp [Bool.false_eq_true]
      | true =>
        have hlist : (List.range n).map (fun j => rowLimb r (n - 1 - j)) =
            ((List.range n).map (fun j => rowLimb r j)).reverse := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
              List.length_map, List.length_range] at hi ⊢
        change (List.map (fun j => rowLimb r (n - 1 - j)) (List.range n)).sum =
          (List.map (fun j => rowLimb r j) (List.range n)).sum
        rw [hlist, List.sum_reverse]
    rw [hlen] at hs'
    rw [hperm] at hs'
    have hlist_sum : ((List.range n).map (fun j => rowLimb r j)).sum =
        ∑ k ∈ Finset.range n, rowLimb r k := by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [hlist_sum] at hs'
    exact_mod_cast hs' 
  have hmodlow : r.2 % 2^61 = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod] at hlow
    exact hlow
  have hdecomp : r.2 = (r.2 >>> 61) <<< 61 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have h := Nat.div_add_mod r.2 (2^61)
    rw [hmodlow, add_zero] at h
    exact h.symm.trans (by rw [mul_comm])
  have hsumA : ((vec n (fun k => rowVal r k)).sum : Int) =
      ∑ k ∈ Finset.range n, rowVal r k := by
    rw [vec_sum]
  have hsecond : (encode index (vec n (fun k => rowVal r k))).2 = r.2 := by
    have hEq : ((vec n (fun k => rowVal r k)).sum + ((n/2 : Nat) : Int) * (offset : Int)) =
        ((r.2 >>> 61 : Nat) : Int) := by
      have h1 := hsumlimb
      have h2 := hsumN
      rw [← hsumA] at h1
      rw [h1] at h2
      have hno : ((n : Nat) : Int) * (offset : Int) =
          ((n - n/2 : Nat) : Int) * (offset : Int) + ((n/2 : Nat) : Int) * (offset : Int) := by
        have hn : ((n : Nat) : Int) = ((n - n/2 : Nat) : Int) + ((n/2 : Nat) : Int) := by
          exact_mod_cast (by omega : n = n - n/2 + n/2)
        rw [hn, add_mul]
      rw [hno] at h2
      omega
    have hnonneg : 0 ≤ ((vec n (fun k => rowVal r k)).sum +
        ((n/2 : Nat) : Int) * (offset : Int)) := by rw [hEq]; exact Int.natCast_nonneg _
    have hto : (((vec n (fun k => rowVal r k)).sum +
        ((n/2 : Nat) : Int) * (offset : Int)).toNat) = r.2 >>> 61 := by
      have hcast : (((((vec n (fun k => rowVal r k)).sum +
          ((n/2 : Nat) : Int) * (offset : Int)).toNat) : Nat) : Int) =
          ((r.2 >>> 61 : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hnonneg, hEq]
      exact Nat.cast_injective hcast
    have hlenv : (vec n (fun k => rowVal r k)).length = n := by simp [vec]
    unfold encode
    dsimp only
    rw [hlenv, hto]
    exact hdecomp.symm
  apply Prod.ext
  · show r.1 = (encode index (vec n (fun k => rowVal r k))).1
    unfold encode
    dsimp only
    have hfold := foldr_encode_eq n (fun k => rowVal r k)
    have hfun : (fun i => (rowVal r i + (offset : Int)).toNat) = (fun k => rowLimb r k) := by
      funext k; exact rowVal_add_offset r k
    rw [hfold, hfun, Nat.shiftLeft_eq]
    simpa [mul_comm] using hfirst
  · show r.2 = (encode index (vec n (fun k => rowVal r k))).2
    exact hsecond.symm


private theorem convN_length (inv : Bool) (w : Nat × Nat) :
    ∀ (vs : PackedRows) (m : Nat), (convN inv w vs m).length = vs.length
  | [], _ => rfl
  | _ :: vs, m => by simp [convN, convN_length inv w vs (m+1)]

private theorem convN_get (inv : Bool) (w : Nat × Nat) :
    ∀ (vs : PackedRows) (m k : Nat) (hk : k < vs.length),
      (convN inv w vs m)[k]'(by rw [convN_length]; exact hk) =
        let z := dotParts (vs[k]'hk) w
        if inv && (m + k) % 2 = 1 then
          (if z.1 then (false, z.2) else (true, z.2))
        else z := by
  intro vs
  induction vs with
  | nil =>
    intro m k hk
    simp at hk
  | cons v rest ih =>
    intro m k hk
    cases k with
    | zero =>
      simp only [convN, List.getElem_cons_zero, Nat.add_zero]
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      have h := ih (m+1) k hk'
      simp only [convN, List.getElem_cons_succ] at h ⊢
      rw [h]
      have hmod : (m + (k+1)) % 2 = ((m+1) + k) % 2 := by
        rw [show m + (k + 1) = (m + 1) + k by omega]
      simp only [hmod]

private theorem signed_flip (z : Bool × Nat) :
    signed (if z.1 then (false, z.2) else (true, z.2)) = - signed z := by
  cases z with
  | mk b n =>
    cases b <;> simp [signed]

private theorem neg_one_pow_odd (k : Nat) (h : k % 2 = 1) : (-1 : Int)^k = -1 :=
  Odd.neg_one_pow (Nat.odd_iff.mpr h)

private theorem neg_one_pow_even (k : Nat) (h : k % 2 ≠ 1) : (-1 : Int)^k = 1 := by
  have h0 : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · exact h0
    · exact absurd h1 h
  exact Even.neg_one_pow (Nat.even_iff.mpr h0)

private theorem signed_oriented (inv : Bool) (z : Bool × Nat) (k : Nat) :
    signed (if inv && k % 2 = 1 then
        (if z.1 then (false, z.2) else (true, z.2)) else z) =
      if inv then (-1 : Int)^k * signed z else signed z := by
  cases inv with
  | false => simp [signed]
  | true =>
    by_cases hpar : k % 2 = 1
    · have hneg := neg_one_pow_odd k hpar
      cases z with
      | mk b n =>
        cases b <;> simp [signed, hpar, hneg]
    · have hpos := neg_one_pow_even k hpar
      cases z with
      | mk b n =>
        cases b <;> simp [signed, hpar, hpos]

theorem column_eq {n : Nat} {f : Table} {vs : PackedRows} (inv : Bool) (p : Nat)
    (hl : vs.length = n) (ht : every (taylorOK f vs) n = true) :
    convertColumn inv vs (ws[p]?.getD (0,0)) =
      vec n (fun k => orient inv (project ws f) k p) := by
  simp only [convertColumn, convert_eq, Nat.zero_add]
  apply List.ext_getElem (by simp [vec, hl])
  intro i hi _
  simp only [List.length_mapIdx, hl] at hi
  have hh := every_of_lt ht hi
  simp only [taylorOK, Bool.and_eq_true, beq_iff_eq] at hh
  simp only [List.getElem_mapIdx, vec, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by omega)] at hh
  rw [Option.some.inj hh.2]
  rfl

def encoded (rev : Bool) (n : Nat) (a : Table) :=
  (List.range 61).map fun p => if rev then right n p a else left n p a

private theorem decode_vec_reverse {n : Nat} (r : Row) :
    (vec n (fun k => rowVal r (if true then n - 1 - k else k))).reverse =
      vec n (fun k => rowVal r k) := by
  apply List.ext_getElem
  · simp [vec]
  · intro i hi _
    simp only [List.getElem_reverse, List.length_reverse, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range, vec, ↓reduceIte] at hi ⊢
    congr 1
    omega

private theorem decode_vec_forward {n : Nat} (r : Row) :
    vec n (fun k => rowVal r (if false then n - 1 - k else k)) =
      vec n (fun k => rowVal r k) := by
  simp [vec]

theorem link_sound {n : Nat} {f : Table} {vs : PackedRows} {rs : List Row} {rev inv : Bool}
    (hn : n % 2 = 0)
    (h : link n rev inv f vs ws rs = true) :
    rs = encoded rev n (fun k p => rowVal (rs[p]?.getD (0,0))
        (if rev then n - 1 - k else k)) ∧
    (∀ k < n, ∀ i < 61, |f k i| ≤ 2^97) ∧
    (∀ k < n, ∀ p < 61, |orient inv (project ws f) k p| ≤ 2^60) ∧
    (∀ k < n, ∀ p < 61, |rowVal (rs[p]?.getD (0,0))
        (if rev then n - 1 - k else k) - orient inv (project ws f) k p| ≤ 1) ∧
    (∀ k < n, ∀ p < 61, |rowVal (rs[p]?.getD (0,0))
        (if rev then n - 1 - k else k)| ≤ 2^60 + 1) := by
  simp only [link, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, hr⟩, ht⟩, hc⟩ := h
  have heven : n - n/2 = n/2 := by
    have hdiv := Nat.div_add_mod n 2
    rw [hn] at hdiv
    omega
  have hgetrs : ∀ (p : Nat) (hp : p < 61),
      rs[p]?.getD (0,0) = rs[p]'(by rw [hr]; exact hp) := by
    intro p hp
    rw [List.getElem?_eq_getElem (by rw [hr]; exact hp), Option.getD_some]
  have hcol : ∀ p < 61,
      let w := ws[p]?.getD (0,0)
      let r := rs[p]?.getD (0,0)
      let zs := convN inv w vs 0
      (r.1 &&& (2^144 - 1) = (if rev then 6667*(p+1) else 8737*(p+1)) + 1) ∧
      (r.1 >>> (144*(n+1)) = 0) ∧
      closeN r rev n 0 0 zs = true := by
    intro p hp
    have h := every_of_lt hc hp
    unfold columnOK at h
    dsimp only at h
    rw [hl] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [beq_iff_eq] at h1 h2
    exact ⟨h1, h2, h3⟩
  have hrow : ∀ p < 61, let r := rs[p]?.getD (0,0)
      r = encode (if rev then 6667*(p+1) else 8737*(p+1))
        (vec n (fun k => rowVal r k)) := by
    intro p hp
    have hc' := hcol p hp
    obtain ⟨h1, h2, h3⟩ := hc'
    let w := ws[p]?.getD (0,0)
    let r := rs[p]?.getD (0,0)
    have hlenz : (convN inv w vs 0).length = n := by
      rw [convN_length, hl]
    exact row_encode (r := r) (n := n) (index := if rev then 6667*(p+1) else 8737*(p+1))
      (rev := rev) (zs := convN inv w vs 0) hlenz heven h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [encoded, hr])
    intro p hp _
    simp only [encoded, List.getElem_map, List.getElem_range]
    have hp61 : p < 61 := by rw [← hr]; exact hp
    have hrw := hrow p hp61
    dsimp only at hrw
    have hget := hgetrs p hp61
    rw [← hget]
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hleft : left n p (fun k q => rowVal (rs[q]?.getD (0,0)) k) =
          encode (8737*(p+1)) (vec n (fun k => rowVal (rs[p]?.getD (0,0)) k)) := by
        unfold left
        rfl
      rw [hleft]
      simpa only [Bool.false_eq_true, ↓reduceIte] using hrw
    | true =>
      simp only [↓reduceIte]
      have hright : right n p (fun k q => rowVal (rs[q]?.getD (0,0)) (n - 1 - k)) =
          encode (6667*(p+1)) (vec n (fun k => rowVal (rs[p]?.getD (0,0)) k)) := by
        unfold right
        congr 1
        exact decode_vec_reverse (rs[p]?.getD (0,0))
      rw [hright]
      simpa only [↓reduceIte] using hrw
  · intro k hk i hi
    have hh := every_of_lt ht hk
    simp only [taylorOK, Bool.and_eq_true, beq_iff_eq] at hh
    exact bounded_le hh.1 hi
  · intro k hk p hp
    have hkvs : k < vs.length := by rw [hl]; exact hk
    have hc' := hcol p hp
    obtain ⟨_, _, hclose⟩ := hc'
    have hsp := closeN_spec (zs := convN inv (ws[p]?.getD (0,0)) vs 0) 0 0 hclose (by
      rw [convN_length, hl]; omega)
    obtain ⟨hpoint, _, _⟩ := hsp
    have hlenz : (convN inv (ws[p]?.getD (0,0)) vs 0).length = vs.length := convN_length _ _ _ _
    have hkz : k < (convN inv (ws[p]?.getD (0,0)) vs 0).length := by rw [hlenz]; exact hkvs
    have hpnt := hpoint k hkz
    have hpnt' : ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 ≤ 2^60 ∧
        |rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) -
          signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)| ≤ 1 := by
      simpa only [Nat.zero_add] using hpnt
    have hh := every_of_lt ht hk
    simp only [taylorOK, Bool.and_eq_true, beq_iff_eq] at hh
    have hvsk : vs[k]'hkvs = taylor (f k) := by
      have hg := hh.2
      rw [List.getElem?_eq_getElem hkvs] at hg
      exact Option.some.inj hg
    have hz := convN_get inv (ws[p]?.getD (0,0)) vs 0 k hkvs
    rw [hvsk] at hz
    have hsigned := signed_oriented inv (dotParts (taylor (f k)) (ws[p]?.getD (0,0))) k
    have hproj : signed (if inv && k % 2 = 1 then
        (if (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).1 then
          (false, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2)
        else (true, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2))
      else dotParts (taylor (f k)) (ws[p]?.getD (0,0))) =
        orient inv (project ws f) k p := by
      rw [hsigned]
      unfold orient project dot signed
      rfl
    have hval : signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz) =
        orient inv (project ws f) k p := by
      rw [hz]
      simpa only [Nat.zero_add] using hproj
    have hsz : |signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)| =
        ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 := by
      unfold signed
      cases ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).1 <;> simp [abs_of_nonneg]
    rw [hval] at hsz
    rw [hsz]
    exact_mod_cast hpnt'.1
  · intro k hk p hp
    have hkvs : k < vs.length := by rw [hl]; exact hk
    have hc' := hcol p hp
    obtain ⟨_, _, hclose⟩ := hc'
    have hsp := closeN_spec (zs := convN inv (ws[p]?.getD (0,0)) vs 0) 0 0 hclose (by
      rw [convN_length, hl]; omega)
    obtain ⟨hpoint, _, _⟩ := hsp
    have hlenz : (convN inv (ws[p]?.getD (0,0)) vs 0).length = vs.length := convN_length _ _ _ _
    have hkz : k < (convN inv (ws[p]?.getD (0,0)) vs 0).length := by rw [hlenz]; exact hkvs
    have hpnt := hpoint k hkz
    have hpnt' : ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 ≤ 2^60 ∧
        |rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) -
          signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)| ≤ 1 := by
      simpa only [Nat.zero_add] using hpnt
    have hh := every_of_lt ht hk
    simp only [taylorOK, Bool.and_eq_true, beq_iff_eq] at hh
    have hvsk : vs[k]'hkvs = taylor (f k) := by
      have hg := hh.2
      rw [List.getElem?_eq_getElem hkvs] at hg
      exact Option.some.inj hg
    have hz := convN_get inv (ws[p]?.getD (0,0)) vs 0 k hkvs
    rw [hvsk] at hz
    have hsigned := signed_oriented inv (dotParts (taylor (f k)) (ws[p]?.getD (0,0))) k
    have hproj : signed (if inv && k % 2 = 1 then
        (if (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).1 then
          (false, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2)
        else (true, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2))
      else dotParts (taylor (f k)) (ws[p]?.getD (0,0))) =
        orient inv (project ws f) k p := by
      rw [hsigned]
      unfold orient project dot signed
      rfl
    have hval : signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz) =
        orient inv (project ws f) k p := by
      rw [hz]
      simpa only [Nat.zero_add] using hproj
    have hclosek := hpnt'.2
    rw [hval] at hclosek
    exact hclosek
  · intro k hk p hp
    have hkvs : k < vs.length := by rw [hl]; exact hk
    have hc' := hcol p hp
    obtain ⟨_, _, hclose⟩ := hc'
    have hsp := closeN_spec (zs := convN inv (ws[p]?.getD (0,0)) vs 0) 0 0 hclose (by
      rw [convN_length, hl]; omega)
    obtain ⟨hpoint, _, _⟩ := hsp
    have hlenz : (convN inv (ws[p]?.getD (0,0)) vs 0).length = vs.length := convN_length _ _ _ _
    have hkz : k < (convN inv (ws[p]?.getD (0,0)) vs 0).length := by rw [hlenz]; exact hkvs
    have hpnt := hpoint k hkz
    have hpnt' : ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 ≤ 2^60 ∧
        |rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) -
          signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)| ≤ 1 := by
      simpa only [Nat.zero_add] using hpnt
    have hh := every_of_lt ht hk
    simp only [taylorOK, Bool.and_eq_true, beq_iff_eq] at hh
    have hvsk : vs[k]'hkvs = taylor (f k) := by
      have hg := hh.2
      rw [List.getElem?_eq_getElem hkvs] at hg
      exact Option.some.inj hg
    have hz := convN_get inv (ws[p]?.getD (0,0)) vs 0 k hkvs
    rw [hvsk] at hz
    have hsigned := signed_oriented inv (dotParts (taylor (f k)) (ws[p]?.getD (0,0))) k
    have hproj : signed (if inv && k % 2 = 1 then
        (if (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).1 then
          (false, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2)
        else (true, (dotParts (taylor (f k)) (ws[p]?.getD (0,0))).2))
      else dotParts (taylor (f k)) (ws[p]?.getD (0,0))) =
        orient inv (project ws f) k p := by
      rw [hsigned]
      unfold orient project dot signed
      rfl
    have hval : signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz) =
        orient inv (project ws f) k p := by
      rw [hz]
      simpa only [Nat.zero_add] using hproj
    have ht := abs_add_le
      (rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) -
        signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz))
      (signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz))
    have hrecon : rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) =
        (rowVal (rs[p]?.getD (0,0)) (if rev then n - 1 - k else k) -
          signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)) +
        signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz) := by ring
    rw [hrecon]
    have hsz : |signed ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz)| =
        ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 := by
      unfold signed
      cases ((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).1 <;> simp [abs_of_nonneg]
    rw [hsz] at ht
    have hz2 : (((convN inv (ws[p]?.getD (0,0)) vs 0)[k]'hkz).2 : Int) ≤ 2^60 := by
      exact_mod_cast hpnt'.1
    exact ht.trans (by omega)
end Stage8Universal.D512.Basis.AxisCheck
