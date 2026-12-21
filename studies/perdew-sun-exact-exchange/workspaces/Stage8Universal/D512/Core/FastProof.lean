import Stage8Universal.Core.Gram
import Stage8Universal.D512.Core.Fast
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0

theorem fac_eq_factorial : ∀ n : Nat, fac n = Nat.factorial n
  | 0 => rfl
  | n+1 => by
    rw [fac, fac_eq_factorial n, Nat.factorial_succ]

theorem binom_eq_choose {n k : Nat} (hk : k ≤ n) : binom n k = Nat.choose n k := by
  rw [Nat.choose_eq_factorial_div_factorial hk]
  unfold binom
  rw [fac_eq_factorial, fac_eq_factorial, fac_eq_factorial]

theorem choose_mul_fac {n k : Nat} (hk : k ≤ n) :
    Nat.choose n k * (fac k * fac (n - k)) = fac n := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  rw [fac_eq_factorial, fac_eq_factorial, fac_eq_factorial]
  rw [← h]
  rw [Nat.mul_assoc]

theorem fac_pos (n : Nat) : 0 < fac n := by
  rw [fac_eq_factorial]
  exact Nat.factorial_pos n

theorem coefAt_eq_fac {n i : Nat} (hi : i ≤ n) :
    coefAt n i = ((fac (n+3) / (fac i * fac (n - i)) : Nat) : Int) := by
  unfold coefAt
  rw [binom_eq_choose hi]
  have hden : fac i * fac (n - i) ≠ 0 :=
    Nat.mul_ne_zero (Nat.ne_of_gt (fac_pos i)) (Nat.ne_of_gt (fac_pos (n - i)))
  have hfac3 : fac (n+3) = fac n * ((n+1)*(n+2)*(n+3)) := by
    rw [show n+3 = (n+2)+1 by omega, fac, show n+2 = (n+1)+1 by omega, fac, fac]
    ring
  have hmul : Nat.choose n i * (fac i * fac (n - i)) = fac n := choose_mul_fac hi
  have hdiv : (((n+1)*(n+2)*(n+3) * Nat.choose n i) * (fac i * fac (n - i))) = fac (n+3) := by
    rw [hfac3]
    calc ((n+1)*(n+2)*(n+3) * Nat.choose n i) * (fac i * fac (n - i))
        = ((n+1)*(n+2)*(n+3)) * (Nat.choose n i * (fac i * fac (n - i))) := by ring
      _ = fac n * ((n+1)*(n+2)*(n+3)) := by rw [hmul]; ring
  have hK : (n+1)*(n+2)*(n+3) * Nat.choose n i = fac (n+3) / (fac i * fac (n - i)) :=
    Nat.eq_div_of_mul_eq_left hden hdiv
  exact congrArg Nat.cast hK

theorem coefAt_nat_step {n i : Nat} (_hi : i < n) :
    ((n+1)*(n+2)*(n+3) * Nat.choose n (i+1)) * (i+1) =
      ((n+1)*(n+2)*(n+3) * Nat.choose n i) * (n - i) := by
  have h := Nat.choose_succ_right_eq n i
  calc ((n+1)*(n+2)*(n+3) * Nat.choose n (i+1)) * (i+1)
      = ((n+1)*(n+2)*(n+3)) * (Nat.choose n (i+1) * (i+1)) := by ring
    _ = ((n+1)*(n+2)*(n+3)) * (Nat.choose n i * (n - i)) := by rw [h]
    _ = ((n+1)*(n+2)*(n+3) * Nat.choose n i) * (n - i) := by ring

theorem coefAt_step {n i : Nat} (hi : i < n) :
    coefAt n i * (n - i : Int) / ((i + 1 : Nat) : Int) = coefAt n (i+1) := by
  have hnat := coefAt_nat_step hi
  have hcast : coefAt n (i+1) * ((i+1 : Nat) : Int) = coefAt n i * ((n - i : Nat) : Int) := by
    unfold coefAt
    rw [binom_eq_choose (by omega : i+1 ≤ n), binom_eq_choose (by omega : i ≤ n)]
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg Nat.cast hnat
  rw [show (n - i : Int) = ((n - i : Nat) : Int) from (Nat.cast_sub (le_of_lt hi)).symm, ← hcast]
  exact Int.mul_ediv_cancel _ (by exact_mod_cast Nat.succ_ne_zero i)

theorem coefList_eq (n : Nat) : ∀ (L i : Nat), i + L ≤ n + 1 →
    coefList n L i (coefAt n i) = (List.range L).map (fun t => coefAt n (i+t)) := by
  intro L
  induction L with
  | zero => intro i _; rfl
  | succ L ih =>
    intro i hL
    cases L with
    | zero =>
      simp only [coefList, List.range_succ_eq_map, List.range_zero, List.map_cons,
        List.map_nil, Nat.add_zero]
    | succ L' =>
      have hin : i < n := by omega
      rw [coefList]
      rw [coefAt_step hin]
      rw [ih (i+1) (by omega)]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_def]
      congr 1
      omega

theorem lineAt_eq_getD (lines : List Int) : ∀ i : Nat,
    lineAt lines i = (lines[i]?.getD 0) := by
  intro i
  induction lines generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

def seg (v : Nat → Int) (A B : Int) : Nat → Nat → Int
  | _, 0 => 0
  | i, m+1 => A * seg v A B i m + v (i+m) * B ^ m

theorem seg_shift (v : Nat → Int) (A B : Int) (i : Nat) :
    ∀ m : Nat, seg v A B i (m+1) = v i * A ^ m + B * seg v A B (i+1) m := by
  intro m
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    have hL : seg v A B i (m+1+1) = A * seg v A B i (m+1) + v (i + (m+1)) * B^(m+1) := rfl
    have hR : seg v A B (i+1) (m+1) = A * seg v A B (i+1) m + v ((i+1)+m) * B^m := rfl
    rw [hL, hR, ih]
    rw [show i + (m+1) = (i+1)+m by omega]
    rw [Int.pow_succ, Int.pow_succ]
    ring

theorem seg_concat (v : Nat → Int) (A B : Int) (i m : Nat) :
    ∀ n : Nat, seg v A B i (m+n) = seg v A B i m * A ^ n + B ^ m * seg v A B (i+m) n := by
  intro n
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have hL : seg v A B i (m+n+1) = A * seg v A B i (m+n) + v (i + (m+n)) * B^(m+n) := rfl
    have hR : seg v A B (i+m) (n+1) = A * seg v A B (i+m) n + v ((i+m)+n) * B^n := rfl
    rw [show m+(n+1) = m+n+1 by omega, hL, hR, ih]
    rw [show i + (m+n) = (i+m)+n by omega]
    rw [Int.pow_succ, Int.pow_add]
    ring

theorem blockRun_eq (d bits n : Nat) (lines : List Int) (A B : Int) (g : Nat → Int)
    (hg : ∀ i, g i = if i < d && n - i < d then
      digit bits (n - i + 3) (lineAt lines i) * coefAt n i else 0) :
    ∀ (bs : List Int) (i : Nat) (st : Int × Int),
      (∀ r (hr : r < bs.length), bs[r] = coefAt n (i + r)) →
      blockRun d bits n lines A B i bs.length bs st =
        st.1 * A ^ bs.length + st.2 * seg g A B i bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro i st _
    simp only [blockRun, List.length_nil, Int.pow_zero, Int.mul_one, seg, Int.mul_zero, Int.add_zero]
  | cons c cs ih =>
    intro i st hcoef
    have hlen : (c :: cs).length = cs.length + 1 := by simp
    have h0 : c = coefAt n (i+0) := hcoef 0 (by simp)
    have hv : (if i < d && n - i < d then
        digit bits (n - i + 3) (lineAt lines i) * c else 0) = g i := by
      rw [hg i]
      have : c = coefAt n i := by simpa using h0
      rw [this]
    have hcoef' : ∀ r (hr : r < cs.length), cs[r] = coefAt n ((i+1) + r) := by
      intro r hr
      have h := hcoef (r+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rw [h]
      congr 1
      omega
    have hrec := ih (i+1) (A * st.1 + (if i < d && n - i < d then
        digit bits (n - i + 3) (lineAt lines i) * c else 0) * st.2, B * st.2) hcoef'
    have hunfold : blockRun d bits n lines A B i (c::cs).length (c::cs) st =
      blockRun d bits n lines A B (i+1) cs.length cs
        (A * st.1 + (if i < d && n - i < d then
          digit bits (n - i + 3) (lineAt lines i) * c else 0) * st.2, B * st.2) := by
      rw [hlen, blockRun]
    rw [hunfold, hrec, hv, hlen, seg_shift]
    dsimp only
    rw [Int.pow_succ]
    ring

theorem coefList_length (n : Nat) : ∀ (L i : Nat) (c : Int), (coefList n L i c).length = L := by
  intro L
  induction L with
  | zero => intro i c; rfl
  | succ L ih => intro i c; simp [coefList, ih]

theorem splitAt_append (k : Nat) : ∀ xs : List Int,
    (splitAt k xs).1 ++ (splitAt k xs).2 = xs := by
  intro xs
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [splitAt, ih]

theorem splitAt_fst_length_le : ∀ (k : Nat) (xs : List Int), (splitAt k xs).1.length ≤ k := by
  intro k xs
  induction xs generalizing k with
  | nil => cases k <;> simp [splitAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [splitAt]
    | succ k =>
      rcases hh : splitAt k xs with ⟨l, r⟩
      have hl := ih k
      rw [hh] at hl
      simp only at hl
      simp only [splitAt, hh, List.length_cons]
      omega

theorem splitAt_fst_length_eq : ∀ (k : Nat) (xs : List Int), k ≤ xs.length →
    (splitAt k xs).1.length = k := by
  intro k xs
  induction xs generalizing k with
  | nil => intro h; simp at h; subst k; rfl
  | cons x xs ih =>
    intro h
    cases k with
    | zero => rfl
    | succ k =>
      have hlen : k ≤ xs.length := by simp at h; omega
      rcases hh : splitAt k xs with ⟨l, r⟩
      have hl := ih k hlen
      rw [hh] at hl
      simp only at hl
      simp only [splitAt, hh, List.length_cons, hl]

theorem splitAt_fst_pos : ∀ (k : Nat) (xs : List Int), 0 < k → 0 < xs.length →
    0 < (splitAt k xs).1.length := by
  intro k xs hk hxs
  cases k with
  | zero => omega
  | succ k =>
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      rcases hh : splitAt k xs with ⟨l, r⟩
      simp only [splitAt, hh, List.length_cons]
      omega

theorem blocksOf_flatten {k : Nat} (hk : 0 < k) :
    ∀ (L : Nat) (xs : List Int), xs.length ≤ L → (blocksOf k L xs).flatten = xs := by
  intro L
  induction L with
  | zero =>
    intro xs h
    cases xs with
    | nil => simp [blocksOf]
    | cons x xs => simp at h
  | succ L ih =>
    intro xs h
    cases xs with
    | nil => simp [blocksOf]
    | cons x xs =>
      cases k with
      | zero => omega
      | succ k =>
        rcases hh : splitAt (k+1) (x :: xs) with ⟨b, r⟩
        have hlen := splitAt_fst_length_le (k+1) (x :: xs)
        rw [hh] at hlen; simp only at hlen
        have hpos := splitAt_fst_pos (k+1) (x :: xs) (by omega) (by simp)
        rw [hh] at hpos; simp only at hpos
        have happ := splitAt_append (k+1) (x :: xs)
        rw [hh] at happ; simp only at happ
        have hrlen : r.length ≤ L := by
          have := congrArg List.length happ
          simp only [List.length_append, List.length_cons] at this h
          omega
        have hrec := ih r hrlen
        rw [show blocksOf (k+1) (L+1) (x :: xs) = b :: blocksOf (k+1) L r from by
          simp only [blocksOf, hh]]
        rw [List.flatten_cons, hrec]
        exact happ

theorem head_aligned {n i0 : Nat} {cs : List Int}
    (hcs : ∀ k (hk : k < cs.length), cs[k] = coefAt n (i0 + k))
    {b : List Int} {bs : List (List Int)} {off : Nat}
    (hflat : ((b :: bs).reverse).flatten = cs.take off)
    (hoff : off ≤ cs.length) :
    ∀ r (hr : r < b.length), b[r] = coefAt n ((i0 + (off - b.length)) + r) := by
  intro r hr
  rw [List.reverse_cons, List.flatten_append, List.flatten_singleton] at hflat
  have hlen : (bs.reverse.flatten ++ b).length = off := by
    rw [hflat, List.length_take_of_le hoff]
  simp only [List.length_append] at hlen
  have hlt_off : bs.reverse.flatten.length + r < off := by omega
  have hsome : b[r]? = some (coefAt n ((i0 + (off - b.length)) + r)) := by
    have h1 : (bs.reverse.flatten ++ b)[bs.reverse.flatten.length + r]? = b[r]? := by
      rw [List.getElem?_append_right (by omega)]
      simp
    rw [← h1, hflat]
    rw [List.getElem?_take_of_lt hlt_off]
    have hlt_cs : bs.reverse.flatten.length + r < cs.length := by omega
    rw [List.getElem?_eq_getElem hlt_cs]
    rw [hcs _ hlt_cs]
    congr 2
    omega
  rw [List.getElem?_eq_getElem hr] at hsome
  exact Option.some.inj hsome

theorem combineLoop_eq (d bits n i0 : Nat) (lines : List Int) (A B : Int) (g : Nat → Int)
    (hg : ∀ i, g i = if i < d && n - i < d then
      digit bits (n - i + 3) (lineAt lines i) * coefAt n i else 0)
    (cs : List Int) (hcs : ∀ k (hk : k < cs.length), cs[k] = coefAt n (i0 + k)) :
    ∀ (blks : List (List Int)) (off : Nat) (acc powA : Int),
      blks.reverse.flatten = cs.take off →
      off ≤ cs.length →
      acc = seg g A B (i0 + off) (cs.length - off) →
      powA = A ^ (cs.length - off) →
      combineLoop d bits n i0 lines A B off blks acc powA = seg g A B i0 cs.length := by
  intro blks
  induction blks with
  | nil =>
    intro off acc powA hflat hoff hacc hpow
    have : off = 0 := by
      have := congrArg List.length hflat
      simp only [List.reverse_nil, List.flatten_nil, List.length_nil,
        List.length_take] at this
      omega
    subst this
    simp only [combineLoop]
    rw [hacc]
    simp only [Nat.add_zero, Nat.sub_zero]
  | cons b bs ih =>
    intro off acc powA hflat hoff hacc hpow
    have hrev : (b :: bs).reverse = bs.reverse ++ [b] := List.reverse_cons
    have hflat' : bs.reverse.flatten ++ b = cs.take off := by
      have := hflat
      rw [hrev, List.flatten_append, List.flatten_singleton] at this
      exact this
    have hlen : off = bs.reverse.flatten.length + b.length := by
      have := congrArg List.length hflat'
      simp only [List.length_append, List.length_take_of_le hoff] at this
      omega
    have hm : b.length ≤ off := by omega
    have halign := head_aligned hcs hflat hoff
    have hblock : blockRun d bits n lines A B (i0 + (off - b.length)) b.length b (0,1)
        = seg g A B (i0 + (off - b.length)) b.length := by
      have h := blockRun_eq d bits n lines A B g hg b (i0 + (off - b.length)) (0,1)
        (by intro r hr; exact halign r hr)
      rw [h]
      simp
    have hprefix : bs.reverse.flatten = cs.take (off - b.length) := by
      have h1 : (bs.reverse.flatten ++ b).take (bs.reverse.flatten.length) = bs.reverse.flatten :=
        List.take_left
      rw [← h1, hflat', List.take_take]
      congr 1
      omega
    have hunfold : combineLoop d bits n i0 lines A B off (b :: bs) acc powA =
        combineLoop d bits n i0 lines A B (off - b.length) bs
          ((blockRun d bits n lines A B (i0 + (off - b.length)) b.length b (0,1)) * powA +
            B ^ b.length * acc) (powA * A ^ b.length) := by
      rw [combineLoop]
    rw [hunfold]
    have hacc' : (blockRun d bits n lines A B (i0 + (off - b.length)) b.length b (0,1)) * powA +
          B ^ b.length * acc = seg g A B (i0 + (off - b.length)) (cs.length - (off - b.length)) := by
      rw [hblock, hacc, hpow]
      rw [show cs.length - (off - b.length) = b.length + (cs.length - off) by omega]
      rw [seg_concat]
      rw [show (i0 + (off - b.length)) + b.length = i0 + off by omega]
    have hpow' : powA * A ^ b.length = A ^ (cs.length - (off - b.length)) := by
      rw [hpow, ← Int.pow_add]
      congr 1
      omega
    exact ih (off - b.length) _ _ hprefix (by omega) hacc' hpow'

def homSum (v : Nat → Int) (A B : Int) : Nat → Int
  | 0 => 0
  | k+1 => A * homSum v A B k + v k * B ^ k

theorem mul_sum_int (a : Int) (l : List Int) : a * l.sum = (l.map (fun x => a * x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, Int.mul_add, ih]

theorem homSum_range (v : Nat → Int) (A B : Int) : ∀ k : Nat,
    homSum v A B k = ((List.range k).map (fun i => v i * B ^ i * A ^ (k - 1 - i))).sum := by
  intro k
  induction k with
  | zero => simp [homSum]
  | succ k ih =>
    rw [homSum, ih, mul_sum_int, List.map_map]
    have hR : List.map (fun i => v i * B ^ i * A ^ (k + 1 - 1 - i)) (List.range (k+1))
        = List.map (fun i => v i * B ^ i * A ^ (k - i)) (List.range (k+1)) := by
      apply List.map_congr_left
      intro i hi
      have hik : i < k + 1 := List.mem_range.mp hi
      congr 1
    rw [hR]
    have hmap : List.map ((fun x => A * x) ∘ fun i => v i * B ^ i * A ^ (k - 1 - i))
          (List.range k)
        = List.map (fun i => v i * B ^ i * A ^ (k - i)) (List.range k) := by
      apply List.map_congr_left
      intro i hi
      have hik : i < k := List.mem_range.mp hi
      simp only [Function.comp_def]
      rw [show k - i = (k - 1 - i) + 1 by omega, Int.pow_succ]
      ring
    rw [hmap]
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    have hz : k - k = 0 := by omega
    rw [hz, Int.pow_zero, Int.mul_one]

theorem seg_eq_homSum (v : Nat → Int) (A B : Int) (i : Nat) :
    ∀ m : Nat, seg v A B i m = homSum (fun r => v (i+r)) A B m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : seg v A B i (m+1) = A * seg v A B i m + v (i+m) * B^m := rfl
    rw [h1, ih, homSum]

def homV (d bits n : Nat) (lines : List Int) (k : Nat) : Int :=
  if k < d && n - k < d then
    gramEntry bits k (n - k) lines * ((fac (n+3) / (fac k * fac (n - k)) : Nat) : Int)
  else 0

theorem homogeneous_eq_homSum (d bits n : Nat) (lines : List Int) (z : Int) :
    ∀ k : Nat, homogeneous d bits n lines z k =
      homSum (homV d bits n lines) ((z+1)^2) (-((z-1)^2)) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [homogeneous, homSum, ih]
    rfl

theorem homV_eq_g {d bits n : Nat} {lines : List Int} {g : Nat → Int}
    (hg : ∀ i, g i = if i < d && n - i < d then
      digit bits (n - i + 3) (lineAt lines i) * coefAt n i else 0)
    (k : Nat) (hk : k ≤ n) :
    homV d bits n lines k = g k * (-2:Int)^n := by
  unfold homV
  rw [hg k]
  by_cases hc : k < d ∧ n - k < d
  · have hcb : (decide (k < d) && decide (n - k < d)) = true := by simp [hc]
    simp only [hcb, ite_true]
    rw [coefAt_eq_fac hk, lineAt_eq_getD lines k]
    have hgdef : gramEntry bits k (n - k) lines =
        digit bits (n - k + 3) (lines[k]?.getD 0) * (-2:Int)^(k + (n - k)) := rfl
    rw [hgdef]
    have hpow : (-2:Int)^(k + (n - k)) = (-2:Int)^n := by
      congr 1; omega
    rw [hpow]
    ring
  · have hcb : (decide (k < d) && decide (n - k < d)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h1 : k < d
      · right; intro h2; exact hc ⟨h1, h2⟩
      · left; exact h1
    simp only [hcb, Bool.false_eq_true, ite_false, Int.zero_mul]

theorem seg_range (v : Nat → Int) (A B : Int) (i : Nat) : ∀ m : Nat,
    seg v A B i m = ((List.range m).map (fun r => v (i+r) * B^r * A^(m-1-r))).sum := by
  intro m
  rw [seg_eq_homSum]
  exact homSum_range (fun r => v (i+r)) A B m

theorem sum_map_eq_zero {α : Type} : ∀ (l : List α) (f : α → Int),
    (∀ x ∈ l, f x = 0) → (l.map f).sum = 0 := by
  intro l f h
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp

theorem range_sum_active (g : Nat → Int) (A B : Int) (d n i0 i1 L : Nat)
    (hg0 : ∀ k, ¬(k < d ∧ n - k < d) → g k = 0)
    (hd : 0 < d) (hn : n ≤ 2*d - 2)
    (hi0 : i0 = if n < d then 0 else n - d + 1)
    (hi1 : i1 = if n < d then n else d - 1)
    (hL : L = i1 - i0 + 1) :
    ((List.range (n+1)).map (fun k => g k * B^k * A^(n-k))).sum =
      ((List.range L).map (fun r => g (i0+r) * B^(i0+r) * A^(n-(i0+r)))).sum := by
  have h0v : i0 = if n < d then 0 else n - d + 1 := hi0
  have h1v : i1 = if n < d then n else d - 1 := hi1
  have hi1n : i1 ≤ n := by
    by_cases hnd : n < d
    · have h1 : i1 = n := by rw [hi1]; simp [hnd]
      omega
    · have h1 : i1 = d - 1 := by rw [hi1]; simp [hnd]
      omega
  have hsum : i0 + L = i1 + 1 := by
    by_cases hnd : n < d
    · have h0 : i0 = 0 := by rw [hi0]; simp [hnd]
      have h1 : i1 = n := by rw [hi1]; simp [hnd]
      omega
    · have h0 : i0 = n - d + 1 := by rw [hi0]; simp [hnd]
      have h1 : i1 = d - 1 := by rw [hi1]; simp [hnd]
      have hle : i0 ≤ i1 := by omega
      rw [hL]
      omega
  have hsplit : n + 1 = i0 + (L + (n - i1)) := by omega
  have hzero1 : ((List.range i0).map (fun k => g k * B^k * A^(n-k))).sum = 0 := by
    apply sum_map_eq_zero
    intro k hk
    have hk' : k < i0 := List.mem_range.mp hk
    have hna : ¬ (k < d ∧ n - k < d) := by
      by_cases hnd : n < d
      · have h0 : i0 = 0 := by rw [hi0]; simp [hnd]
        omega
      · have h0 : i0 = n - d + 1 := by rw [hi0]; simp [hnd]
        omega
    rw [hg0 k hna, Int.zero_mul, Int.zero_mul]
  have hzero3 : ((List.range (n - i1)).map (fun t => g (i0 + (L + t)) * B^(i0 + (L + t)) * A^(n - (i0 + (L + t))))).sum = 0 := by
    apply sum_map_eq_zero
    intro t ht
    have ht' : t < n - i1 := List.mem_range.mp ht
    have hna : ¬ (i0 + (L + t) < d ∧ n - (i0 + (L + t)) < d) := by
      by_cases hnd : n < d
      · have h1 : i1 = n := by rw [hi1]; simp [hnd]
        omega
      · have h1 : i1 = d - 1 := by rw [hi1]; simp [hnd]
        omega
    rw [hg0 _ hna, Int.zero_mul, Int.zero_mul]
  have hr1 : List.range (n+1) = List.range i0 ++ (List.range (L + (n - i1))).map (fun x => i0 + x) := by
    rw [hsplit]; exact List.range_add
  have hr2 : List.range (L + (n - i1)) = List.range L ++ (List.range (n - i1)).map (fun x => L + x) :=
    List.range_add
  rw [hr1, List.map_append, List.sum_append, List.map_map, hr2, List.map_append,
    List.sum_append, List.map_map]
  simp only [Function.comp_def]
  rw [hzero1, Int.zero_add, hzero3, Int.add_zero]

theorem sum_mul_int (l : List Int) (a : Int) : l.sum * a = (l.map (fun x => x * a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, Int.add_mul, ih]

theorem mul_sum_map (a : Int) {α : Type} (l : List α) (f : α → Int) :
    a * (l.map f).sum = (l.map (fun x => a * f x)).sum := by
  rw [mul_sum_int a (l.map f), List.map_map]
  rfl

theorem wHomogFast_eq (d bits width K n : Nat) (lines : List Int)
    (hd : 0 < d) (hK : 0 < K) (hn : n ≤ 2*d - 2) :
    wHomogFast d bits width K n lines = homogeneous d bits n lines ((2:Int)^width) (n+1) := by
  let z : Int := (2:Int)^width
  let A : Int := (z+1)^2
  let B : Int := -((z-1)^2)
  let i0 : Nat := if n < d then 0 else n - d + 1
  let i1 : Nat := if n < d then n else d - 1
  let L : Nat := i1 - i0 + 1
  let g : Nat → Int := fun k => if k < d && n - k < d then
      digit bits (n - k + 3) (lineAt lines k) * coefAt n k else 0
  let cs : List Int := coefList n L i0 (coefAt n i0)
  have hw : wHomogFast d bits width K n lines =
      combineLoop d bits n i0 lines A B L (blocksOf K L cs).reverse 0 1 * (A*B)^i0 * (-2:Int)^n := by
    unfold wHomogFast
    rfl
  rw [hw]
  have hni : n = i0 + i1 := by
    by_cases hnd : n < d
    · have h0 : i0 = 0 := by simp [i0, hnd]
      have h1 : i1 = n := by simp [i1, hnd]
      omega
    · have h0 : i0 = n - d + 1 := by simp [i0, hnd]
      have h1 : i1 = d - 1 := by simp [i1, hnd]
      omega
  have hsumi : i0 + L = i1 + 1 := by
    by_cases hnd : n < d
    · have h0 : i0 = 0 := by simp [i0, hnd]
      have h1 : i1 = n := by simp [i1, hnd]
      omega
    · have h0 : i0 = n - d + 1 := by simp [i0, hnd]
      have h1 : i1 = d - 1 := by simp [i1, hnd]
      have hle : i0 ≤ i1 := by omega
      omega
  have hi1n : i1 ≤ n := by omega
  have hcs_len : cs.length = L := coefList_length n L i0 (coefAt n i0)
  have hLle : i0 + L ≤ n + 1 := by omega
  have hcs : ∀ k (hk : k < cs.length), cs[k] = coefAt n (i0 + k) := by
    intro k hk
    have hkL : k < L := by rw [← hcs_len]; exact hk
    have h1 : cs = (List.range L).map (fun t => coefAt n (i0 + t)) := by
      simp only [cs]; exact coefList_eq n L i0 hLle
    have hsome : cs[k]? = some (coefAt n (i0 + k)) := by
      rw [h1, List.getElem?_map, List.getElem?_range hkL]
      simp
    rw [List.getElem?_eq_getElem hk] at hsome
    exact Option.some.inj hsome
  have hflat0 : (blocksOf K L cs).flatten = cs :=
    blocksOf_flatten hK L cs (by rw [hcs_len])
  have hflat : ((blocksOf K L cs).reverse).reverse.flatten = cs.take L := by
    rw [List.reverse_reverse, hflat0, ← hcs_len]
    exact (List.take_length).symm
  have hoff : L ≤ cs.length := by rw [hcs_len]
  have hacc : (0:Int) = seg g A B (i0 + L) (cs.length - L) := by
    rw [hcs_len, Nat.sub_self]
    rfl
  have hpow : (1:Int) = A ^ (cs.length - L) := by
    rw [hcs_len, Nat.sub_self, Int.pow_zero]
  have hcomb := combineLoop_eq d bits n i0 lines A B g (by intro i; rfl) cs hcs
    (blocksOf K L cs).reverse L 0 1 hflat hoff hacc hpow
  rw [hcomb, hcs_len]
  rw [seg_range]
  have hhom : homogeneous d bits n lines ((2:Int)^width) (n+1) =
      ((List.range (n+1)).map (fun k => homV d bits n lines k * B^k * A^(n-k))).sum := by
    rw [homogeneous_eq_homSum, homSum_range]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have hexp : n + 1 - 1 - k = n - k := by omega
    rw [hexp]
  rw [hhom]
  have hsum1 : ((List.range (n+1)).map (fun k => homV d bits n lines k * B^k * A^(n-k))).sum
      = (-2:Int)^n * ((List.range (n+1)).map (fun k => g k * B^k * A^(n-k))).sum := by
    have hmap : (List.range (n+1)).map (fun k => homV d bits n lines k * B^k * A^(n-k))
        = (List.range (n+1)).map (fun k => (-2:Int)^n * (g k * B^k * A^(n-k))) := by
      apply List.map_congr_left
      intro k hk
      have hkn : k ≤ n := by have := List.mem_range.mp hk; omega
      rw [homV_eq_g (by intro i; rfl) k hkn]
      ring
    rw [hmap, ← mul_sum_map ((-2:Int)^n) (List.range (n+1)) (fun k => g k * B^k * A^(n-k))]
  rw [hsum1]
  have hrange := range_sum_active g A B d n i0 i1 L
    (by intro k h; simp [g, h]) hd hn rfl rfl rfl
  rw [hrange]
  have hscale : ((List.range L).map (fun r => g (i0+r) * B^r * A^(L-1-r))).sum * (A*B)^i0
      = ((List.range L).map (fun r => g (i0+r) * B^(i0+r) * A^(n-(i0+r)))).sum := by
    rw [sum_mul_int, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have hr' : r < L := List.mem_range.mp hr
    simp only [Function.comp_def]
    rw [mul_pow]
    have he1 : n - (i0 + r) = (L - 1 - r) + i0 := by omega
    have he2 : i0 + r = r + i0 := by omega
    rw [he1, he2, Int.pow_add, Int.pow_add]
    ring
  rw [← hscale]
  ring

theorem wMomentFast_eq_momentPacked (d bits width K n : Nat) (lines : List Int)
    (hd : 0 < d) (hK : 0 < K) (hn : n ≤ 2*d - 2) :
    wMomentFast d bits width K n lines = momentPacked d bits width lines n := by
  unfold wMomentFast momentPacked
  rw [wHomogFast_eq d bits width K n lines hd hK hn]

end Stage8Universal.D512
