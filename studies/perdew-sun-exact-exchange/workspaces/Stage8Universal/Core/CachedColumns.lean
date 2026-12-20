import Stage8Universal.Core.Gram

namespace Stage8Universal.Core

/-- Discard all but the chosen digit and the bit immediately below it. -/
def window (bits k : Nat) (z : Int) : Int :=
  let a := (z >>> (bits*k-1)) % (2^(bits+1):Int)
  let b := (2:Int)^bits
  ((a+1)/2 + b/2) % b - b/2

theorem window_eq (bits k : Nat) (z : Int) (h : 0 < bits*k) :
    window bits k z = digit bits k z := by
  let p := (2:Int)^(bits*k-1)
  let b := (2:Int)^bits
  have hp : 0 < p := Int.pow_pos (by decide +kernel)
  have he : (2:Int)^(bits*k) = p*2 := by
    unfold p
    rw [← Int.pow_succ, show (bits*k-1).succ = bits*k by omega]
  have hf : (z + (2:Int)^(bits*k)/2) / (2:Int)^(bits*k) = (z/p+1)/2 := by
    rw [he, Int.mul_ediv_cancel _ (by decide +kernel), ← Int.ediv_ediv_of_nonneg (Int.le_of_lt hp),
      Int.add_ediv_of_dvd_right (Int.dvd_refl p), Int.ediv_self (Int.ne_of_gt hp)]
  unfold window digit
  dsimp only
  rw [hf, Int.shiftRight_eq_div_pow, Int.natCast_pow, Int.pow_succ (2:Int) bits]
  change (((z / p % (b*2) + 1) / 2 + b/2) % b) - b/2 =
    ((z / p + 1) / 2 + b/2) % b - b/2
  let y := z/p
  have eq : y + 1 = y % (b*2) + 1 + (y/(b*2) * b) * 2 := by
    rw [Int.mul_assoc, Int.mul_comm (y/(b*2)), Int.add_right_comm,
      Int.emod_add_mul_ediv]
  rw [eq, Int.add_mul_ediv_right _ _ (by decide +kernel), Int.add_right_comm _ (_ * b),
    Int.add_mul_emod_self_right]

def cachedShift (k n : Nat) : List Int → Int
  | [] => 0
  | x :: xs =>
    let rest := cachedShift k (n+1) xs
    if k ≤ n+4 then x * (binom (n+4) k : Int) + rest else rest

theorem cachedShift_snoc (k n : Nat) (x : Int) (xs : List Int) :
    cachedShift k n (xs ++ [x]) = cachedShift k n xs +
      if k ≤ n+xs.length+4 then x * (binom (n+xs.length+4) k : Int) else 0 := by
  induction xs generalizing n with
  | nil =>
    simp only [List.nil_append, cachedShift, List.length_nil, Nat.add_zero, Int.add_zero, Int.zero_add]
  | cons y ys ih =>
    simp only [List.cons_append, cachedShift, ih, List.length_cons,
      show n+1+ys.length = n+(ys.length+1) by omega]
    split <;> simp only [Int.add_assoc]

theorem cachedShift_eq (d bits w k m : Nat) (ls : List Int) :
    cachedShift k 0 ((List.range m).map (momentPacked d bits w ls)) =
      shiftPacked d bits w k ls m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, cachedShift_snoc,
      List.length_map, List.length_range, Nat.zero_add, ih, shiftPacked]
    split <;> simp only [Int.add_zero]

def cachedColumn (d width wd : Nat) (s v : Int) : Nat → Bool
  | 0 => true
  | j+1 =>
    let x := v / 2^(64*(d+1-j)) % 2^64 - 2^63
    let y := window (2*width) (d+1+j) s
    y * (if j = 0 then 1 else 2) * 2^56 / ((wd:Int)*10^44*2^(3*(2*d+2))) == x &&
      cachedColumn d width wd s v j

def cachedColumns (d width wd : Nat) (ms : List Int) : Nat → List Int → Bool
  | _, [] => true
  | k, v :: vs =>
    cachedColumn d width wd (cachedShift k 0 ms) v (d+2) &&
      cachedColumns d width wd ms (k+1) vs

theorem cachedColumn_eq (d w wd : Nat) (hw : 0 < w) (s v : Int) (n : Nat) :
    cachedColumn d w wd s v n = verifyColumn d w wd s v n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [cachedColumn, verifyColumn, ih, window_eq _ _ _
      (Nat.mul_pos (by omega) (by omega))]
    rfl

theorem cachedColumns_eq {d bits w wd : Nat} {ls ms : List Int} (hw : 0 < w)
    (hm : (List.range (2*d-1)).map (momentPacked d bits w ls) = ms) (k : Nat) (vs : List Int) :
    cachedColumns d w wd ms k vs = verifyColumns d bits w wd ls k vs := by
  subst ms
  induction vs generalizing k with
  | nil => rfl
  | cons v vs ih =>
    rw [cachedColumns, verifyColumns, cachedColumn_eq _ _ _ hw, cachedShift_eq, ih]

theorem verifyColumns_append {d w z wd k : Nat} {ls xs ys : List Int}
    (x : verifyColumns d w z wd ls k xs = true)
    (y : verifyColumns d w z wd ls (k+xs.length) ys = true) :
    verifyColumns d w z wd ls k (xs ++ ys) = true := by
  induction xs generalizing k with
  | nil => exact y
  | cons a xs ih =>
    simp only [verifyColumns, Bool.and_eq_true, List.cons_append] at x ⊢
    exact ⟨x.1, ih x.2 (by rw [show k+1+xs.length = k+(a::xs).length by simp; omega]; exact y)⟩


theorem joinColumns {d w z wd k j : Nat} {ls xs ys : List Int}
    (x : verifyColumns d w z wd ls k xs = true)
    (y : verifyColumns d w z wd ls j ys = true)
    (h : k + xs.length = j) :
    verifyColumns d w z wd ls k (xs ++ ys) = true := by
  subst j
  exact verifyColumns_append x y

end Stage8Universal.Core
