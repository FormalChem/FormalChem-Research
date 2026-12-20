import Stage8Universal.Core.Bisect
namespace Stage8Universal.Core.Bisect
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

def offset : Int := 2^62

def sample (v s : Bool) (k n x : Nat) :=
  if s then pick v n x else pick v k (x <<< (64*(step v*k)))

/-- Read an entire boundary at each de Casteljau iteration. The right
    boundary already occupies its final lanes. -/
def edges (v s : Bool) : Nat → Nat → Nat → Nat
  | k, 0, x => sample v s k 0 x
  | k, n+1, x =>
    sample v s k (n+1) x ||| edges v s (k+1) n (half (step v) x)

def divide (v s : Bool) (x : Nat) := edges v s 0 (degree v) x

private theorem sample_fits (v s : Bool) (k n : Nat) {x : Nat} (hx : Fits x) :
    Fits (sample v s k n x) := by
  intro i
  cases s with
  | true =>
    simp only [sample,↓reduceIte,pick,digit_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (hx i)
  | false =>
    simp only [sample,Bool.false_eq_true,↓reduceIte,pick,digit_and,digit_push]
    apply Nat.lt_of_le_of_lt Nat.and_le_left
    split
    · exact hx _
    · decide +kernel

theorem fits_edges (v s : Bool) (k n : Nat) {x : Nat} (hx : Fits x) :
    Fits (edges v s k n x) := by
  induction n generalizing k x with
  | zero => exact sample_fits v s k 0 hx
  | succ n ih =>
    intro i
    rw [edges,digit_or]
    exact Nat.or_lt_two_pow (sample_fits v s k _ hx i) (ih _ (fits_half _ _) i)

def Line (v : Bool) (j n x : Nat) (f : Nat → Int) :=
  ∀ i ≤ n, (digit x (addr v j i):Int) = f i + offset

theorem half_line {v : Bool} {j n x : Nat} {f : Nat → Int}
    (hj : j ≤ degree (!v)) (hn : n+1 ≤ degree v) (hx : Fits x) (hf : Line v j (n+1) x f) :
    Line v j n (half (step v) x) (halve f) := by
  intro i hi
  have ha : addr v j i < 63*62 := by
    cases v <;> simp [degree,addr] at hj hn ⊢ <;> omega
  have he : step v + addr v j i = addr v j (i+1) := by
    cases v <;> simp [step,addr] <;> omega
  have a := hf i (by omega)
  have b := hf (i+1) (by omega)
  rw [digit_half hx ha,he,halve]
  omega

private theorem sample_left {v : Bool} {i j k : Nat} (hj : j ≤ degree (!v)) (hi : i ≤ degree v)
    (hk : k ≤ degree v) (n x : Nat) :
    digit (sample v false k n x) (addr v j i) =
      if i = k then digit x (addr v j 0) else 0 := by
  simp only [sample,Bool.false_eq_true,↓reduceIte]
  rw [pick_digit hj hi _ _ hk]
  split
  next h =>
    subst i
    have h1 : step v*k ≤ addr v j k := by cases v <;> simp [step,addr] <;> omega
    have h2 : addr v j k-step v*k = addr v j 0 := by cases v <;> simp [step,addr]
    rw [digit_push,ite_eq_left h1,h2]
  next => rfl

theorem left_line {v : Bool} {i j k n x : Nat} {f : Nat → Int}
    (hj : j ≤ degree (!v)) (hi : i ≤ degree v) (hn : k+n = degree v)
    (hx : Fits x) (hf : Line v j n x f) :
    (digit (edges v false k n x) (addr v j i) : Int) =
      if k ≤ i then midpoint f (i-k) 0 + offset else 0 := by
  induction n generalizing k x f with
  | zero =>
    rw [edges,sample_left hj hi (by omega)]
    by_cases h : k ≤ i
    · have he : i = k := by omega
      rw [ite_eq_left h,ite_eq_left he,he,Nat.sub_self]
      exact hf 0 (by omega)
    · rw [ite_eq_right h,ite_eq_right (show i ≠ k by omega)]
      rfl
  | succ n ih =>
    rw [edges,digit_or,sample_left hj hi (by omega)]
    have hh := ih (k := k+1) (by omega) (fits_half _ _) (half_line hj (by omega) hx hf)
    by_cases h : i = k
    · rw [ite_eq_right (by omega : ¬ k+1 ≤ i)] at hh
      have hz := Int.ofNat_inj.mp hh
      rw [ite_eq_left h,hz,Nat.or_zero,ite_eq_left (by omega : k ≤ i),h,Nat.sub_self]
      exact hf _ (by omega)
    · rw [ite_eq_right h,Nat.zero_or,hh]
      by_cases hl : k ≤ i
      · rw [ite_eq_left hl,ite_eq_left (by omega : k+1 ≤ i),Rows.midpoint_step,
          show i-(k+1)+1 = i-k by omega]
      · rw [ite_eq_right hl,ite_eq_right (by omega : ¬ k+1 ≤ i)]

theorem right_line {v : Bool} {i j k n x : Nat} {f : Nat → Int}
    (hj : j ≤ degree (!v)) (hi : i ≤ degree v) (hn : k+n = degree v)
    (hx : Fits x) (hf : Line v j n x f) :
    (digit (edges v true k n x) (addr v j i) : Int) =
      if i ≤ n then midpoint f (n-i) i + offset else 0 := by
  induction n generalizing k x f with
  | zero =>
    rw [edges,sample,ite_eq_left rfl,pick_digit hj hi _ _ (by omega)]
    by_cases h : i = 0
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by omega : 0 ≤ 0)]
      exact hf 0 (by omega)
    · rw [ite_eq_right h,ite_eq_right (show ¬ i ≤ 0 by omega)]
      rfl
  | succ n ih =>
    rw [edges,digit_or,sample,ite_eq_left rfl,pick_digit hj hi _ _ (by omega)]
    have hh := ih (k := k+1) (by omega) (fits_half _ _) (half_line hj (by omega) hx hf)
    by_cases h : i = n+1
    · rw [ite_eq_right (by omega : ¬ i ≤ n)] at hh
      have hz := Int.ofNat_inj.mp hh
      rw [ite_eq_left h,hz,Nat.or_zero,ite_eq_left (by omega : i ≤ n+1),h,Nat.sub_self]
      exact hf _ (by omega)
    · rw [ite_eq_right h,Nat.zero_or,hh]
      by_cases hl : i ≤ n
      · rw [ite_eq_left hl,ite_eq_left (by omega : i ≤ n+1),Rows.midpoint_step,
          show n-i+1 = n+1-i by omega]
      · rw [ite_eq_right hl,ite_eq_right (by omega : ¬ i ≤ n+1)]


def Models (x : Nat) (a : Table) :=
  Fits x ∧ ∀ i ≤ 62, ∀ j ≤ 61, (digit x (i+63*j):Int) = a i j + offset

theorem line_split {v : Bool} {i j x : Nat} {f : Nat → Int}
    (hj : j ≤ degree (!v)) (hi : i ≤ degree v) (hx : Fits x)
    (hf : Line v j (degree v) x f) (s : Bool) :
    (digit (divide v s x) (addr v j i) : Int) = subdivide (degree v) f s i + offset := by
  unfold divide subdivide
  cases s with
  | false =>
    rw [left_line hj hi (Nat.zero_add _) hx hf,ite_eq_left (Nat.zero_le i),Nat.sub_zero]
    rfl
  | true =>
    rw [right_line hj hi (Nat.zero_add _) hx hf,ite_eq_left hi]
    rfl

theorem split_sound {x : Nat} {a : Table} (ha : Models x a) (v s : Bool) :
    Models (divide v s x) (Rows.split 60 a v s) := by
  refine ⟨fits_edges v s _ _ ha.1, ?_⟩
  rw [Rows.split_eq]
  intro i hi j hj
  cases v with
  | false =>
    exact line_split (v := false) (i := i) (j := j) (f := fun k => a k j)
      hj hi ha.1 (fun k hk => ha.2 k hk j hj) s
  | true =>
    exact line_split (v := true) (i := j) (j := i) (f := a i)
      hi hj ha.1 (ha.2 i hi) s

def check (leaf : Method → Box → Nat → Bool) : Tree → Box → Nat → Bool
  | .leaf m, b, x => leaf m b x
  | .fork v l r, b, x =>
    check leaf l (b.child v false) (divide v false x) &&
    check leaf r (b.child v true) (divide v true x)


def flat (c : Nat) := c * many 64 (63*62)
def nonnegative (x c : Nat) :=
  decide (c < H) && Nat.land (x + flat c) (flat (2^62)) == flat (2^62)

private theorem flat_eq (c : Nat) (hc : c < R) (i : Nat) (hi : i < 63*62) :
    digit (flat c) i = c := by
  have hm : many 64 (63*62) * (R-1) = R^(63*62)-1 := by decide +kernel
  have hp : 0 < R-1 := by decide +kernel
  suffices hh : ∀ n m : Nat, m * (R-1) = R^n-1 → ∀ j < n, digit (c*m) j = c from
    hh _ _ hm _ hi
  intro n
  induction n with
  | zero => intro m he j hj; omega
  | succ n ih =>
    intro m he j hj
    have hpow := Nat.pow_pos (n := n) (by decide +kernel : 0 < R)
    have e : R * (R^n - 1) + (R-1) = R^(n+1)-1 := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.pow_succ,Nat.mul_comm (R^n)]
      have := Nat.mul_le_mul_left R hpow
      omega
    have h1 : R^n - 1 = (R^n - 1) / (R-1) * (R-1) := by
      have hd : ∀ k : Nat, R-1 ∣ R^k-1 := by
        intro k
        induction k with
        | zero => simp
        | succ k hk =>
          have ha : R^(k+1)-1 = R*(R^k-1)+(R-1) := by
            rw [Nat.mul_sub,Nat.mul_one,Nat.pow_succ,Nat.mul_comm (R^k)]
            have := Nat.mul_le_mul_left R (Nat.pow_pos (n := k) (by decide +kernel : 0 < R))
            omega
          rw [ha]
          exact Nat.dvd_add (Nat.dvd_trans hk (Nat.dvd_mul_left _ _)) (Nat.dvd_refl _)
      exact (Nat.div_mul_cancel (hd n)).symm
    have heq : m = 1 + R*((R^n-1)/(R-1)) := by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,← h1,Nat.add_comm (R-1),e]
    rw [heq,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm c R]
    cases j with
    | zero => simp only [digit,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    | succ j =>
      rw [digit,Nat.pow_succ,Nat.mul_comm (R^j),← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide +kernel),
        Nat.div_eq_of_lt hc,Nat.zero_add]
      exact ih _ h1.symm _ (by omega)


theorem flat_fits {c : Nat} (hc : c < H) : Fits (flat c) := by
  have hc' : c < R := Nat.lt_trans hc (by decide +kernel)
  have hl : flat c < R^(63*62) := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (many 64 (63*62)) (Nat.le_of_lt hc))
      (by decide +kernel : flat H < R^(63*62))
  intro i
  by_cases h : i < 63*62
  · rw [flat_eq _ hc' _ h]
    exact hc
  · have ht := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide +kernel) (show 63*62 ≤ i by omega))
    rw [digit,Nat.div_eq_of_lt ht,Nat.zero_mod]
    decide +kernel

theorem floor_bound {x c : Nat} {a : Table} (ha : Models x a) (h : nonnegative x c = true) :
    ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ a i j + (c:Int) := by
  intro i hi j hj
  have hn : i+63*j < 63*62 := by omega
  simp only [nonnegative,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hh := congrArg (fun t => digit t (i+63*j)) h.2
  change digit ((x + flat c) &&& flat (2^62)) (i+63*j) = digit (flat (2^62)) (i+63*j) at hh
  rw [digit_and,digit_add ha.1 (flat_fits h.1),
    flat_eq _ (Nat.lt_trans h.1 (by decide +kernel)) _ hn,flat_eq _ (by decide +kernel) _ hn] at hh
  have hb := Nat.and_le_left (n := digit x (i+63*j) + c) (m := 2^62)
  have he := ha.2 i hi j hj
  unfold offset at he
  omega


def raisedOne (n d : Nat) :=
  every (fun i => elevateSum n d (fun _ => 1) i (d+1) == (binom n d:Int)) (n+1)

theorem heights : raisedOne 62 10 = true ∧ raisedOne 69 8 = true ∧
    raisedOne 61 9 = true := by decide +kernel

def grant (credit : Method → Box → Nat) (m : Method) (b : Box) :=
  match m with
  | .simple => 0
  | _ => credit m b

def verify (credit : Method → Box → Nat) :=
  check (fun m b x => nonnegative x (grant credit m b))

end Stage8Universal.Core.Bisect
