module

public import FormalChemResearch.RefinedBMV.Stream.Code
public import FormalChemResearch.RefinedBMV.Tail.Panel

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Newton Sweep

def gaps (p : Code) (step : ℕ) : ℕ → Code
  | 0 => p
  | d+1 => sub (shift step (gaps p step d)) (gaps p step d)

def risingCode (p : Code) (l : ℕ) : ℕ → Code
  | 0 => p
  | d+1 => add (shift 1 (risingCode p l d)) (scale (l+d+1:ℕ) (risingCode p l d))

def key (n x y : ℕ) := n + 10*x + 1080*y
def ix (d m : ℕ) := node (m/d) (m%d)

def valid (n : ℕ) (z : Block) :=
  decide (n+z.d < 10 ∧ z.x < 6 ∧ z.b+z.h+z.g+z.a < 18 ∧ z.k+z.g+z.b < 14)

def encode (n : ℕ) (z : Block) :=
  let p := gaps (gaps (gaps unitCode 10 z.a) 1080 z.b) 1090 z.g
  shift (key n (18*z.x+z.b+z.h) (14*z.y+z.k))
    (scale (z.coeff*(24/z.d.factorial:ℕ)) (risingCode p z.l z.d))

noncomputable section

def At (f : ℕ → ℝ) (p : Code) (k : ℕ) (a : ℝ) := ∃ u, Rep f p u ∧ u k = a

variable {f : ℕ → ℝ} {p q : Code} {k : ℕ} {a b : ℝ}

theorem At.plus (h : At f p k a) (g : At f q k b) : At f (add p q) k (a+b) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,g,rfl⟩ := g
  exact ⟨_,h.plus g,rfl⟩

theorem At.minus (h : At f p k a) (g : At f q k b) : At f (sub p q) k (a-b) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,g,rfl⟩ := g
  exact ⟨_,h.minus g,rfl⟩

theorem At.scaled (h : At f p k a) (c : ℤ) : At f (scale c p) k (c*a) := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.scaled c,rfl⟩

theorem At.move {d : ℕ} (h : At f p (k+d) a) : At f (shift d p) k a := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.shifted d,rfl⟩

theorem At.delta {step d : ℕ} {v : ℕ → ℝ}
    (h : ∀ r ≤ d, At f p (k+step*r) (v r)) :
    At f (gaps p step d) k (Sweep.delta v d 0) := by
  suffices ∀ t j, j+t ≤ d →
      At f (gaps p step t) (k+step*j) (Sweep.delta v t j) by
    simpa using this d 0 (by simp)
  intro t
  induction t with
  | zero => exact fun j hj => h j hj
  | succ t ih =>
    intro j hj
    rw [gaps,Sweep.delta]
    apply At.minus _ (ih j (by omega))
    apply At.move
    rw [add_assoc,← Nat.mul_succ]
    exact ih (j+1) (by omega)

theorem At.rise {n l d : ℕ} {N a : ℝ}
    (h : ∀ r ≤ d, At f p (k+r) (N^(n+r)*a)) :
    At f (risingCode p l d) k (N^n * Clearing.rising (N+l) d * a) := by
  induction d generalizing n k with
  | zero => simpa [risingCode,Clearing.rising] using h 0 le_rfl
  | succ d ih =>
    have g := ih (n := n+1) (k := k+1) (fun r hr => by
      rw [add_assoc,add_assoc]
      exact h (1+r) (by omega))
    have u := ih (n := n) (k := k) (fun r hr => h r (by omega))
    rw [risingCode,Clearing.rising]
    convert (At.move (k := k) (d := 1) g).plus (u.scaled (l+d+1:ℕ)) using 1
    push_cast
    ring

def readKey (N : ℝ) (X Y : ℕ → ℝ) (k : ℕ) := N^(k%10) * X (k/10%108) * Y (k/1080)

theorem read_key (N : ℝ) (X Y : ℕ → ℝ) {n x y : ℕ} (hn : n < 10) (hx : x < 108) :
    At (readKey N X Y) unitCode (key n x y) (N^n * X x * Y y) := by
  refine ⟨_,origin _,?_⟩
  simp only [readKey,key]
  congr 3 <;> omega

theorem gap_value (N : ℝ) (X Y : ℕ → ℝ) {n x y a b g : ℕ}
    (hn : n < 10) (hx : x+g+a < 108) :
    At (readKey N X Y) (gaps (gaps (gaps unitCode 10 a) 1080 b) 1090 g) (key n x y)
      (N^n * Sweep.delta (fun r => Sweep.delta (fun t => X (x+r+t)) a 0 *
        Sweep.delta (fun t => Y (y+r+t)) b 0) g 0) := by
  have lin (v : ℕ → ℝ) (d i : ℕ) (c : ℝ) :
      c * Sweep.delta v d i = Sweep.delta (fun t => c * v t) d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => rw [Sweep.delta,mul_sub,ih,ih,Sweep.delta]
  rw [lin]
  apply At.delta
  intro r hr
  rw [← mul_assoc,lin]
  apply At.delta
  intro t ht
  rw [mul_right_comm,lin]
  apply At.delta
  intro u hu
  rw [show key n x y + 1090*r + 1080*t + 10*u = key n (x+r+u) (y+r+t) by unfold key; omega,
    mul_right_comm]
  exact read_key _ _ _ hn (by omega)


def axisFn (M : ℝ) (xs : Axis) (i d x : ℕ) :=
  pivot (value M (ix d x)) (xs.map (value M)) i

def lookup (M : ℝ) (xs ys : Axis) (i j : ℕ) :=
  readKey (51+M) (axisFn M xs i 18) (axisFn M ys j 14)

theorem delta_local {p q : ℕ → ℝ} {d j : ℕ} (h : ∀ r, j ≤ r → r ≤ j+d → p r = q r) :
    Sweep.delta p d j = Sweep.delta q d j := by
  induction d generalizing j with
  | zero => exact h j le_rfl le_rfl
  | succ d ih =>
    rw [Sweep.delta,Sweep.delta,ih (j := j+1) (fun r h₁ h₂ => h r (by omega) (by omega)),
      ih (j := j) (fun r h₁ h₂ => h r h₁ (by omega))]

theorem wing_at (M : ℝ) (xs : Axis) (i m x d j : ℕ) (h : j+d < m) :
    Sweep.delta (fun t => axisFn M xs i m (m*x+j+t)) d 0 = wing M xs i x d j := by
  have w (p : ℕ → ℝ) (k l : ℕ) : Sweep.delta (fun t => p (j+t)) k l =
      Sweep.delta p k (j+l) := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih => rw [Sweep.delta,Sweep.delta,ih,ih,add_assoc]
  unfold wing
  rw [← Nat.add_zero j,← w]
  apply delta_local
  intro r _ hr
  have lt : j+r < m := by omega
  simp only [axisFn,ix,add_assoc,Nat.mul_add_div (by omega : 0 < m),
    Nat.div_eq_of_lt lt,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,add_zero]

theorem decode_block (M : ℝ) (xs ys : Axis) (i j n : ℕ) (z : Block)
    (ok : valid n z = true) :
    At (lookup M xs ys i j) (encode n z) 0 ((51+M)^n * slice M xs ys i j z) := by
  obtain ⟨hn,hx,ha,hb⟩ := of_decide_eq_true ok
  let P := gaps (gaps (gaps unitCode 10 z.a) 1080 z.b) 1090 z.g
  have g (r : ℕ) (hr : r ≤ z.d) :
      At (lookup M xs ys i j) P (key n (18*z.x+z.b+z.h) (14*z.y+z.k)+r)
        ((51+M)^(n+r) * Sweep.delta (fun t =>
          wing M xs i z.x z.a (z.b+z.h+t) * wing M ys j z.y z.b (z.k+t)) z.g 0) := by
    rw [show key n (18*z.x+z.b+z.h) (14*z.y+z.k)+r =
      key (n+r) (18*z.x+(z.b+z.h)) (14*z.y+z.k) by unfold key; omega]
    convert gap_value (51+M) (axisFn M xs i 18) (axisFn M ys j 14)
      (n := n+r) (x := 18*z.x+(z.b+z.h)) (y := 14*z.y+z.k) (a := z.a) (b := z.b)
      (g := z.g) (by omega) (by omega) using 1
    · rfl
    apply congrArg ((51+M)^(n+r) * ·)
    apply delta_local
    intro t _ ht
    rw [add_assoc (18*z.x),add_assoc (14*z.y),wing_at _ _ _ _ _ _ _ (by omega),
      wing_at _ _ _ _ _ _ _ (by omega)]
  have u := (At.rise (l := z.l) g).scaled (z.coeff*(24/z.d.factorial:ℕ))
  unfold encode
  apply At.move
  rw [zero_add]
  convert u using 1
  unfold slice factor
  simp only [Int.cast_mul,Int.cast_natCast]
  ring

end
end FormalChemResearch.RefinedBMV.Stream
