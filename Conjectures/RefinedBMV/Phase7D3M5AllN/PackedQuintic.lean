import SourceSupport
import Slot

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 2200000

/-- A sparse entry with a polynomial in the real parameter as coefficient. -/
structure Entry where
  powers : Powers
  coeff : Form

def Entry.neg (t : Entry) : Entry := ⟨t.powers, .neg t.coeff⟩

noncomputable def Entry.value (f : Format) (M s v w : ℝ) (e : Entry) :=
  e.coeff.val f ⟨M,0⟩ * e.powers.eval s v w

noncomputable def value (f : Format) (M s v w : ℝ) (l : List Entry) :=
  (l.map (Entry.value f M s v w)).sum

theorem value_append (f : Format) (M s v w : ℝ) (a b : List Entry) :
    value f M s v w (a++b) = value f M s v w a + value f M s v w b := by
  simp [value]

theorem value_neg (f : Format) (M s v w : ℝ) (a : List Entry) :
    value f M s v w (a.map Entry.neg) = -value f M s v w a := by
  induction a with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value, List.map_cons,List.sum_cons] at *
    rw [ih]
    simp [Entry.neg, Entry.value, Form.val, add_comm]

def lane (d : Powers) := d.s+6*(d.v+6*d.w)
def powersAt (i : ℕ) : Powers := ⟨i%6,i/6%6,i/36⟩

noncomputable def moment (f : Format) (M s v w : ℝ) (k : ℕ) :=
  M^(k%f.stride) * (powersAt (k/f.stride)).eval s v w

def Entry.ok (f : Format) (e : Entry) : Bool :=
  let d := (e.coeff.run f).d
  d.x < f.stride && d.y == 0 && e.powers.s < 6 && e.powers.v < 6 && e.powers.w < 6

def Entry.encode (f : Format) (e : Entry) : ℤ :=
  (e.coeff.run f).raw * ((f.base^(f.stride * lane e.powers):ℕ):ℤ)

private theorem shifted (f : Format) (M s v w : ℝ) {p : Powers} {d : Exponents}
    {h : ℕ} {z : ℤ} {u : ℝ} (hs : p.s < 6) (hv : p.v < 6) (hw : p.w < 6)
    (e : Sound f.stride f.base ⟨M,0⟩ d h z u) (hx : d.x < f.stride) (hy : d.y = 0) :
    Expansion f.base (moment f M s v w) (f.stride*216) h
      (z*((f.base^(f.stride*lane p):ℕ):ℤ)) (u * p.eval s v w) := by
  induction e with
  | mono d c =>
    have hk : lane p < 216 := by unfold lane; omega
    have he : powersAt (lane p) = p := by
      cases p
      simp only [powersAt, lane, Powers.mk.injEq] at *
      omega
    have hk' : d.x + f.stride*lane p < f.stride*216 := by
      have h1 := Nat.mul_le_mul_left f.stride hk
      rw [Nat.mul_succ] at h1
      omega
    have h0 := Expansion.mono (B:=f.base) (f:=moment f M s v w) c _ hk'
    have hp : 0 < f.stride := by omega
    simpa only [Exponents.key, hy, mul_zero, add_zero, mon, pow_zero, mul_one, moment,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hx, zero_add, he, Nat.cast_pow, pow_add, mul_assoc] using h0
  | add _ _ ih jh =>
    rw [add_mul,add_mul]
    exact .add (ih hx hy) (jh hx hy)
  | weaken _ hd hh ih =>
    unfold Within at hd
    exact .bound (ih (by omega) (by omega)) hh

def mass (f : Format) (l : List Entry) := (l.map fun e => (e.coeff.run f).mass).sum
def encode (f : Format) (l : List Entry) := (l.map (Entry.encode f)).sum

theorem encode_sound (f : Format) (M s v w : ℝ) (l : List Entry)
    (h : l.all (Entry.ok f) = true) :
    Expansion f.base (moment f M s v w) (f.stride*216) (mass f l)
      (encode f l) (value f M s v w l) := by
  induction l with
  | nil => exact .zero
  | cons e es ih =>
    simp only [List.all_cons, Entry.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,hs⟩,hv⟩,hw⟩,ht⟩ := h
    simp only [mass, encode, value, List.map_cons, List.sum_cons]
    exact .add (shifted f M s v w hs hv hw (e.coeff.run_sound f ⟨M,0⟩) hx hy) (ih ht)

def zeroCheck (f : Format) (l : List Entry) :=
  l.all (Entry.ok f) && mass f l < f.base && encode f l == 0

theorem zeroCheck_sound (f : Format) (M s v w : ℝ) {l : List Entry}
    (h : zeroCheck f l = true) : value f M s v w l = 0 := by
  simp only [zeroCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (encode_sound f M s v w l h.1.1).unique h.1.2 h.2

end RefinedBMV.Phase7H.Newton.Code
