import EnvelopeCore
import DirectBridge

namespace RefinedBMV.Phase7H.Envelope
noncomputable section
set_option maxHeartbeats 1600000

def Brackets (d x lo hi : ℝ) : Prop := lo ≤ d*x ∧ d*x ≤ hi

theorem val_times (f : Format) (i : Coord) (n : ℕ) (a : Form) :
    (Form.times n a).val f i = n * a.val f i := rfl
theorem val_add (f : Format) (i : Coord) (a b : Form) :
    (a+b).val f i = a.val f i + b.val f i := rfl
theorem val_sub (f : Format) (i : Coord) (a b : Form) :
    (a-b).val f i = a.val f i - b.val f i := rfl
theorem val_mul (f : Format) (i : Coord) (a b : Form) :
    (a*b).val f i = a.val f i * b.val f i := rfl
theorem val_pow (f : Format) (i : Coord) (a : Form) (n : ℕ) :
    (a^n).val f i = a.val f i ^ n := rfl

private theorem certified {k : ℕ} (hk : 1 ≤ k) (hu : k < 5) :
    let t := (rootsX^5 - 1 : Form)
    let a := bracket t k
    let b := Form.times den (rootsX^(25+k))
    let f : Format := ⟨31,1,80⟩
    (b-a.lo).check f = true ∧ (a.hi-b).check f = true := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel

theorem bracket_val {k : ℕ} (hk : 1 ≤ k) (hu : k < 5) {x : ℝ} (hx : 1 ≤ x)
    (f : Format) (i : Coord) (t : Form) (ht : t.val f i = x^5 - 1) :
    Brackets den (x^(25+k)) ((bracket t k).lo.val f i) ((bracket t k).hi.val f i) := by
  let j : Coord := ⟨x-1,0⟩
  have hj : j.Valid := ⟨sub_nonneg.mpr hx,le_rfl⟩
  let g : Format := ⟨31,1,80⟩
  obtain ⟨hl,hr⟩ := certified hk hu
  have hl' := Form.check_sound g _ hl j hj
  have hr' := Form.check_sound g _ hr j hj
  have h : rootsX.val g j = x := by simp [rootsX, Form.val, j]
  simp only [val_sub, Form.val, val_pow, h, sub_nonneg] at hl' hr'
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simpa only [Brackets, bracket, pair, val_add, val_pow, Form.val, ht, val_sub, h, Nat.cast_one]
      using And.intro hl' hr'

theorem bounds_val {m : ℕ} (hm : m = 0 ∨ 25 ≤ m) {x : ℝ} (hx : 1 ≤ x)
    (f : Format) (i : Coord) (t : Form) (ht : t.val f i = x^5 - 1) :
    Brackets den (x^m) ((bounds t m).lo.val f i) ((bounds t m).hi.val f i) := by
  have e : (t+1).val f i = x^5 := by
    change t.val f i + ((1:ℕ):ℝ) = x^5
    rw [ht, Nat.cast_one, sub_add_cancel]
  by_cases h : m%5 = 0
  · simp only [bounds, h, ite_true, Brackets, val_times, val_pow, e, ← pow_mul,
      show 5*(m/5) = m by omega, le_refl, and_self]
  have he : 5*(m/5-5)+(25+m%5) = m := by omega
  have hp : 0 ≤ (x^5)^(m/5-5) := by positivity
  have h' := bracket_val (k:=m%5) (by omega) (by omega) hx f i t ht
  simp only [bounds, h, ite_false, val_mul, val_pow, e, Brackets]
  rw [show (den:ℝ)*x^m = (x^5)^(m/5-5)*(den*x^(25+m%5)) by
    rw [mul_left_comm, ← pow_mul, ← pow_add, he]]
  exact ⟨mul_le_mul_of_nonneg_left h'.1 hp, mul_le_mul_of_nonneg_left h'.2 hp⟩

def upper (f : Format) (i : Coord) (t : Form) (n a : ℕ) :=
  (bounds t (a*n)).hi.val f i

def error (f : Format) (i : Coord) (t : Form) (n : ℕ) (x : ℝ) (a : ℕ) :=
  upper f i t n a - den * x^(a*n)

theorem error_nonneg {n : ℕ} (hn : 25 ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (f : Format) (i : Coord) (t : Form) (ht : t.val f i = x^5 - 1) (a : ℕ) :
    0 ≤ error f i t n x a ∧
    error f i t n x a ≤ upper f i t n a - (bounds t (a*n)).lo.val f i := by
  have hm : a*n = 0 ∨ 25 ≤ a*n := by
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    · exact Or.inr (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨hl,hu⟩ := bounds_val hm hx f i t ht
  exact ⟨sub_nonneg.mpr hu,sub_le_sub_left hl _⟩

end
end RefinedBMV.Phase7H.Envelope
