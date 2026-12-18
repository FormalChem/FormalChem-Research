import Stage7CClosure.SignedInterval
import Stage7CClosure.Dyadic

noncomputable section
namespace Stage7C.Signed

def val (k : ℤ) : ℝ := k / (unit : ℝ)
def Has (a : Range) (x : ℝ) : Prop := val a.lo ≤ x ∧ x ≤ val a.hi

theorem upos : 0 < (unit : ℝ) := by unfold unit; positivity

variable {a b : Range} {x y : ℝ}

theorem point_has (k : ℤ) : Has (point k) (val k) := ⟨le_rfl, le_rfl⟩

theorem zero_has : Has (point 0) 0 := by simpa [val] using point_has 0

theorem Has.neg (h : Has a x) : Has a.neg (-x) := by
  simpa only [Has,Range.neg,val,Int.cast_neg,neg_div] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem Has.add (h : Has a x) (g : Has b y) : Has (a.add b) (x+y) := by
  simpa [Has,Range.add,val,add_div] using And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)

theorem Has.sub (h : Has a x) (g : Has b y) : Has (a.sub b) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem down_le (m : ℤ) {d : ℕ} (hd : 0 < d) :
    val (m / (d : ℤ)) ≤ val m / d := by
  unfold val
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ upos.le
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Int.ediv_mul_le m (Int.ofNat_ne_zero.mpr hd.ne')

theorem Has.down {d : ℕ} (h : Has a x) (hd : 0 < d) : Has (a.down d) (x / d) := by
  refine ⟨(down_le _ hd).trans (div_le_div_of_nonneg_right h.1 (by positivity)), ?_⟩
  have g := (down_le _ hd).trans (div_le_div_of_nonneg_right h.neg.1 (by positivity))
  simpa only [Range.down,Range.neg,val,Int.cast_neg,neg_div,neg_neg] using neg_le_neg g

theorem corners {p q r s z : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hr : r ≤ y) (hs : y ≤ s)
    (h1 : p*r ≤ z) (h2 : p*s ≤ z) (h3 : q*r ≤ z) (h4 : q*s ≤ z) : x*y ≤ z := by
  have row {v : ℝ} (l : v*r ≤ z) (u : v*s ≤ z) : v*y ≤ z := by
    rcases le_total 0 v with h | h
    · exact (mul_le_mul_of_nonneg_left hs h).trans u
    · exact (mul_le_mul_of_nonpos_left hr h).trans l
  rcases le_total 0 y with h | h
  · exact (mul_le_mul_of_nonneg_right hq h).trans (row h3 h4)
  · exact (mul_le_mul_of_nonpos_right hp h).trans (row h1 h2)

theorem Has.prod (h : Has a x) (g : Has b y) : Has (a.prod b) (x*y*unit) := by
  have hp := upos
  have e (p q : ℤ) : val (p*q) = val p * val q * unit := by
    unfold val; push_cast; field_simp
  have mn (p q : ℤ) : val (min p q) = min (val p) (val q) := by
    rw [val,Int.cast_min, ← min_div_div_right hp.le]; rfl
  have mx (p q : ℤ) : val (max p q) = max (val p) (val q) := by
    rw [val,Int.cast_max, ← max_div_div_right hp.le]; rfl
  simp only [Has,Range.prod,mn,mx,e, ← min_mul_of_nonneg _ _ hp.le, ← max_mul_of_nonneg _ _ hp.le]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hp.le
    apply neg_le_neg_iff.mp
    rw [← neg_mul]
    apply corners (neg_le_neg h.2) (neg_le_neg h.1) g.1 g.2 <;>
      simp only [neg_mul,neg_le_neg_iff]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  · apply mul_le_mul_of_nonneg_right _ hp.le
    apply corners h.1 h.2 g.1 g.2
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

theorem Has.mul (h : Has a x) (g : Has b y) : Has (a.mul b) (x*y) := by
  simpa only [Range.mul,mul_div_cancel_right₀ _ upos.ne'] using
    (h.prod g).down (show 0 < unit by decide)

theorem Has.scale (h : Has a x) (k : ℕ) : Has (a.scale k) (x*k) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  simpa only [Has,Range.scale,val,Int.cast_mul,Int.cast_natCast,div_mul_eq_mul_div] using
    And.intro (mul_le_mul_of_nonneg_right h.1 hk) (mul_le_mul_of_nonneg_right h.2 hk)

theorem Has.inflate {e : ℕ} (h : Has a x) (g : |y-x| ≤ val e) : Has (a.inflate e) y := by
  have he := abs_le.mp g
  simp only [Has,Range.inflate,val,Int.cast_add,Int.cast_sub,add_div,sub_div]
  unfold Has val at h
  unfold val at he
  constructor <;> linarith

theorem Has.radius (h : Has a x) : |x| ≤ val a.radius := by
  have f (k : ℤ) : |val k| = val k.natAbs := by
    simp [val,abs_div,abs_of_pos upos]
  have u : val a.radius = max |val a.lo| |val a.hi| := by
    rw [f,f,Range.radius,val,val,val,Int.cast_natCast,Nat.cast_max,Int.cast_natCast,
      Int.cast_natCast,max_div_div_right upos.le]
  rw [u]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h.1),
    h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem has_sum {n : ℕ} {f : Fin n → ℝ} {F : ℕ → Range}
    (h : ∀ i, Has (F i.val) (f i)) : Has (sum F n) (∑ i, f i) := by
  induction n with
  | zero => simpa [sum] using zero_has
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (f := fun i => f i.castSucc) (fun i => h i.castSucc)).add (h (Fin.last n))

end Stage7C.Signed
