import Stage7CClosure.PhaseArithmetic
import Stage7CClosure.FullKernel
import Stage7CClosure.Trig

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def val (n : ℤ) : ℝ := n / (unit:ℝ)
def Has (r : Box) (x : ℝ) : Prop := val r.lo ≤ x ∧ x ≤ val r.hi
theorem upos : 0 < (unit:ℝ) := by unfold unit; positivity
theorem unit_eq : (unit:ℝ) = 2^256 := by norm_num [unit]
theorem transport {r : Box} {x : ℝ} : Has r x ↔ Signed.Has r (x*2^128) := by
  have e (k : ℤ) : Signed.val k = val k * 2^128 := by norm_num [Signed.val,Signed.unit,val,unit]; ring
  simp only [Has,Signed.Has,e,mul_le_mul_iff_left₀ (show (0:ℝ)<2^128 by positivity)]

theorem point_has (n : ℤ) : Has (point n) (val n) := ⟨le_rfl,le_rfl⟩
theorem zero_has : Has (point 0) 0 := by simp [Has,point,Signed.point,val]
theorem one_has : Has one 1 := by simpa [one,val,upos.ne'] using point_has (unit:ℤ)

variable {a b : Box} {x y : ℝ}

theorem Has.add (h : Has a x) (g : Has b y) : Has (a.add b) (x+y) :=
  transport.mpr (by rw [add_mul]; exact (transport.mp h).add (transport.mp g))
theorem Has.sub (h : Has a x) (g : Has b y) : Has (a.sub b) (x-y) :=
  transport.mpr (by rw [sub_mul]; exact (transport.mp h).sub (transport.mp g))
theorem Has.neg (h : Has a x) : Has a.neg (-x) :=
  transport.mpr (by rw [neg_mul]; exact (transport.mp h).neg)
theorem Has.down {d : ℕ} (h : Has a x) (hd : 0 < d) : Has (a.down d) (x/d) :=
  transport.mpr (by rw [div_mul_eq_mul_div]; exact (transport.mp h).down hd)
theorem Has.scale (h : Has a x) (k : ℕ) : Has (a.scale k) (x*k) :=
  transport.mpr (by rw [mul_right_comm]; exact (transport.mp h).scale k)
theorem Has.weight (h : Has a x) (k : ℤ) : Has (Signed.weighted a k) (x*k) :=
  transport.mpr (by rw [mul_right_comm]; exact Signed.weighted_has (transport.mp h) k)
theorem Has.mul (h : Has a x) (g : Has b y) : Has (Phase.mul a b) (x*y) := by
  apply transport.mpr
  have he := ((transport.mp h).prod (transport.mp g)).down (d := unit) (by decide)
  refine Eq.mp (congrArg (Signed.Has _) ?_) he
  norm_num [Signed.unit,unit]
  ring

theorem Has.pow (h : Has a x) (n : ℕ) : Has (powers a n) (x^n) := by
  induction n with
  | zero => simpa [powers] using one_has
  | succ n ih => rw [powers,pow_succ]; exact ih.mul h

theorem Has.radius (h : Has a x) : |x| ≤ val a.radius := by
  have e (k : ℤ) : Signed.val k = val k * 2^128 := by norm_num [Signed.val,Signed.unit,val,unit]; ring
  have g := (transport.mp h).radius
  rwa [abs_mul,abs_of_pos (show (0:ℝ)<2^128 by positivity),e,
    mul_le_mul_iff_left₀ (show (0:ℝ)<2^128 by positivity)] at g

theorem Has.inflate {e : ℕ} (h : Has a x) (g : |y-x| ≤ val e) : Has (a.inflate e) y := by
  apply transport.mpr
  apply (transport.mp h).inflate
  rw [← sub_mul,abs_mul,abs_of_pos (show (0:ℝ)<2^128 by positivity)]
  exact (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by
    norm_num [Signed.val,Signed.unit,val,unit]; ring)

theorem down_div {d : ℤ} (hd : 0 < d) (k : ℤ) :
    val (k * unit / d) ≤ val k / val d := by
  have hu := upos
  have h0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : ((k * unit / d : ℤ) : ℝ) * d ≤ k * (unit:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (k * unit) hd.ne'
  unfold val
  field_simp
  linarith only [he]

theorem nonpos_left {u v w : ℝ} (hu : u ≤ 0) (hv : 0 < v) (hw : v ≤ w) :
    u/v ≤ u/w := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left (inv_anti₀ hv hw) hu

theorem Has.div (h : Has a x) (g : Has b y) (hd : 0 < b.lo) :
    Has (Phase.div a b) (x/y) := by
  have hl : 0 < val b.lo := div_pos (by exact_mod_cast hd) upos
  have hy := hl.trans_le g.1
  have hr := hy.trans_le g.2
  have hd' : 0 < b.hi := by exact_mod_cast (div_pos_iff_of_pos_right upos).mp hr
  constructor
  · unfold Phase.div
    dsimp only
    refine le_trans (down_div (by split <;> assumption) _) (le_trans ?_
      (div_le_div_of_nonneg_right h.1 hy.le))
    split
    · rename_i hx
      exact nonpos_left (div_nonpos_of_nonpos_of_nonneg
        (Int.cast_nonpos.mpr hx.le) upos.le) hl g.1
    · rename_i hx
      exact div_le_div_of_nonneg_left (div_nonneg
        (by exact_mod_cast (not_lt.mp hx)) upos.le) hy g.2
  · unfold Phase.div
    dsimp only
    have hs (j : ℤ) : val (-j) = -val j := by simp [val,neg_div]
    rw [hs, le_neg]
    refine le_trans ?_ (neg_le_neg (div_le_div_of_nonneg_right h.2 hy.le))
    rw [← neg_div,← hs]
    refine le_trans (down_div (by split <;> assumption) _) ?_
    rw [hs]
    split
    · rename_i hx
      exact div_le_div_of_nonneg_left (neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hx.le) upos.le)) hy g.2
    · rename_i hx
      exact nonpos_left (neg_nonpos.mpr
        (div_nonneg (by exact_mod_cast (not_lt.mp hx)) upos.le)) hl g.1

theorem sum_has {n : ℕ} {f : Fin n → ℝ} {F : ℕ → Box} (h : ∀ i, Has (F i.val) (f i)) :
    Has (Signed.sum F n) (∑ i, f i) :=
  transport.mpr (by rw [Finset.sum_mul]; exact Signed.has_sum (fun i => transport.mp (h i)))

theorem series_has {F : ℕ → Box} {f : ℕ → ℝ} (h : Has a x) (l n : ℕ)
    (hf : ∀ j, l ≤ j → j < l+n → Has (F j) (f j)) :
    Has (series a F l n) (∑ i : Fin n, f (l+i.val)*x^i.val) := by
  induction n generalizing l with
  | zero => simpa [series] using zero_has
  | succ n ih =>
    rw [series,Fin.sum_univ_succ,Fin.val_zero,Nat.add_zero,pow_zero,mul_one]
    have e := (hf l le_rfl (by omega)).add (h.mul (ih (l+1) (fun j _ _ => hf j (by omega) (by omega))))
    rw [Finset.mul_sum] at e
    refine Eq.mp (congrArg (Has _) ?_) e
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ,show l+1+i.val = l+(i.val+1) by omega]
    ring

end Stage7C.Phase
