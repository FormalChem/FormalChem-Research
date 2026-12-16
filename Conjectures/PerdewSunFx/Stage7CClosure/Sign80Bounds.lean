import Stage7CClosure.Sign80Arithmetic
import Stage7CClosure.PhaseDecay

noncomputable section
namespace Stage7C.Sign80
open Phase
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def val80 (n : ℤ) : ℝ := n / (unit80:ℝ)
def Holds (r : Box) (x : ℝ) : Prop := val80 r.lo ≤ x ∧ x ≤ val80 r.hi
theorem pos80 : 0 < (unit80:ℝ) := by norm_num [unit80]

theorem transport80 {r : Box} {x : ℝ} : Holds r x ↔ Signed.Has r (x/2^48) := by
  have e (k : ℤ) : Signed.val k = val80 k / 2^48 := by
    norm_num [Signed.val,Signed.unit,val80,unit80]; ring
  simp only [Holds,Signed.Has,e,div_le_div_iff_of_pos_right (show (0:ℝ)<2^48 by positivity)]

theorem narrow_has {r : Box} {x : ℝ} (h : Has r x) : Holds (narrow r) x := by
  have hw := h.down (by decide : 0 < shift)
  have e (k : ℤ) : val k = val80 k / (shift:ℝ) := by
    norm_num [val,val80,unit80,unit,shift]; ring
  simpa only [Has,Holds,narrow,e,div_le_div_iff_of_pos_right (show (0:ℝ)<shift by norm_num [shift])]
    using hw

theorem wide_has {r : Box} {x : ℝ} (h : Holds r x) : Has (r.scale shift) x := by
  have e (k : ℤ) : val (k*shift) = val80 k := by
    norm_num [val,val80,unit80,unit,shift]; ring
  simpa only [Has,Holds,Signed.Range.scale,e] using h

theorem zero80 : Holds (point 0) 0 := by simp [Holds,point,Signed.point,val80]
theorem one80 : Holds (point unit80) 1 := by simp [Holds,point,Signed.point,val80,pos80.ne']

variable {a b : Box} {x y : ℝ}

theorem Holds.add (h : Holds a x) (g : Holds b y) : Holds (a.add b) (x+y) :=
  transport80.mpr (by rw [add_div]; exact (transport80.mp h).add (transport80.mp g))
theorem Holds.sub (h : Holds a x) (g : Holds b y) : Holds (a.sub b) (x-y) :=
  transport80.mpr (by rw [sub_div]; exact (transport80.mp h).sub (transport80.mp g))
theorem Holds.scale (h : Holds a x) (k : ℕ) : Holds (a.scale k) (x*k) :=
  transport80.mpr (by rw [mul_div_right_comm]; exact (transport80.mp h).scale k)
theorem Holds.mul (h : Holds a x) (g : Holds b y) : Holds (mul80 a b) (x*y) := by
  apply transport80.mpr
  have he := ((transport80.mp h).prod (transport80.mp g)).down (d := unit80) (by decide)
  refine Eq.mp (congrArg (Signed.Has _) ?_) he
  norm_num [Signed.unit,unit80]
  ring

theorem Holds.radius (h : Holds a x) : |x| ≤ val80 a.radius := by
  have e (k : ℤ) : Signed.val k = val80 k / 2^48 := by
    norm_num [Signed.val,Signed.unit,val80,unit80]; ring
  have g := (transport80.mp h).radius
  rwa [abs_div,abs_of_pos (show (0:ℝ)<2^48 by positivity),e,
    div_le_div_iff_of_pos_right (show (0:ℝ)<2^48 by positivity)] at g

theorem Holds.inflate {e : ℕ} (h : Holds a x) (g : |y-x| ≤ val80 e) :
    Holds (a.inflate e) y := by
  apply transport80.mpr
  apply (transport80.mp h).inflate
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ)<2^48 by positivity)]
  exact (div_le_div_of_nonneg_right g (by positivity : (0:ℝ) ≤ 2^48)).trans_eq (by
    norm_num [Signed.val,Signed.unit,val80,unit80]; ring)

theorem tail64_le : Real.exp (-64) ≤ realUnit tail64 := by
  have e : Has (point (64 * (unit:ℤ))) 64 := by
    norm_num [Has,point,Signed.point,val,unit]
  rw [realUnit_val]
  exact ((exp_has e (by norm_num)).toNat (Real.exp_pos _).le).2

theorem exp80_has (h : Holds a x) (hx : 0 ≤ x) : Holds (exp80 a) (Real.exp (-x)) := by
  unfold exp80
  split
  · rename_i hh
    have hp : 64 ≤ x := le_trans ((le_div_iff₀ pos80).mpr (by exact_mod_cast hh)) h.1
    refine ⟨by simpa [val80] using (Real.exp_pos (-x)).le,
      (Real.exp_le_exp.mpr (neg_le_neg hp)).trans (tail64_le.trans ?_)⟩
    rw [realUnit,val80,div_le_div_iff₀ upos pos80]
    change (tail64:ℝ) * unit80 ≤ ((1:ℤ):ℝ) * unit
    exact_mod_cast (show tail64 * unit80 ≤ 1 * unit by decide +kernel)
  · exact narrow_has (exp_has (wide_has h) hx)

theorem sum_has {n : ℕ} {f : Fin n → ℝ} {F : ℕ → Box} (h : ∀ i, Holds (F i.val) (f i)) :
    Holds (Signed.sum F n) (∑ i, f i) :=
  transport80.mpr (by rw [Finset.sum_div]; exact Signed.has_sum (fun i => transport80.mp (h i)))

theorem series_has {F : ℕ → Box} {f : ℕ → ℝ} (h : Holds a x) (l n : ℕ)
    (hf : ∀ j, l ≤ j → j < l+n → Holds (F j) (f j)) :
    Holds (series80 a F l n) (∑ i : Fin n, f (l+i.val)*x^i.val) := by
  induction n generalizing l with
  | zero => simpa [series80] using zero80
  | succ n ih =>
    rw [series80,Fin.sum_univ_succ,Fin.val_zero,Nat.add_zero,pow_zero,mul_one]
    have e := (hf l le_rfl (by omega)).add (h.mul (ih (l+1) (fun j _ _ => hf j (by omega) (by omega))))
    rw [Finset.mul_sum] at e
    refine Eq.mp (congrArg (Holds _) ?_) e
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ,show l+1+i.val = l+(i.val+1) by omega]
    ring

end Stage7C.Sign80
