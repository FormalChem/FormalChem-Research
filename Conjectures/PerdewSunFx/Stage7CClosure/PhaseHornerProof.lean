import Stage7CClosure.PhaseHorner
import Stage7CClosure.PhaseBounds

noncomputable section
namespace Stage7C.Phase.Horner
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem growth (k : ℕ) : bias (k+1) = bias k * 1024 := by
  have eq (i : ℕ) : bias i = 2^(320+10*i) := by
    change (1:ℕ) <<< (320+10*i) = _
    rw [Nat.shiftLeft_eq,one_mul]
  rw [eq,eq,show 320+10*(k+1) = 320+10*k+10 by omega,pow_add]
  rfl

theorem minimum (k : ℕ) : bias 0 ≤ bias k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [growth]; omega

def pick (a b k z : ℕ) := if bias k ≤ z then a else b

theorem step_eq {a b : ℕ} (ha : a ≤ 512*unit) (hb : b ≤ 512*unit)
    (k z : ℕ) {c : ℤ} (hc : c.natAbs ≤ bias 0) (up : Bool) :
    (step a b (bias k) (code k c up) z : ℤ) - bias (k+1) =
      c + ((pick a b k z : ℤ) * ((z:ℤ)-bias k) + (if up then (unit:ℤ)-1 else 0)) / unit := by
  let t := pick a b k z
  have ht : t ≤ 512*unit := by unfold t pick; split <;> assumption
  have hu : 0 < unit := by decide
  have hm := minimum k
  have hg := growth k
  have h0 : (0:ℤ) ≤ bias (k+1) + c := by omega
  have hv : t * bias k ≤ code k c up + t*z := by
    have hh : 512 * bias k ≤ (bias (k+1)+c).toNat := by omega
    have hn := Nat.mul_le_mul_right unit hh
    have ht' := Nat.mul_le_mul_right (bias k) ht
    rw [show 512 * unit * bias k = 512 * bias k * unit by ring] at ht'
    exact (ht'.trans hn).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have e : step a b (bias k) (code k c up) z =
      (code k c up + t*z - t*bias k)/unit := by
    simp only [step, Nat.ble_eq]
    exact Nat.shiftRight_eq_div_pow _ _
  have hq : (0:ℤ) < unit := by exact_mod_cast hu
  have hcast : (↑(code k c up + t*z - t*bias k:ℕ) : ℤ) =
      ((bias (k+1):ℤ)+c)*unit + (t*((z:ℤ)-bias k) + if up then (unit:ℤ)-1 else 0) := by
    rw [Nat.cast_sub hv,Nat.cast_add]
    change (↑((bias (k+1)+c).toNat*unit + if up then unit-1 else 0:ℕ):ℤ) + _ - _ = _
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg h0,Nat.cast_mul,Nat.cast_mul]
    cases up <;> simp only [ite_true,Bool.false_eq_true,ite_false,Nat.cast_sub hu,
      Nat.cast_one,Nat.cast_zero] <;> ring
  rw [e,Int.natCast_ediv,hcast,Int.mul_add_ediv_right _ _ hq.ne']
  unfold t
  ring

theorem ceil (x : ℤ) : (x + ((unit:ℤ)-1)) / unit = -((-x)/(unit:ℤ)) := by
  unfold unit
  norm_num
  omega

theorem ends {x y : Box} (h0 : 0 ≤ x.lo) (hx : x.lo ≤ x.hi) (hy : y.lo ≤ y.hi) :
    (x.prod y).lo = (if 0 ≤ y.lo then x.lo else x.hi) * y.lo ∧
    (x.prod y).hi = (if 0 ≤ y.hi then x.hi else x.lo) * y.hi := by
  have hl := mul_le_mul_of_nonneg_left hy h0
  have hr := mul_le_mul_of_nonneg_left hy (h0.trans hx)
  rw [Signed.Range.prod]
  dsimp only
  rw [min_eq_left hl,min_eq_left hr,max_eq_right hl,max_eq_right hr]
  constructor
  · split
    · exact min_eq_left (mul_le_mul_of_nonneg_right hx (by assumption))
    · exact min_eq_right (mul_le_mul_of_nonpos_right hx (not_le.mp (by assumption)).le)
  · split
    · exact max_eq_right (mul_le_mul_of_nonneg_right hx (by assumption))
    · exact max_eq_left (mul_le_mul_of_nonpos_right hx (not_le.mp (by assumption)).le)

theorem agree {x : Box} {f : ℕ → Box} {r : ℝ} {v : ℕ → ℝ}
    (hx : Has x r) (h0 : 0 ≤ x.lo) (h1 : x.lo ≤ x.hi) (h2 : x.hi ≤ 512*(unit:ℤ))
    (s n : ℕ) (hf : ∀ j, s ≤ j → j < s+n → Has (f j) (v j))
    (hc : ∀ j, s ≤ j → j < s+n → (f j).radius ≤ bias 0) :
    (bound x.lo.toNat x.hi.toNat (lower f) s n : ℤ) - bias n = (series x f s n).lo ∧
    (bound x.hi.toNat x.lo.toNat (upper f) s n : ℤ) - bias n = (series x f s n).hi := by
  induction n generalizing s with
  | zero => simp [bound,series,point,Signed.point]
  | succ n ih =>
    have h0' := h0.trans h1
    have ha : x.lo.toNat ≤ 512*unit := by omega
    have hb : x.hi.toNat ≤ 512*unit := by omega
    have hh : ∀ j, s+1 ≤ j → j < s+1+n → Has (f j) (v j) :=
      fun j _ _ => hf j (by omega) (by omega)
    obtain ⟨hl,hr⟩ := ih (s+1) hh (fun j _ _ => hc j (by omega) (by omega))
    have hs := series_has hx (s+1) n hh
    have he := hs.1.trans hs.2
    rw [val,val,div_le_div_iff_of_pos_right upos,Int.cast_le] at he
    have hp := ends h0 h1 he
    have h := hc s le_rfl (by omega)
    rw [Signed.Range.radius,max_le_iff] at h
    rw [bound,bound,lower,upper,step_eq ha hb _ _ h.1,step_eq hb ha _ _ h.2,series]
    have chose (l r z : ℕ) (w : ℤ) (hw : (z:ℤ) - bias n = w) :
        (pick l r n z : ℤ) = if 0 ≤ w then (l:ℤ) else r := by
      unfold pick
      split <;> split <;> first | rfl | omega
    rw [chose _ _ _ _ hl,chose _ _ _ _ hr,hl,hr,Int.toNat_of_nonneg h0,Int.toNat_of_nonneg h0',
      ← hp.1,← hp.2]
    simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,ceil,Signed.Range.add,
      Phase.mul,Signed.Range.down,and_self]

theorem correct {x : Box} {f : ℕ → Box} {v : ℕ → ℝ} {r : ℝ} {n : ℕ}
    (hx : Has x r) (hf : ∀ j < n, Has (f j) (v j)) :
    eval x f n = series x f 0 n := by
  unfold eval
  split
  · rename_i hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    have h := agree (f := f) (v := v) hx hv.1.1.1 hv.1.1.2 hv.1.2 0 n
      (fun j _ hj => hf j (by simpa using hj))
      (fun _ _ hj => of_decide_eq_true (each_lt hv.2 (by simpa using hj)))
    rw [run]
    simp only [fixed_eq,h.1,h.2]
  · rfl

end Stage7C.Phase.Horner
