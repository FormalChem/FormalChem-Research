import Stage7CClosure.Sign80Bounds
import Stage7CClosure.PhaseHornerProof

noncomputable section
namespace Stage7C.Sign80.Horner80
open Phase
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem growth (k : ℕ) : bias (k+1) = bias k * 256 := by
  have eq (i : ℕ) : bias i = 2^(96+8*i) := by
    change (1:ℕ) <<< (96+8*i) = _
    rw [Nat.shiftLeft_eq,one_mul]
  rw [eq,eq,show 96+8*(k+1) = 96+8*k+8 by omega,pow_add]
  rfl

theorem minimum (k : ℕ) : bias 0 ≤ bias k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [growth]; omega

def pick (a b k z : ℕ) := if bias k ≤ z then a else b

theorem step_eq {a b : ℕ} (ha : a ≤ 128*unit80) (hb : b ≤ 128*unit80)
    (k z : ℕ) {c : ℤ} (hc : c.natAbs ≤ bias 0) (up : Bool) :
    (step a b (bias k) (code k c up) z : ℤ) - bias (k+1) =
      c + ((pick a b k z : ℤ) * ((z:ℤ)-bias k) + (if up then (unit80:ℤ)-1 else 0)) / unit80 := by
  let t := pick a b k z
  have ht : t ≤ 128*unit80 := by unfold t pick; split <;> assumption
  have hu : 0 < unit80 := by decide
  have hm := minimum k
  have hg := growth k
  have h0 : (0:ℤ) ≤ bias (k+1) + c := by omega
  have hv : t * bias k ≤ code k c up + t*z := by
    have hh : 128 * bias k ≤ (bias (k+1)+c).toNat := by omega
    have hn := Nat.mul_le_mul_right unit80 hh
    have ht' := Nat.mul_le_mul_right (bias k) ht
    rw [show 128 * unit80 * bias k = 128 * bias k * unit80 by ring] at ht'
    exact (ht'.trans hn).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have e : step a b (bias k) (code k c up) z =
      (code k c up + t*z - t*bias k)/unit80 := by
    simp only [step, Nat.ble_eq]
    exact Nat.shiftRight_eq_div_pow _ _
  have hq : (0:ℤ) < unit80 := by exact_mod_cast hu
  have hcast : (↑(code k c up + t*z - t*bias k:ℕ) : ℤ) =
      ((bias (k+1):ℤ)+c)*unit80 + (t*((z:ℤ)-bias k) + if up then (unit80:ℤ)-1 else 0) := by
    rw [Nat.cast_sub hv,Nat.cast_add]
    change (↑((bias (k+1)+c).toNat*unit80 + if up then unit80-1 else 0:ℕ):ℤ) + _ - _ = _
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg h0,Nat.cast_mul,Nat.cast_mul]
    cases up <;> simp only [ite_true,Bool.false_eq_true,ite_false,Nat.cast_sub hu,
      Nat.cast_one,Nat.cast_zero] <;> ring
  rw [e,Int.natCast_ediv,hcast,Int.mul_add_ediv_right _ _ hq.ne']
  unfold t
  ring

theorem ceil (x : ℤ) : (x + ((unit80:ℤ)-1)) / unit80 = -((-x)/(unit80:ℤ)) := by
  unfold unit80
  norm_num
  omega

theorem agree {x : Box} {f : ℕ → Box} {r : ℝ} {v : ℕ → ℝ}
    (hx : Holds x r) (h0 : 0 ≤ x.lo) (h1 : x.lo ≤ x.hi) (h2 : x.hi ≤ 128*(unit80:ℤ))
    (s n : ℕ) (hf : ∀ j, s ≤ j → j < s+n → Holds (f j) (v j))
    (hc : ∀ j, s ≤ j → j < s+n → (f j).radius ≤ bias 0) :
    (bound x.lo.toNat x.hi.toNat (lower f) s n : ℤ) - bias n = (series80 x f s n).lo ∧
    (bound x.hi.toNat x.lo.toNat (upper f) s n : ℤ) - bias n = (series80 x f s n).hi := by
  induction n generalizing s with
  | zero => simp [bound,series80,point,Signed.point]
  | succ n ih =>
    have h0' := h0.trans h1
    have ha : x.lo.toNat ≤ 128*unit80 := by omega
    have hb : x.hi.toNat ≤ 128*unit80 := by omega
    have hh : ∀ j, s+1 ≤ j → j < s+1+n → Holds (f j) (v j) :=
      fun j _ _ => hf j (by omega) (by omega)
    obtain ⟨hl,hr⟩ := ih (s+1) hh (fun j _ _ => hc j (by omega) (by omega))
    have hs := series_has hx (s+1) n hh
    have he := hs.1.trans hs.2
    rw [val80,val80,div_le_div_iff_of_pos_right pos80,Int.cast_le] at he
    have hp := Horner.ends h0 h1 he
    have h := hc s le_rfl (by omega)
    rw [Signed.Range.radius,max_le_iff] at h
    rw [bound,bound,lower,upper,step_eq ha hb _ _ h.1,step_eq hb ha _ _ h.2,series80]
    have chose (l r z : ℕ) (w : ℤ) (hw : (z:ℤ) - bias n = w) :
        (pick l r n z : ℤ) = if 0 ≤ w then (l:ℤ) else r := by
      unfold pick
      split <;> split <;> first | rfl | omega
    rw [chose _ _ _ _ hl,chose _ _ _ _ hr,hl,hr,Int.toNat_of_nonneg h0,Int.toNat_of_nonneg h0',
      ← hp.1,← hp.2]
    simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,ceil,Signed.Range.add,
      mul80,Signed.Range.down,and_self]

theorem correct {x : Box} {f : ℕ → Box} {v : ℕ → ℝ} {r : ℝ} {n : ℕ}
    (hx : Holds x r) (hf : ∀ j < n, Holds (f j) (v j)) :
    eval x f n = series80 x f 0 n := by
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

end Stage7C.Sign80.Horner80
