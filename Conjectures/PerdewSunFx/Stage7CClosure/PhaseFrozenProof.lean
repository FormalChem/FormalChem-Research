import Stage7CClosure.PhaseRestore
import Stage7CClosure.PhaseFreeze

noncomputable section
namespace Stage7C.Phase.Vector
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

theorem same_box {x y : Box} (h : sameBox x y = true) : x = y := by
  cases x; cases y
  simpa [sameBox] using h

theorem bound_congr (a b : ℕ) (f g : ℕ → Box) (s n : ℕ)
    (h : ∀ k < n, f (s+k) = g (s+k)) :
    Horner.bound a b (Horner.lower f) s n = Horner.bound a b (Horner.lower g) s n ∧
    Horner.bound a b (Horner.upper f) s n = Horner.bound a b (Horner.upper g) s n := by
  induction n generalizing s with
  | zero => simp only [Horner.bound,and_self]
  | succ n ih =>
    have h₀ : f s = g s := h 0 (Nat.succ_pos _)
    have h₁ := ih (s+1) (fun k hk => by rw [show s+1+k = s+(k+1) by omega,h _ (by omega)])
    simp only [Horner.bound,h₁.1,h₁.2]
    simp only [Horner.lower,Horner.upper,h₀,and_self]

theorem series_congr (x : Box) (f g : ℕ → Box) (s n : ℕ)
    (h : ∀ k < n, f (s+k) = g (s+k)) : series x f s n = series x g s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h₀ : f s = g s := h 0 (Nat.succ_pos _)
    rw [series,series,h₀,ih (s+1) (fun k hk => by
      rw [show s+1+k = s+(k+1) by omega,h _ (by omega)])]

theorem eval_congr (x : Box) {f g : ℕ → Box} {n : ℕ} (h : ∀ k < n, f k = g k) :
    Horner.eval x f n = Horner.eval x g n := by
  have e (l : ℕ) (hl : l ≤ n) : each (fun i => decide ((f i).radius ≤ Horner.bias 0)) l =
      each (fun i => decide ((g i).radius ≤ Horner.bias 0)) l := by
    induction l with
    | zero => rfl
    | succ l ih => rw [each,each,ih (by omega),h l (by omega)]
  have h' (k : ℕ) (hk : k < n) : f (0+k) = g (0+k) := by simpa using h k hk
  have hv : Horner.valid x f n = Horner.valid x g n := by simp only [Horner.valid,e n le_rfl]
  have hw : Horner.run x f n = Horner.run x g n := by
    simp only [Horner.run,Horner.fixed_eq,(bound_congr x.lo.toNat x.hi.toNat f g 0 n h').1,
      (bound_congr x.hi.toNat x.lo.toNat f g 0 n h').2]
  rw [Horner.eval,Horner.eval,hv,hw,series_congr x f g 0 n h']

theorem same_gaussian {x y : Gaussian} (h : sameG x y = true) (u : Box) :
    evaluateG x u = evaluateG y u := by
  simp only [sameG,Bool.and_eq_true,beq_iff_eq] at h
  have hc (k : ℕ) (hk : k < x.degree) := same_box (each_lt h.2 hk)
  have ht (n : ℕ) (hn : n ≤ x.degree) :
      total (fun i => (x.coeff i).radius * 256^i) n =
      total (fun i => (y.coeff i).radius * 256^i) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,total,ih (by omega),hc n (by omega)]
  simp only [evaluateG,tailWeight,same_box h.1.1,← h.1.2,ht _ le_rfl,eval_congr _ hc]

theorem same_gauss {x y : Frame} (h : each (sameRow x y) 8 = true) (u : Box) :
    gaussValue x u = gaussValue y u := by
  apply congrArg (fun v => mul v u)
  apply sum_congr
  intro i hi
  have hi' := each_lt h hi
  simp only [sameRow,Bool.and_eq_true] at hi'
  exact congrArg₂ Signed.Range.add
    (congrArg₂ Signed.Range.add (same_gaussian hi'.1.1 _) (same_gaussian hi'.1.2 _))
    (sum_congr fun _ hj => same_gaussian (each_lt hi'.2 hj) _)

theorem same_screen {x y : Frame} (h : sameY x y = true) (u : Box) :
    screenedValue x u = screenedValue y u := by
  simp only [sameY,Bool.and_eq_true] at h
  have ht := same_box h.1
  have hrow (i : ℕ) (hi : i < 14) := each_lt h.2 hi
  simp only [Bool.and_eq_true] at hrow
  simp only [screenedValue,← ht]
  refine congrArg₂ Signed.Range.add (congrArg₂ Signed.Range.add
    (sum_congr fun i hi => congrArg (fun v => mul v _) (same_box (hrow i hi).1.1))
    (sum_congr fun i hi => congrArg (fun v => mul v _) (same_box (hrow i hi).1.2))) ?_
  apply sum_congr
  intro i hi
  apply sum_congr
  intro j hj
  have he := each_lt (hrow i hi).2 hj
  split
  · rename_i hq
    simp only [hq,Bool.not_true,Bool.false_or] at he
    rw [same_box he]
  · rfl

theorem residual_eq_of_same {x y : Frame} (h : sameFrame x y = true) (u : Box) (w : Prices) :
    residual x u w = residual y u w := by
  obtain ⟨hy,hg⟩ := Bool.and_eq_true_iff.mp h
  have ht : x.t = y.t := same_box (Bool.and_eq_true_iff.mp hy).1
  simp only [residual,value,ht,same_screen hy,same_gauss hg]

theorem frozen_check {x y : Frame} (h : sameFrame x y = true) (p : Panel) (i n : ℕ) :
    prefixCheck x p i n = prefixCheck y p i n := by
  have ht : x.t = y.t := same_box (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simp only [prefixCheck,ht,residual_eq_of_same h]

end Stage7C.Phase.Vector
