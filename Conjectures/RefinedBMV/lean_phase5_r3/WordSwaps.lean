import Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def letters (K B : Mat d) (l : List Bool) :=
  (l.map (fun b => if b then B else K)).prod

@[simp] theorem letters_append (K B : Mat d) (l r : List Bool) :
    letters K B (l ++ r) = letters K B l * letters K B r := by
  simp [letters]

@[simp] theorem letters_cons (K B : Mat d) (b : Bool) (l : List Bool) :
    letters K B (b::l) = (if b then B else K) * letters K B l := rfl

theorem letters_reverse (K B : Mat d) (hK : K.IsHermitian) (hB : B.IsHermitian)
    (l : List Bool) : letters K B l.reverse = (letters K B l)ᴴ := by
  induction l with
  | nil => simp [letters]
  | cons b l ih =>
    rw [List.reverse_cons, letters_append, ih, letters_cons, letters_cons, Matrix.conjTranspose_mul]
    cases b <;> simp [letters, hK.eq, hB.eq]

def SwapCost (f : List Bool → ℝ) (k m : ℕ) (D : ℝ) : Prop :=
  ∀ u v : List Bool, u.count false + v.count false + 1 = k →
    u.count true + v.count true + 1 = m →
    |f (u ++ false::true::v) - f (u ++ true::false::v)| ≤ D

private theorem move_first {f : List Bool → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : SwapCost f k m D)
    (b : Bool) (l p : List Bool) (hb : 0 < l.count b)
    (hk : p.count false + l.count false = k) (hm : p.count true + l.count true = m) :
    ∃ r : List Bool, (∀ x, (b::r).count x = l.count x) ∧
      |f (p ++ l) - f (p ++ b::r)| ≤ (l.count (!b) : ℝ) * D := by
  induction l generalizing p with
  | nil => simp at hb
  | cons a l ih =>
    by_cases hab : a = b
    · subst a
      exact ⟨l, fun _ => rfl, by rw [sub_self, abs_zero]; positivity⟩
    have he : a = !b := by cases b <;> cases a <;> first | rfl | exact (hab rfl).elim
    subst a
    obtain ⟨r,hr,hs⟩ := ih (p ++ [!b]) (by cases b <;> simpa [List.count_cons] using hb)
      (by simp [List.count_cons] at hk ⊢; omega) (by simp [List.count_cons] at hm ⊢; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hs
    refine ⟨(!b)::r, ?_, ?_⟩
    · intro x
      rw [List.count_cons (b := !b) (l := l), ← hr]
      simp only [List.count_cons]
      omega
    have ht : |f (p ++ (!b)::b::r) - f (p ++ b::(!b)::r)| ≤ D := by
      have h1 := hr false
      have h2 := hr true
      cases b <;> simp at h1 h2 hk hm ⊢
      · rw [abs_sub_comm]; exact h p r (by omega) (by omega)
      · exact h p r (by omega) (by omega)
    refine (abs_sub_le _ _ _).trans ((add_le_add hs ht).trans_eq ?_)
    rw [List.count_cons_self, Nat.cast_add, Nat.cast_one]
    ring

theorem swap_distance {f : List Bool → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : SwapCost f k m D)
    (u v : List Bool) (hku : u.count false = k) (hmu : u.count true = m)
    (hkv : v.count false = k) (hmv : v.count true = m) :
    |f u - f v| ≤ (k : ℝ) * m * D := by
  have aux (l r p : List Bool) (he : ∀ b, l.count b = r.count b)
      (hk : p.count false + r.count false = k) (hm : p.count true + r.count true = m) :
      |f (p++l) - f (p++r)| ≤ (l.count false : ℝ) * l.count true * D := by
    induction l generalizing r p with
    | nil =>
      cases r with
      | nil => simp
      | cons b r => simpa using he b
    | cons b l ih =>
      obtain ⟨s,hs,hf⟩ := move_first hD h b r p (by rw [← he]; simp) hk hm
      have e (a : Bool) : l.count a = s.count a := by
        have e' := (he a).trans (hs a).symm
        simpa [List.count_cons] using e'
      have hh := ih s (p++[b]) e
        (by rw [← hs] at hk; simp [List.count_cons] at hk ⊢; omega)
        (by rw [← hs] at hm; simp [List.count_cons] at hm ⊢; omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hh
      rw [abs_sub_comm] at hf
      refine (abs_sub_le _ _ _).trans ((add_le_add hh hf).trans_eq ?_)
      rw [← he]
      cases b <;> simp <;> ring
  simpa [hku, hmu] using aux u v [] (by intro b; cases b <;> simp [hku, hkv, hmu, hmv])
    (by simpa using hkv) (by simpa using hmv)

def bracket (K B : Mat d) := K * B - B * K

theorem swap_trace (K B A : Mat d) (u v : List Bool) :
    (A * letters K B (u ++ false::true::v)).trace.re -
    (A * letters K B (u ++ true::false::v)).trace.re =
    (A * letters K B u * bracket K B * letters K B v).trace.re := by
  simp only [letters_append, letters_cons, Bool.false_eq_true, ite_false, ite_true,
    bracket, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re, mul_assoc]

theorem skew_trace (K B : Mat d) (hK : K.IsHermitian) (hB : B.IsHermitian)
    (u : List Bool) :
    (bracket K B * letters K B u.reverse).trace.re =
      -(bracket K B * letters K B u).trace.re := by
  have hc : (bracket K B)ᴴ = -bracket K B := by
    simp [bracket, Matrix.conjTranspose_mul, hK.eq, hB.eq]
  have he := congrArg Complex.re (Matrix.trace_conjTranspose (bracket K B * letters K B u))
  rw [Matrix.conjTranspose_mul, hc, mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm,
    Complex.neg_re, Complex.star_def, Complex.conj_re] at he
  rw [letters_reverse K B hK hB]
  linarith

def MarkedBound (K B : Mat d) (k m : ℕ) (D : ℝ) : Prop :=
  ∀ u v : List Bool, u.count false + v.count false + 2 = k →
    u.count true + v.count true + 2 = m →
    |(bracket K B * letters K B u * bracket K B * letters K B v).trace.re| ≤ D

theorem word_difference (K B : Mat d) (hK : K.IsHermitian) (hB : B.IsHermitian)
    {D : ℝ} (hD : 0 ≤ D) (hmark : MarkedBound K B k m D)
    (u v : List Bool) (hku : u.count false = k) (hmu : u.count true = m)
    (hkv : v.count false = k) (hmv : v.count true = m) :
    |(letters K B u).trace.re - (letters K B v).trace.re| ≤
      (k : ℝ) * m * (((k-1 : ℕ) : ℝ) * (m-1 : ℕ) * D / 2) := by
  let f := fun l => (bracket K B * letters K B l).trace.re
  have hc (hk : 1 ≤ k) (hm : 1 ≤ m) : SwapCost f (k-1) (m-1) D := by
    intro a b ha hb
    unfold f
    rw [swap_trace]
    exact hmark a b (by omega) (by omega)
  refine swap_distance (f := fun l => (letters K B l).trace.re) (by positivity) ?_
    u v hku hmu hkv hmv
  intro a b ha hb
  have hk : (b ++ a).count false = k-1 := by rw [List.count_append]; omega
  have hm : (b ++ a).count true = m-1 := by rw [List.count_append]; omega
  have h := swap_distance hD (hc (by omega) (by omega)) (b ++ a) (b ++ a).reverse hk hm
    (by simpa [Nat.add_comm] using hk) (by simpa [Nat.add_comm] using hm)
  unfold f at h
  rw [skew_trace K B hK hB, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num :
    (0 : ℝ) < 2), letters_append, ← mul_assoc] at h
  have h' := swap_trace K B (1 : Mat d) a b
  rw [one_mul, one_mul, one_mul, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle] at h'
  rw [h']
  linarith

end
end RefinedBMV.Phase5R3
