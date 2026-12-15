import PackedQuintic

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1000000

/-- Combine equal monomials before the expensive shifts in the integer
encoding. A balanced reduction prevents large sums from becoming long
chains of nested binary additions. -/
def merge (u v : Entry) : List Entry :=
  if u.powers.s == v.powers.s && u.powers.v == v.powers.v && u.powers.w == v.powers.w then
    [⟨u.powers,u.coeff + v.coeff⟩]
  else [u,v]

def pairs : List Entry → List Entry
  | [] => []
  | [a] => [a]
  | a::b::t => merge a b ++ pairs t

def collect : ℕ → List Entry → List Entry
  | 0, l => l
  | n+1, l => collect n (pairs l)

theorem pairs_val (f : Format) (M s v w : ℝ) (l : List Entry) :
    value f M s v w (pairs l) = value f M s v w l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    rw [pairs, value_append, ih]
    have h : value f M s v w (merge a b) =
        Entry.value f M s v w a + Entry.value f M s v w b := by
      unfold merge
      split
      next he =>
        simp only [Bool.and_eq_true,beq_iff_eq] at he
        have he' : a.powers = b.powers := by
          obtain ⟨⟨h1,h2⟩,h3⟩ := he
          have eq (p q : Powers) (hs : p.s = q.s) (hv : p.v = q.v) (hw : p.w = q.w) : p = q := by
            cases p; cases q; rw [Powers.mk.injEq]; exact ⟨hs,hv,hw⟩
          exact eq _ _ h1 h2 h3
        have he'' : (a.coeff+b.coeff).val f ⟨M,0⟩ =
            a.coeff.val f ⟨M,0⟩ + b.coeff.val f ⟨M,0⟩ := rfl
        simp [value, Entry.value, he', he'', add_mul]
      next => simp [value]
    rw [h]
    simp [value, add_assoc]

theorem collect_val (n : ℕ) (f : Format) (M s v w : ℝ) (l : List Entry) :
    value f M s v w (collect n l) = value f M s v w l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [collect, ih, pairs_val]

end RefinedBMV.Phase7H.Newton.Code
