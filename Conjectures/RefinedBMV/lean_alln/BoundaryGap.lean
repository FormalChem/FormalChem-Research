import PackedGap

set_option autoImplicit false

namespace RefinedBMV.AllNCubic

/-- Integer expressions in T = 1 + v, keeping both unsigned expansions. -/
inductive GapExpr where
  | monomial (c k : ℕ)
  | add (a b : GapExpr)
  | sub (a b : GapExpr)
  | mul (a b : GapExpr)

namespace GapExpr
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def split (T : R) : GapExpr → R × R
  | .monomial c k => (c*T^k, 0)
  | .add a b => let (p,q) := a.split T; let (r,s) := b.split T; (p+r,q+s)
  | .sub a b => let (p,q) := a.split T; let (r,s) := b.split T; (p+s,q+r)
  | .mul a b => let (p,q) := a.split T; let (r,s) := b.split T; (p*r+q*s,p*s+q*r)

private theorem map_split (f : R →+* S) (T : R) (e : GapExpr) :
    (f (e.split T).1, f (e.split T).2) = e.split (f T) := by
  induction e with
  | monomial c k => simp [split]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [split, ← ha, ← hb, map_add, map_mul]

def value (T : ℝ) : GapExpr → ℝ
  | .monomial c k => c*T^k
  | .add a b => a.value T + b.value T
  | .sub a b => a.value T - b.value T
  | .mul a b => a.value T * b.value T

private theorem split_real (T : ℝ) (e : GapExpr) :
    (e.split T).1 - (e.split T).2 = e.value T := by
  induction e with
  | monomial c k => simp [split, value]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [split,value,← ha,← hb]; ring

def check (e : GapExpr) (fuel : ℕ) : Bool :=
  let bounds := e.split (2:ℕ)
  let base := 2^(max bounds.1 bounds.2).log2.succ
  let p := e.split (1+base)
  (bounds.1 < base) && (bounds.2 < base) && digitsDominate base fuel p.1 p.2

theorem check_sound (e : GapExpr) (fuel : ℕ) (h : e.check fuel = true) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ e.value (1+v) := by
  let P := e.split ((1 : Polynomial ℕ) + Polynomial.X)
  have ev (x : ℕ) : (P.1.eval x, P.2.eval x) = e.split (1+x) := by
    have he := map_split (Polynomial.evalRingHom x) (1+Polynomial.X) e
    rw [map_add, map_one] at he
    simpa [P] using he
  let m := e.split (2:ℕ)
  let B := 2^(max m.1 m.2).log2.succ
  have h₁ : (P.1.eval 1, P.2.eval 1) = m := ev 1
  have h₂ := ev B
  change ((m.1 < B) && (m.2 < B) && digitsDominate B fuel (e.split (1+B)).1 (e.split (1+B)).2) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have he := packed_eval_le P.1 P.2 B fuel ((congrArg Prod.fst h₁).trans_lt h.1.1)
    ((congrArg Prod.snd h₁).trans_lt h.1.2) (by simpa only [← h₂] using h.2) hv
  let f := Polynomial.eval₂RingHom (Nat.castRingHom ℝ) v
  have r : (f P.1, f P.2) = e.split (1+v) := by
    have he := map_split f (1+Polynomial.X) e
    rw [map_add, map_one] at he
    simpa [P,f] using he
  change f P.2 ≤ f P.1 at he
  rw [← split_real, ← r]
  exact sub_nonneg.mpr he

end GapExpr

open GapExpr

private def sumRangeExpr (f : ℕ → GapExpr) : ℕ → GapExpr
  | 0 => .monomial 0 0
  | k+1 => .add (sumRangeExpr f k) (f k)

private def sumExpr (n : ℕ) (f : ℕ → GapExpr) := sumRangeExpr f (n+1)

private theorem sumExpr_value (n : ℕ) (f : ℕ → GapExpr) (T : ℝ) :
    (sumExpr n f).value T = ∑ i ∈ Finset.range (n+1), (f i).value T := by
  have h (k : ℕ) : (sumRangeExpr f k).value T = ∑ i ∈ Finset.range k, (f i).value T := by
    induction k with
    | zero => simp [sumRangeExpr, value]
    | succ k ih => simp [sumRangeExpr, value, ih, Finset.sum_range_succ]
  exact h (n+1)

/-- Boundary radicand jets multiplied by (3n)^k and by the squared composition count. -/
def boundaryJetExpr (n k : ℕ) : GapExpr :=
  .sub (sumExpr n fun i => .monomial ((i+1)*(3*(n-i))^k) (3*(n-i)))
    (.monomial ((n+2).choose 2 * n^k) n)

def boundaryZExpr (n : ℕ) : GapExpr :=
  sumExpr n fun i => .sub (.monomial ((3*n)^2+(6*i)^2) (3*(n-i)))
    (.monomial (2*(3*n)*(6*i)) (3*(n-i)))

def boundaryGapExpr (n : ℕ) : GapExpr :=
  let z := boundaryZExpr n
  let b := boundaryJetExpr n 0
  let b' := boundaryJetExpr n 1
  let b'' := boundaryJetExpr n 2
  let p := ((.monomial 2 0 : GapExpr).mul (b.mul b'')).sub (b'.mul b')
  (.monomial 1 (9*n-6) : GapExpr).mul
    (((z.mul z).mul ((b.mul b).mul b)).sub ((.monomial 1 (3*n) : GapExpr).mul (p.mul p)))

theorem boundaryJetExpr_value (n k : ℕ) (T : ℝ) :
    (boundaryJetExpr n k).value T =
      (∑ i ∈ Finset.range (n+1), ((i:ℝ)+1)*(3*((n-i:ℕ):ℝ))^k*T^(3*(n-i))) -
      ((n+2).choose 2:ℝ)*(n:ℝ)^k*T^n := by
  simp [boundaryJetExpr, value, sumExpr_value, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

theorem boundaryZExpr_value (n : ℕ) (T : ℝ) :
    (boundaryZExpr n).value T =
      ∑ i ∈ Finset.range (n+1), (3*(n:ℝ)-6*i)^2*T^(3*(n-i)) := by
  rw [boundaryZExpr,sumExpr_value]
  apply Finset.sum_congr rfl
  intro i _
  simp [value]
  ring

end RefinedBMV.AllNCubic
