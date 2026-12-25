module

public import FormalChemResearch.RefinedBMV.Donor

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Certificate

/-- Preserve both order fields verbatim. The transfer bound takes the shifted-order
powers separately so their interpretation remains an obligation of the residual proof. -/
structure Move where
  stage : ℕ
  k : ℕ
  j : ℕ
  orderField : ℕ
  s : ℕ
  v : ℕ
  w : ℕ
  ls : ℕ
  lv : ℕ
  lw : ℕ
  rs : ℕ
  rv : ℕ
  rw : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  shiftField : ℕ
  left : ℕ
  right : ℕ

def valid (m : Move) : Bool :=
  decide (m.c*m.c ≤ 2*m.a*m.b) && decide (m.ls+m.rs = 2*m.s) &&
  decide (m.lv+m.rv = 2*m.v) && decide (m.lw+m.rw = 2*m.w) &&
  decide (m.k ≥ 5 ∧ m.j ≥ 4 ∧ m.left ≥ 4 ∧ m.right ≥ 4 ∧ m.left+m.right = 2*m.j ∧
    m.s+m.v+m.w = 5 ∧ m.ls+m.lv+m.lw = 5 ∧ m.rs+m.rv+m.rw = 5 ∧
    0 < m.a ∧ 0 < m.b ∧ 0 < m.c ∧ 1 ≤ m.stage ∧ m.stage ≤ 51)

theorem transfer_of_valid {m : Move} (hm : valid m = true)
    {dl dc dr : ℕ} (hd : dl+dr = 2*dc)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i)
    {L R Z : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hz : Z^2 ≤ 2*L*R) :
    m.c*Z*monomial x ![m.s,m.v,m.w,dc] ≤
      m.a*L*monomial x ![m.ls,m.lv,m.lw,dl] + m.b*R*monomial x ![m.rs,m.rv,m.rw,dr] := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨h,hs⟩,hv⟩,hw⟩,_⟩ := hm
  refine donor_transfer ?_ hx (by positivity) (by positivity) hL hR ?_ hz
  · intro i
    fin_cases i
    · exact hs
    · exact hv
    · exact hw
    · exact hd
  · rw [sq]
    exact_mod_cast h

def atTail (m : Move) : Bool := m.stage == 51

def Verified (xs : List Move) (total tail : ℕ) : Prop :=
  xs.all valid = true ∧ xs.length = total ∧ (xs.filter atTail).length = tail

theorem combine {xs ys : List Move} {n m p q : ℕ} (hx : Verified xs n p)
    (hy : Verified ys m q) : Verified (xs ++ ys) (n+m) (p+q) := by
  obtain ⟨h,a,b⟩ := hx
  obtain ⟨g,c,d⟩ := hy
  simp [Verified,h,g,a,b,c,d]

theorem member_valid {xs : List Move} {n p : ℕ} (h : Verified xs n p)
    {m : Move} (hm : m ∈ xs) : valid m = true := List.all_eq_true.mp h.1 m hm

end FormalChemResearch.RefinedBMV.Certificate
