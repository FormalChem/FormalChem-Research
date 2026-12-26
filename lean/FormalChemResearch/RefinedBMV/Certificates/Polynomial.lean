module

public import FormalChemResearch.RefinedBMV.Rows

@[expose] public section
namespace FormalChemResearch.RefinedBMV
namespace Certificate

/-- Coefficients are rational, exponents are natural, coordinates are nonnegative. -/
structure Term (k : ℕ) where
  coeff : ℚ
  powers : Fin k → ℕ

abbrev Sparse (k : ℕ) := List (Term k)
variable {k : ℕ}

noncomputable def value (p : Sparse k) (x : Fin k → ℝ) : ℝ :=
  (p.map fun t => (t.coeff : ℝ) * ∏ i, x i ^ t.powers i).sum

def check (p : Sparse k) : Bool := p.all fun t => decide (0 ≤ t.coeff)

theorem value_nonneg {p : Sparse k} (hp : check p = true) {x : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ value p x := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have hc : 0 ≤ t.coeff := of_decide_eq_true (List.all_eq_true.mp hp t ht)
  exact mul_nonneg (by exact_mod_cast hc) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

/-- A leaf includes the identity relating its sparse expansion to the target.
Splitting at a positive rational slope covers both closed half-cones. -/
inductive Proof : (ℝ → ℝ → ℝ → ℝ) → Prop
  | leaf {f : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (p : Sparse n)
      (x : ℝ → ℝ → ℝ → Fin n → ℝ) (ok : check p = true)
      (hx : ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → ∀ i, 0 ≤ x a b c i)
      (eqn : ∀ a b c, f a b c = value p (x a b c)) : Proof f
  | split {f : ℝ → ℝ → ℝ → ℝ} (d : ℚ) (hd : 0 < d)
      (left : Proof fun a b c => f (a + d*b) b c)
      (right : Proof fun a b c => f a (b + a/d) c) : Proof f
  | rotate {f : ℝ → ℝ → ℝ → ℝ} (p : Proof fun a b c => f b c a) : Proof f
  | swap {f : ℝ → ℝ → ℝ → ℝ} (p : Proof fun a b c => f b a c) : Proof f

theorem sound {f : ℝ → ℝ → ℝ → ℝ} (h : Proof f) :
    ∀ a b c, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ f a b c := by
  induction h with
  | leaf p x ok hx eqn =>
    intro a b c ha hb hc
    rw [eqn]
    exact value_nonneg ok (hx a b c ha hb hc)
  | split d hd _ _ l r =>
    intro a b c ha hb hc
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rcases le_total (d*b : ℝ) a with h | h
    · simpa only [sub_add_cancel] using l (a-d*b) b c (sub_nonneg.mpr h) hb hc
    · have h' : a/d ≤ b := (div_le_iff₀ hd').mpr (by rwa [mul_comm])
      simpa only [sub_add_cancel] using r a (b-a/d) c ha (sub_nonneg.mpr h') hc
  | rotate _ ih => exact fun a b c ha hb hc => ih c a b hc ha hb
  | swap _ ih => exact fun a b c ha hb hc => ih b a c hb ha hc

theorem chart_bound {g : Gaps} {w : Weight} {q : Fin 7} {i : Fin 6}
    (h : Proof fun a b c =>
      let p := chart g q a b c
      row (scale w p.1 p.2.1 p.2.2) i) : ChartBound g w q i :=
  sound h

end Certificate
end FormalChemResearch.RefinedBMV
