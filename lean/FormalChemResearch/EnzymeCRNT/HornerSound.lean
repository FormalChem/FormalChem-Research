module

public import FormalChemResearch.EnzymeCRNT.Horner
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Certificate.Tree

variable (x : ℕ → ℝ)

def value : Tree → ℝ
  | num z => z
  | node i a b => value a + x i * value b

theorem scale_value (c : ℤ) (p : Tree) : value x (scale c p) = c * value x p := by
  induction p with
  | num => simp [value,scale]
  | node i a b ha hb => simp only [value,scale,ha,hb]; ring

theorem shift_value (i : ℕ) (p : Tree) : value x (shift i p) = x i * value x p := by
  induction p with
  | num => simp [value,shift]
  | node j a b ha hb =>
    rw [shift]
    split <;> simp [value,ha,hb]; ring

theorem const_value (z : ℤ) (p : Tree) : value x (addConst z p) = z + value x p := by
  induction p with
  | num => simp [value,addConst]
  | node i a b ha hb => simp [value,addConst,ha,add_assoc]

theorem add_value (a b : Tree) : value x (a+b) = value x a + value x b := by
  change value x (add a b) = _
  induction a generalizing b with
  | num z =>
    rw [add]
    split
    · subst z; simp [value]
    · rw [const_value,value]
  | node i p q hp hq =>
    rw [add]
    induction b with
    | num => simp only [merge,value,const_value]; ring
    | node j c d hc hd =>
      rw [merge]
      split_ifs <;> simp_all only [value]
      · ring
      · ring
      · have e : i = j := by omega
        subst j; ring

theorem mul_value (a b : Tree) : value x (a*b) = value x a * value x b := by
  change value x (mul a b) = _
  induction a with
  | num z =>
    rw [mul]
    split_ifs with h h
    · subst z; simp [value]
    · subst z; simp [value]
    · rw [scale_value,value]
  | node i p q hp hq =>
    rw [mul]
    change value x (mul p b + shift i (mul q b)) = _
    rw [add_value,shift_value,hp,hq,value]
    ring

theorem sub_value (a b : Tree) : value x (a-b) = value x a - value x b := by
  change value x (a + scale (-1) b) = _
  simp [add_value,scale_value,sub_eq_add_neg]

theorem X_value (i : ℕ) : value x (X i) = x i := by simp [X,value]

theorem sound (hx : ∀ i, 0 < x i) (p : Tree) (hp : p.nonneg = true) :
    0 ≤ value x p ∧ (p.strict = true → 0 < value x p) := by
  induction p with
  | num z =>
    simp only [nonneg,strict,value,decide_eq_true_eq] at hp ⊢
    exact ⟨by exact_mod_cast hp,fun h => by exact_mod_cast h⟩
  | node i a b ha hb =>
    simp only [value,strict,nonneg,Bool.and_eq_true,Bool.or_eq_true] at hp ⊢
    obtain ⟨h₁,h₂⟩ := ha hp.1
    obtain ⟨h₃,h₄⟩ := hb hp.2
    refine ⟨add_nonneg h₁ (mul_nonneg (hx i).le h₃),?_⟩
    rintro (h|h)
    · exact add_pos_of_pos_of_nonneg (h₂ h) (mul_nonneg (hx i).le h₃)
    · exact add_pos_of_nonneg_of_pos h₁ (mul_pos (hx i) (h₄ h))
