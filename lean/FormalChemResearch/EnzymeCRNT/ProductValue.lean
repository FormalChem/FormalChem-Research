module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.BandValue
public import FormalChemResearch.EnzymeCRNT.Faces

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
namespace Certificate.Tree

theorem product_value (x : ℕ → ℝ) (a b : Tree) :
    value x (product a b) = value x a * value x b := by
  induction a generalizing b with
  | num z =>
    rw [product]
    split_ifs with h h
    · subst z; simp [value]
    · subst z; simp [value]
    · rw [scale_value,value]
  | node i p q hp hq =>
    rw [product]
    induction b with
    | num => simp only [distribute,value,hp,hq]; ring
    | node j a b ha hb =>
      rw [distribute]
      split_ifs <;> simp_all only [add_value,value]
      · ring
      · ring
      · have h : i = j := by omega
        subst i
        ring

theorem value_nonneg (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Tree)
    (h : p.nonneg = true) : 0 ≤ value x p := by
  induction p with
  | num z =>
    simp only [nonneg,value,decide_eq_true_eq] at h ⊢
    exact_mod_cast h
  | node i a b ha hb =>
    simp only [nonneg,Bool.and_eq_true] at h
    exact add_nonneg (ha h.1) (mul_nonneg (hx i) (hb h.2))

end Certificate.Tree

namespace Dual
open Certificate Certificate.Tree

theorem core_inputs {p : Params} (hp : CorePositive p) : ∀ i, 0 ≤ inputs p i := by
  obtain ⟨⟨a,e,u,w,g,_⟩,⟨c,f,r,t,l,_⟩,b,d,z,q,v,y⟩ := hp
  simp only [leftBranch,rightBranch] at *
  intro i
  unfold inputs
  split <;> first | assumption | apply le_of_lt; assumption | exact zero_le_one

theorem envelope_nonneg (check : envelope.nonneg = true) (p : Params)
    (hp : CorePositive p) : 0 ≤ bandPolynomial p := by
  rw [← band_value]
  have h := value_nonneg _ (core_inputs hp) _ check
  simp only [band,envelope,add_value,sub_value,mul_value,product_value] at h ⊢
  exact h
