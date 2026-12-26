module

public import FormalChemResearch.CatalysisHopfERK.Jacobian

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Cert

abbrev ZMat := Nine → Nine → ℤ
abbrev Data := Nine → Nine → Fin 8 → ℤ

def eval (M : Data) (u : ℝ) : Block := Matrix.of fun i j =>
  ∑ k : Fin 8, (M i j k : ℝ)*u^k.val

def realMat (B : ZMat) : Block := Matrix.of fun i j => (B i j : ℝ)

def sum9 (f : Nine → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def sum8 (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem cast9 (f : Nine → ℤ) : (sum9 f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sum9, Fin.sum_univ_succ,add_assoc]

theorem cast8 (f : Fin 8 → ℤ) : (sum8 f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sum8, Fin.sum_univ_succ,add_assoc]

/-- One endpoint of the product interval. The Boolean chooses the upper endpoint. -/
def edge (high : Bool) (c a b : ℤ) : ℤ :=
  if high then max (c*a) (c*b) else min (c*a) (c*b)

def InBox (a : Bool → ℤ) (x : ℝ) : Prop := (a false : ℝ) ≤ x ∧ x ≤ (a true : ℝ)

theorem scale {a : Bool → ℤ} {x : ℝ} (hx : InBox a x) (c : ℤ) :
    InBox (fun h => edge h c (a false) (a true)) (c*x) := by
  simp [InBox,edge]
  rcases le_total 0 (c : ℝ) with h | h
  · exact ⟨.inl (mul_le_mul_of_nonneg_left hx.1 h),.inr (mul_le_mul_of_nonneg_left hx.2 h)⟩
  · exact ⟨.inr (mul_le_mul_of_nonpos_left hx.2 h),.inl (mul_le_mul_of_nonpos_left hx.1 h)⟩

def boxes (M : Data) (l h q : ℤ) (i j : Nine) (b : Bool) : ℤ :=
  sum8 fun k => edge b (M i j k) (l^k.val*q^(7-k.val)) (h^k.val*q^(7-k.val))

theorem enclose (M : Data) {l h q : ℤ} {u : ℝ} (hl : 0 ≤ l) (hq : 0 < q)
    (lo : l ≤ u*q) (hi : u*q ≤ h) (i j : Nine) :
    InBox (boxes M l h q i j) ((q : ℝ)^7 * eval M u i j) := by
  have hp : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have term (k : Fin 8) :
      InBox (fun b => edge b (M i j k) (l^k.val*q^(7-k.val)) (h^k.val*q^(7-k.val)))
        ((q : ℝ)^7 * ((M i j k : ℝ)*u^k.val)) := by
    have h0 : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have eq : (q : ℝ)^7 * ((M i j k : ℝ)*u^k.val) =
        M i j k * ((u*q)^k.val * (q : ℝ)^(7-k.val)) := by
      rw [mul_pow,mul_assoc (u^k.val),← pow_add,Nat.add_sub_of_le (by omega : k.val ≤ 7)]
      ring
    rw [eq]
    apply scale (a := fun b => if b then h^k.val*q^(7-k.val) else l^k.val*q^(7-k.val))
    simp only [InBox, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_pow]
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 lo _) (by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0.trans lo) hi _) (by positivity)⟩
  simp only [InBox, boxes, cast8, eval, Matrix.of_apply, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (term k).1, Finset.sum_le_sum fun k _ => (term k).2⟩

end Cert

end CatalysisHopfERK.ERK
