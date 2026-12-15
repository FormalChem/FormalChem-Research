import Conjectures.CoupledCluster.Stage11CCSD.Equations

/-! Weight products computed from the actual equation and variable indices.
Identifying their quotient with the Hilbert series additionally requires the
regular-sequence argument. -/

noncomputable section
namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD
variable {R : Type} [CommRing R]

def weightProducts (d v : ℕ) (t : R) : R × R :=
  (∏ i : EqIndex d v, (1 - t ^ i.1.val), ∏ j : Var d v, (1 - t ^ weight j))

theorem weightProducts_eq (d v : ℕ) (t : R) :
    weightProducts d v t =
      (∏ k ∈ Finset.Icc 3 (min d v), (1 - t ^ k) ^ (d.choose k * v.choose k),
        (1-t) ^ (d*v) * (1-t^2) ^ (d.choose 2 * v.choose 2)) := by
  unfold weightProducts
  congr 1
  · rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, card_exc]
    exact Finset.prod_finset_coe (fun k => (1 - t ^ k) ^ (d.choose k * v.choose k)) _
  · rw [Fintype.prod_sum_type]
    simp [weight]

private theorem three_products (v : ℕ) (hv : 3 ≤ v) (t : R) :
    weightProducts 3 v t =
      ((1-t^3) ^ v.choose 3, (1-t) ^ (3*v) * (1-t^2) ^ (3 * v.choose 2)) := by
  rw [weightProducts_eq, min_eq_left hv, Finset.Icc_self, Finset.prod_singleton,
    Nat.choose_self, one_mul, show Nat.choose 3 2 = 3 by decide]

theorem ccsd_33_weight_products (t : R) :
    weightProducts 3 3 t = (1-t^3, (1-t)^9 * (1-t^2)^9) := by
  rw [three_products 3 le_rfl, Nat.choose_self, pow_one]
  rfl

theorem ccsd_34_weight_products (t : R) :
    weightProducts 3 4 t = ((1-t^3)^4, (1-t)^12 * (1-t^2)^18) :=
  three_products 4 (by decide) t

theorem ccsd_35_weight_products (t : R) :
    weightProducts 3 5 t = ((1-t^3)^10, (1-t)^15 * (1-t^2)^30) :=
  three_products 5 (by decide) t

theorem ccsd_44_weight_products (t : R) :
    weightProducts 4 4 t = ((1-t^3)^16 * (1-t^4), (1-t)^16 * (1-t^2)^36) := by
  rw [weightProducts_eq, min_self, show Finset.Icc 3 4 = ({3,4} : Finset ℕ) by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton, Nat.choose_self, one_mul, pow_one]
  rfl

end W4_CoupledCluster.Stage12CCdeg
