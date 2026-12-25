module

public import FormalChemResearch.CoupledCluster.Exterior.Packed
public import FormalChemResearch.CoupledCluster.Fibre

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Packing
open Exterior

abbrev Term := Fin 3 × Fin 3 × Bool × Bool

/-- Pick a differentiated factor of one of the eighteen products. -/
def factor (q : Missing) (t : Term) : Col × Col :=
  let u := quadFactors (Fin.succAboveOrderEmb q.1) (complementEmb q.2) t.1 t.2.1 t.2.2.1
  if t.2.2.2 then u.swap else u

def weight (x : Vec) (q : Missing) (t : Term) : ℤ :=
  signed (decide (t.1=1) ^^ decide (t.2.1=1)) (entry x (factor q t).1)

def position (q : Missing) (t : Term) := excIndexEquiv 5 6 (factor q t).2

theorem expand (x y : Vec) (q : Missing) :
    derivAtMissing x y q = ∑ t, weight x q t * y (position q t) := by
  simp only [derivAtMissing, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [weight, position, factor, signed, crossTerm, entry, Bool.false_eq_true,
    ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
  split <;> ring

/-- In a product of one row with a block of directions no carries enter
the checked base-2^40 digits. -/
private theorem digit_sum (u v : Term → ℕ) (j : ℕ)
    (bound : ∀ s ≤ j, ∑ k, u k * packedDigit (v k) s < radix) :
    packedDigit (∑ k, u k * v k) j = ∑ k, u k * packedDigit (v k) j := by
  have digit (x i : ℕ) : packedDigit x i = x / radix^i % radix := by
    rw [packedDigit, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
  have splitSum (s : ℕ) : (∑ k, u k * (v k / radix^s)) =
      (∑ k, u k * packedDigit (v k) s) + radix * ∑ k, u k * (v k / radix^(s+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [digit, pow_succ, ← Nat.div_div_eq_div_mul]
    conv_lhs => rw [← Nat.mod_add_div (v k / radix^s) radix]
    ring
  have divSum (s : ℕ) (hs : s ≤ j) : (∑ k, u k * v k) / radix^s =
      ∑ k, u k * (v k / radix^s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), splitSum,
        Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt (bound s (by omega)),
        Nat.zero_add]
      simp only [pow_succ]
  rw [digit, divSum j le_rfl, splitSum j, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (bound j le_rfl)]

def product (x : Vec) (v : Fin 150 → ℕ) (q : Missing) : ℕ :=
  ∑ t, residue (weight x q t) * v (position q t)

theorem rank {k : ℕ} (x : Vec) (q : Fin k → Missing)
    (v : Fin 150 → ℕ) (p : Fin k → ℕ)
    (hb : ∀ (i : Fin 150) (j : Fin k), packedDigit (v i) j ≤ 16383)
    (hp : ∀ i, product x v (q i) = p i)
    (hd : ∀ i j : Fin k, packedDigit (p i) j % 10007 = if i = j then 1 else 0) :
    k ≤ (jac (atPoint (liftVec x))).rank := by
  apply certify x q (fun j i => (packedDigit (v i) j : ℤ))
  intro i j
  let u := fun t => residue (weight x (q i) t)
  let w := fun t => v (position (q i) t)
  have bound (s : ℕ) (hs : s ≤ j) : ∑ t, u t * packedDigit (w t) s < radix := by
    calc
      _ ≤ ∑ _ : Term, 10007 * 16383 := by
        refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul ?_ (hb _ ⟨s,hs.trans_lt j.isLt⟩)
        unfold u residue
        have := Int.emod_lt_of_pos (weight x (q i) t) (by decide : (0:ℤ)<10007)
        omega
      _ < radix := by simp [Term, radix]
  have he := digit_sum u w j bound
  change packedDigit (product x v (q i)) j = _ at he
  rw [hp] at he
  have hc : ((derivAtMissing x (fun i => (packedDigit (v i) j : ℤ)) (q i) : ℤ) : ZMod 10007) =
      (packedDigit (p i) j : ZMod 10007) := by
    rw [expand, he, Int.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : (u t : ZMod 10007) = weight x (q i) t := by
      unfold u residue
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      exact ZMod.intCast_mod _ _
    rw [Int.cast_mul, Nat.cast_mul, hu, Int.cast_natCast]
  rw [← ZMod.natCast_mod, hd] at hc
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hc ⊢
  · rw [← Int.cast_one (R := ZMod 10007), ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat] at hc
    exact hc
  · rw [← Int.cast_zero (R := ZMod 10007), ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat] at hc
    exact hc


/-- One bitwise comparison bounds every component of a direction. -/
theorem direction_bound {k : ℕ} (v : Fin 150 → ℕ) (mask : ℕ)
    (hm : ∀ j : Fin k, packedDigit mask j = 16383)
    (h : ∀ i, v i &&& mask = v i) (i : Fin 150) (j : Fin k) :
    packedDigit (v i) j ≤ 16383 := by
  have e : packedDigit (v i &&& mask) j = packedDigit (v i) j &&& packedDigit mask j := by
    simp only [packedDigit, Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 40)
  rw [h, hm] at e
  exact e.trans_le Nat.and_le_right

end FormalChemResearch.CoupledCluster.Ordered.Packing
