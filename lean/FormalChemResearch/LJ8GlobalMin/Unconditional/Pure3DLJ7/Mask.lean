module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Attainment
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Support.LJ7Complete.Enumeration

@[expose] public section
set_option warningAsError false

/-! Edges here are defined directly by squared distance. Each costs at least
3/4 of the loss budget, including in the presence of compressed pairs. -/

open LJ8SoundnessKernel Pure3DSubclusters Finset MorseAnd2DLJ.Seven
namespace Pure3DLJ7
noncomputable section
set_option maxRecDepth 32768

abbrev Perm := Equiv.Perm (Fin 7)
def edge (X : Config 7) (i j : Fin 7) : Bool := decide (49/25 ≤ sqDist X i j)

def mask (X : Config 7) : Nat :=
  MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6)

theorem symmetry (X : Config 7) (i j : Fin 7) : edge X j i = edge X i j := by
  unfold edge
  rw [sq_symm X j i]


theorem charge (X : Config 7) (p : Pair) :
    (3:ℝ)/4 * (edge X p.1 p.2).toNat ≤ loss (sqDist X p.1 p.2) := by
  unfold edge
  by_cases e : 49/25 ≤ sqDist X p.1 p.2
  · simp only [e,decide_true]
    exact le_trans (b := loss (49/25)) (by norm_num [loss]) (loss_mono (by norm_num) e)
  · simp only [e,decide_false,Bool.toNat_false,Nat.cast_zero,mul_zero]
    exact sq_nonneg _

theorem budget (X : Config 7) (he : ljEnergy X ≤ upper) :
    (∑ p ∈ unorderedPairs 7, (edge X p.1 p.2).toNat) ≤ 5 := by
  have h (x : ℝ) : loss x = ljPair x + 1 := by rw [ljPair_eq_square]; unfold loss; ring
  have t := sum_le_sum (s := unorderedPairs 7) (fun p _ => charge X p)
  simp only [h,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    show (unorderedPairs 7).card = 21 by decide,Nat.cast_ofNat] at t
  unfold ljEnergy upper at he
  by_contra! hn
  have hu : (6:ℝ) ≤ ∑ p ∈ unorderedPairs 7, ((edge X p.1 p.2).toNat : ℝ) := by
    exact_mod_cast (show 6 ≤ ∑ p ∈ unorderedPairs 7, (edge X p.1 p.2).toNat from hn)
  linarith only [hu,t,he]

theorem degree (X : Config 7) (hf : CollisionFree X) (he : ljEnergy X ≤ upper)
    (i : Fin 7) : (∑ p ∈ star i, (edge X p.1 p.2).toNat) ≤ 2 := by
  have t := (sum_le_sum (s := star i) (fun p _ => charge X p)).trans (star_loss X hf he i)
  rw [← mul_sum] at t
  by_contra! hn
  have hu : (3:ℝ) ≤ ∑ p ∈ star i, ((edge X p.1 p.2).toNat : ℝ) := by
    exact_mod_cast (show 3 ≤ ∑ p ∈ star i, (edge X p.1 p.2).toNat from hn)
  linarith only [hu,t]

theorem dropBit {a b : Bool} {x y : Nat}
    (h : a.toNat + 2*x ≤ b.toNat + 2*y) : x ≤ y := by
  have : b.toNat ≤ 1 := by cases b <;> decide
  omega

def bit (m : Nat) : Nat → Bool
  | 0 => (m % 2 == 1)
  | k+1 => bit (m/2) k

theorem headBit (a : Bool) (m : Nat) : bit (a.toNat + 2*m) 0 = a := by
  cases a <;> simp [bit]

theorem tailBit (a : Bool) (m k : Nat) :
    bit (a.toNat + 2*m) (k+1) = bit m k := by
  rw [bit,show (a.toNat + 2*m)/2 = m by cases a <;> simp; omega]

set_option maxHeartbeats 6000000 in
theorem readMask (X : Config 7) {m : Nat} (hm : mask X = m) :
    bit m 0 = (edge X 0 1) ∧
    bit m 1 = (edge X 0 2) ∧
    bit m 2 = (edge X 0 3) ∧
    bit m 3 = (edge X 0 4) ∧
    bit m 4 = (edge X 0 5) ∧
    bit m 5 = (edge X 0 6) ∧
    bit m 6 = (edge X 1 2) ∧
    bit m 7 = (edge X 1 3) ∧
    bit m 8 = (edge X 1 4) ∧
    bit m 9 = (edge X 1 5) ∧
    bit m 10 = (edge X 1 6) ∧
    bit m 11 = (edge X 2 3) ∧
    bit m 12 = (edge X 2 4) ∧
    bit m 13 = (edge X 2 5) ∧
    bit m 14 = (edge X 2 6) ∧
    bit m 15 = (edge X 3 4) ∧
    bit m 16 = (edge X 3 5) ∧
    bit m 17 = (edge X 3 6) ∧
    bit m 18 = (edge X 4 5) ∧
    bit m 19 = (edge X 4 6) ∧
    bit m 20 = (edge X 5 6) := by
  rw [← hm]
  unfold mask MorseAnd2DLJ.Seven.code
  repeat' apply And.intro
  all_goals repeat' rw [tailBit]
  all_goals exact headBit _ _

set_option maxHeartbeats 32000000 in
theorem canonical (X : Config 7) (he : ljEnergy X ≤ upper)
    (hm : ∀ σ : Perm, mask X ≤ mask (X ∘ σ)) :
    mask X ∈ representatives := by
  suffices h : mask X ∈ representatives ∧
      ( (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat ≤ 3 →
        (edge X 0 1).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat ≤ 3 →
        (edge X 0 2).toNat+(edge X 1 2).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 3 →
        (edge X 0 3).toNat+(edge X 1 3).toNat+(edge X 2 3).toNat+(edge X 3 4).toNat+(edge X 3 5).toNat+(edge X 3 6).toNat ≤ 3 →
        (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 8 →
        mask X ∈ survivors) from
    h.1
  refine census (edge X 4 5) (edge X 4 6) (edge X 5 6) ?_ ?_ (edge X 3 4) (edge X 3 5) (edge X 3 6) ?_ ?_ ?_ (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) ?_ ?_ ?_ ?_ ?_ (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 4 6,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))))))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))))))))))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 3 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 0 2) (edge X 0 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 1 2) (edge X 1 4) (edge X 3 6) (edge X 3 5) (edge X 3 2) (edge X 3 4) (edge X 6 5) (edge X 6 2) (edge X 6 4) (edge X 5 2) (edge X 5 4) (edge X 2 4) at a
    rw [symmetry X 2 3,symmetry X 5 6,symmetry X 2 6,symmetry X 4 6,symmetry X 2 5,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 1 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 2 3,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 2 3,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 2 3) (edge X 2 1) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 1) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 1 2,symmetry X 1 3,symmetry X 4 6,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 3 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 3) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 0 6) (edge X 0 5) (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 3 6) (edge X 3 5) (edge X 4 1) (edge X 4 2) (edge X 4 6) (edge X 4 5) (edge X 1 2) (edge X 1 6) (edge X 1 5) (edge X 2 6) (edge X 2 5) (edge X 6 5) at a
    rw [symmetry X 1 3,symmetry X 2 3,symmetry X 1 4,symmetry X 2 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 4) (edge X 0 5) (edge X 0 3) (edge X 0 2) (edge X 0 6) (edge X 1 4) (edge X 1 5) (edge X 1 3) (edge X 1 2) (edge X 1 6) (edge X 4 5) (edge X 4 3) (edge X 4 2) (edge X 4 6) (edge X 5 3) (edge X 5 2) (edge X 5 6) (edge X 3 2) (edge X 3 6) (edge X 2 6) at a
    rw [symmetry X 3 4,symmetry X 2 4,symmetry X 3 5,symmetry X 2 5,symmetry X 2 3] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 1 2,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 2 6).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 2) (edge X 6 3) (edge X 6 4) (edge X 6 5) (edge X 6 2) (edge X 3 4) (edge X 3 5) (edge X 3 2) (edge X 4 5) (edge X 4 2) (edge X 5 2) at a
    rw [symmetry X 3 6,symmetry X 4 6,symmetry X 5 6,symmetry X 2 6,symmetry X 2 3,symmetry X 2 4,symmetry X 2 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have b := (budget X he).trans (by decide : 5 ≤ 9)
    norm_num [pairs7] at b
    simpa only [add_assoc] using b
  · have a := hm ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 0 1] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 2 3,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 2 3,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 0 1,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 1 2,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 1 2,symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 0 1,symmetry X 2 3,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 2 1) (edge X 2 0) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 1 0) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 0 1,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 2 1) (edge X 2 0) (edge X 2 5) (edge X 2 6) (edge X 2 3) (edge X 2 4) (edge X 1 0) (edge X 1 5) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 0 5) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 6 3) (edge X 6 4) (edge X 3 4) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 0 1,symmetry X 3 5,symmetry X 4 5,symmetry X 3 6,symmetry X 4 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 3 2) (edge X 3 5) (edge X 3 0) (edge X 3 1) (edge X 3 6) (edge X 3 4) (edge X 2 5) (edge X 2 0) (edge X 2 1) (edge X 2 6) (edge X 2 4) (edge X 5 0) (edge X 5 1) (edge X 5 6) (edge X 5 4) (edge X 0 1) (edge X 0 6) (edge X 0 4) (edge X 1 6) (edge X 1 4) (edge X 6 4) at a
    rw [symmetry X 2 3,symmetry X 0 3,symmetry X 1 3,symmetry X 0 2,symmetry X 1 2,symmetry X 0 5,symmetry X 1 5,symmetry X 4 5,symmetry X 4 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 3) (edge X 0 4) (edge X 0 2) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 3 4) (edge X 3 2) (edge X 3 1) (edge X 3 5) (edge X 3 6) (edge X 4 2) (edge X 4 1) (edge X 4 5) (edge X 4 6) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 1 5) (edge X 1 6) (edge X 5 6) at a
    rw [symmetry X 2 3,symmetry X 1 3,symmetry X 2 4,symmetry X 1 4,symmetry X 1 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 0 1,symmetry X 3 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 2 3) (edge X 2 4) (edge X 1 5) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 6 3) (edge X 6 4) (edge X 3 4) at a
    rw [symmetry X 1 2,symmetry X 3 5,symmetry X 4 5,symmetry X 3 6,symmetry X 4 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 2 4).trans ((Equiv.swap 1 5).trans (Equiv.refl (Fin 7))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 5) (edge X 0 4) (edge X 0 3) (edge X 0 2) (edge X 0 1) (edge X 0 6) (edge X 5 4) (edge X 5 3) (edge X 5 2) (edge X 5 1) (edge X 5 6) (edge X 4 3) (edge X 4 2) (edge X 4 1) (edge X 4 6) (edge X 3 2) (edge X 3 1) (edge X 3 6) (edge X 2 1) (edge X 2 6) (edge X 1 6) at a
    rw [symmetry X 4 5,symmetry X 3 5,symmetry X 2 5,symmetry X 1 5,symmetry X 3 4,symmetry X 2 4,symmetry X 1 4,symmetry X 2 3,symmetry X 1 3,symmetry X 1 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 6).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 6) (edge X 0 5) (edge X 0 4) (edge X 0 3) (edge X 0 2) (edge X 0 1) (edge X 6 5) (edge X 6 4) (edge X 6 3) (edge X 6 2) (edge X 6 1) (edge X 5 4) (edge X 5 3) (edge X 5 2) (edge X 5 1) (edge X 4 3) (edge X 4 2) (edge X 4 1) (edge X 3 2) (edge X 3 1) (edge X 2 1) at a
    rw [symmetry X 5 6,symmetry X 4 6,symmetry X 3 6,symmetry X 2 6,symmetry X 1 6,symmetry X 4 5,symmetry X 3 5,symmetry X 2 5,symmetry X 1 5,symmetry X 3 4,symmetry X 2 4,symmetry X 1 4,symmetry X 2 3,symmetry X 1 3,symmetry X 1 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 0 1,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 2 3) (edge X 2 1) (edge X 2 0) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 1) (edge X 3 0) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 1 0) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 1 3,symmetry X 0 3,symmetry X 0 1,symmetry X 4 6,symmetry X 5 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 0) (edge X 1 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 2) (edge X 0 6) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 2) (edge X 6 3) (edge X 6 5) (edge X 6 4) (edge X 6 2) (edge X 3 5) (edge X 3 4) (edge X 3 2) (edge X 5 4) (edge X 5 2) (edge X 4 2) at a
    rw [symmetry X 0 1,symmetry X 3 6,symmetry X 5 6,symmetry X 4 6,symmetry X 2 6,symmetry X 2 3,symmetry X 4 5,symmetry X 2 5,symmetry X 2 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans ((Equiv.swap 0 5).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 5 2) (edge X 5 1) (edge X 5 0) (edge X 6 3) (edge X 6 4) (edge X 6 2) (edge X 6 1) (edge X 6 0) (edge X 3 4) (edge X 3 2) (edge X 3 1) (edge X 3 0) (edge X 4 2) (edge X 4 1) (edge X 4 0) (edge X 2 1) (edge X 2 0) (edge X 1 0) at a
    rw [symmetry X 3 5,symmetry X 4 5,symmetry X 2 5,symmetry X 1 5,symmetry X 0 5,symmetry X 3 6,symmetry X 4 6,symmetry X 2 6,symmetry X 1 6,symmetry X 0 6,symmetry X 2 3,symmetry X 1 3,symmetry X 0 3,symmetry X 2 4,symmetry X 1 4,symmetry X 0 4,symmetry X 1 2,symmetry X 0 2,symmetry X 0 1] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 1 3) (edge X 1 0) (edge X 1 2) (edge X 1 5) (edge X 1 6) (edge X 1 4) (edge X 3 0) (edge X 3 2) (edge X 3 5) (edge X 3 6) (edge X 3 4) (edge X 0 2) (edge X 0 5) (edge X 0 6) (edge X 0 4) (edge X 2 5) (edge X 2 6) (edge X 2 4) (edge X 5 6) (edge X 5 4) (edge X 6 4) at a
    rw [symmetry X 0 1,symmetry X 0 3,symmetry X 2 3,symmetry X 4 5,symmetry X 4 6] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 2 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 1) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 2) (edge X 0 6) (edge X 1 5) (edge X 1 3) (edge X 1 4) (edge X 1 2) (edge X 1 6) (edge X 5 3) (edge X 5 4) (edge X 5 2) (edge X 5 6) (edge X 3 4) (edge X 3 2) (edge X 3 6) (edge X 4 2) (edge X 4 6) (edge X 2 6) at a
    rw [symmetry X 3 5,symmetry X 4 5,symmetry X 2 5,symmetry X 2 3,symmetry X 2 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 1 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 2 3) (edge X 2 0) (edge X 2 1) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 0) (edge X 3 1) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 0 1) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 0 2,symmetry X 1 2,symmetry X 0 3,symmetry X 1 3,symmetry X 4 5] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans ((Equiv.swap 0 5).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 5 6) (edge X 5 3) (edge X 5 0) (edge X 5 4) (edge X 5 1) (edge X 5 2) (edge X 6 3) (edge X 6 0) (edge X 6 4) (edge X 6 1) (edge X 6 2) (edge X 3 0) (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 4 1) (edge X 4 2) (edge X 1 2) at a
    rw [symmetry X 3 5,symmetry X 0 5,symmetry X 4 5,symmetry X 1 5,symmetry X 2 5,symmetry X 3 6,symmetry X 0 6,symmetry X 4 6,symmetry X 1 6,symmetry X 2 6,symmetry X 0 3,symmetry X 1 3,symmetry X 2 3,symmetry X 1 4,symmetry X 2 4] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 6).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ MorseAnd2DLJ.Seven.code (edge X 3 5) (edge X 3 6) (edge X 3 1) (edge X 3 2) (edge X 3 0) (edge X 3 4) (edge X 5 6) (edge X 5 1) (edge X 5 2) (edge X 5 0) (edge X 5 4) (edge X 6 1) (edge X 6 2) (edge X 6 0) (edge X 6 4) (edge X 1 2) (edge X 1 0) (edge X 1 4) (edge X 2 0) (edge X 2 4) (edge X 0 4) at a
    rw [symmetry X 1 3,symmetry X 2 3,symmetry X 0 3,symmetry X 1 5,symmetry X 2 5,symmetry X 0 5,symmetry X 4 5,symmetry X 1 6,symmetry X 2 6,symmetry X 0 6,symmetry X 4 6,symmetry X 0 1,symmetry X 0 2] at a
    unfold mask MorseAnd2DLJ.Seven.code at a
    exact a

end
end Pure3DLJ7
