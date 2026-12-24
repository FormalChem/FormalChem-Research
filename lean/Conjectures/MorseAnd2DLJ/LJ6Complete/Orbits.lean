import Conjectures.MorseAnd2DLJ.LJ6Complete.Bits

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev Adjacency := Fin 6 → Fin 6 → ℕ

/-- Symmetric adjacency matrix in lexicographic edge order. -/
def adjacency (n : ℕ) : Adjacency :=
  ![![0,(bit n 0).toNat,(bit n 1).toNat,(bit n 2).toNat,(bit n 3).toNat,(bit n 4).toNat],
    ![(bit n 0).toNat,0,(bit n 5).toNat,(bit n 6).toNat,(bit n 7).toNat,(bit n 8).toNat],
    ![(bit n 1).toNat,(bit n 5).toNat,0,(bit n 9).toNat,(bit n 10).toNat,(bit n 11).toNat],
    ![(bit n 2).toNat,(bit n 6).toNat,(bit n 9).toNat,0,(bit n 12).toNat,(bit n 13).toNat],
    ![(bit n 3).toNat,(bit n 7).toNat,(bit n 10).toNat,(bit n 12).toNat,0,(bit n 14).toNat],
    ![(bit n 4).toNat,(bit n 8).toNat,(bit n 11).toNat,(bit n 13).toNat,(bit n 14).toNat,0]]

private def total (f : Fin 6 → ℕ) := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

private theorem permTotal (p : Perm) (f : Fin 6 → ℕ) :
    total (fun i => f (p i)) = total f := by
  have h := Equiv.sum_comp p f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  exact h

private def degree (A : Adjacency) (i : Fin 6) := total (A i)
private def common (A : Adjacency) (i j : Fin 6) := total fun k => A i k * A j k

-- Counts of walks of lengths 1, 2 and 3 and closed walks of lengths 3 and 4.
-- This particular family of 54 graphs is distinguished by these five invariants.
def walkCounts (A : Adjacency) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (total (degree A), total (fun i => degree A i ^ 2),
   total fun i => total fun j => A i j * degree A i * degree A j,
   total fun i => total fun j => A i j * common A i j,
   total fun i => total fun j => common A i j ^ 2)

theorem walkCounts_relabel (A : Adjacency) (p : Perm) :
    walkCounts (fun i j => A (p i) (p j)) = walkCounts A := by
  have d (i : Fin 6) : degree (fun i j => A (p i) (p j)) i = degree A (p i) :=
    permTotal p (A (p i))
  have c (i j : Fin 6) : common (fun i j => A (p i) (p j)) i j = common A (p i) (p j) :=
    permTotal p (fun k => A (p i) k * A (p j) k)
  unfold walkCounts
  rw [show degree (fun i j => A (p i) (p j)) = (fun i => degree A (p i)) from funext d]
  simp only [c]
  refine Prod.ext (permTotal p (degree A)) (Prod.ext (permTotal p (fun i => degree A i ^ 2))
    (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rw [← permTotal p (fun i => total fun j => A i j * degree A i * degree A j)]
    exact congrArg total (funext fun i => permTotal p (fun j => A (p i) j * degree A (p i) * degree A j))
  · rw [← permTotal p (fun i => total fun j => A i j * common A i j)]
    exact congrArg total (funext fun i => permTotal p (fun j => A (p i) j * common A (p i) j))
  · rw [← permTotal p (fun i => total fun j => common A i j ^ 2)]
    exact congrArg total (funext fun i => permTotal p (fun j => common A (p i) j ^ 2))

private theorem distinct : ∀ a ∈ representatives,
    total (degree (adjacency a)) ≤ 12 ∧ ∀ b ∈ representatives,
      walkCounts (adjacency a) = walkCounts (adjacency b) → a = b := by
  decide +kernel

theorem representatives_nonisomorphic (a b : ℕ) (ha : a ∈ representatives)
    (hb : b ∈ representatives) (p : Perm)
    (e : ∀ i j, adjacency a i j = adjacency b (p i) (p j)) : a = b := by
  apply (distinct a ha).2 b hb
  rw [show adjacency a = (fun i j => adjacency b (p i) (p j)) from funext fun i => funext (e i)]
  exact walkCounts_relabel _ _

theorem adjacency_mask (X : Config 2 6) (i j : Fin 6) (ne : i ≠ j) :
    adjacency (mask X) i j = (edge X i j).toNat := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := readMask X rfl
  have f (a b : Fin 6) : edge X b a = edge X a b := by unfold edge; rw [sym X a b]
  unfold adjacency
  simp only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl |
    exact congrArg Bool.toNat (f _ _).symm

end
end MorseAnd2DLJ.Six
