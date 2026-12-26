module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Bits

@[expose] public section

set_option synthInstance.maxSize 100000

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

def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (f : Fin 6 → ℕ) := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal (p : Perm) (f : Fin 6 → ℕ) :
    _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (fun i => f (p i)) = _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total f := by
  have h := Equiv.sum_comp p f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  exact h

def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree (A : Adjacency) (i : Fin 6) := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (A i)
def _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common (A : Adjacency) (i j : Fin 6) := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun k => A i k * A j k

-- Counts of walks of lengths 1, 2 and 3 and closed walks of lengths 3 and 4.
-- This particular family of 54 graphs is distinguished by these five invariants.
def walkCounts (A : Adjacency) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A), _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A i ^ 2),
   _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => A i j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A i * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A j,
   _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => A i j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A i j,
   _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A i j ^ 2)

theorem walkCounts_relabel (A : Adjacency) (p : Perm) :
    walkCounts (fun i j => A (p i) (p j)) = walkCounts A := by
  have d (i : Fin 6) : _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree (fun i j => A (p i) (p j)) i = _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A (p i) :=
    _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (A (p i))
  have c (i j : Fin 6) : _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common (fun i j => A (p i) (p j)) i j = _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A (p i) (p j) :=
    _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun k => A (p i) k * A (p j) k)
  unfold walkCounts
  rw [show _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree (fun i j => A (p i) (p j)) = (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A (p i)) from funext d]
  simp only [c]
  refine Prod.ext (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A)) (Prod.ext (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A i ^ 2))
    (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => A i j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A i * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A j)]
    exact congrArg _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (funext fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun j => A (p i) j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A (p i) * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree A j))
  · rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => A i j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A i j)]
    exact congrArg _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (funext fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun j => A (p i) j * _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A (p i) j))
  · rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total fun j => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A i j ^ 2)]
    exact congrArg _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (funext fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_permTotal p (fun j => _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_common A (p i) j ^ 2))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_distinct : ∀ a ∈ representatives,
    _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_total (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_degree (adjacency a)) ≤ 12 ∧ ∀ b ∈ representatives,
      walkCounts (adjacency a) = walkCounts (adjacency b) → a = b := by
  decide +kernel

theorem representatives_nonisomorphic (a b : ℕ) (ha : a ∈ representatives)
    (hb : b ∈ representatives) (p : Perm)
    (e : ∀ i j, adjacency a i j = adjacency b (p i) (p j)) : a = b := by
  apply (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Orbits_distinct a ha).2 b hb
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
