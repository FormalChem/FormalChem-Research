module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Bits

@[expose] public section




set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192



abbrev Adjacency := Fin 7 → Fin 7 → ℕ

/-- Symmetric adjacency matrix in lexicographic edge order. -/
def adjacency (n : ℕ) : Adjacency :=
  ![![0,(bit n 0).toNat,(bit n 1).toNat,(bit n 2).toNat,(bit n 3).toNat,(bit n 4).toNat,(bit n 5).toNat],
    ![(bit n 0).toNat,0,(bit n 6).toNat,(bit n 7).toNat,(bit n 8).toNat,(bit n 9).toNat,(bit n 10).toNat],
    ![(bit n 1).toNat,(bit n 6).toNat,0,(bit n 11).toNat,(bit n 12).toNat,(bit n 13).toNat,(bit n 14).toNat],
    ![(bit n 2).toNat,(bit n 7).toNat,(bit n 11).toNat,0,(bit n 15).toNat,(bit n 16).toNat,(bit n 17).toNat],
    ![(bit n 3).toNat,(bit n 8).toNat,(bit n 12).toNat,(bit n 15).toNat,0,(bit n 18).toNat,(bit n 19).toNat],
    ![(bit n 4).toNat,(bit n 9).toNat,(bit n 13).toNat,(bit n 16).toNat,(bit n 18).toNat,0,(bit n 20).toNat],
    ![(bit n 5).toNat,(bit n 10).toNat,(bit n 14).toNat,(bit n 17).toNat,(bit n 19).toNat,(bit n 20).toNat,0]]

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total (f : Fin 7 → ℕ) := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))))

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_permTotal (p : Perm) (f : Fin 7 → ℕ) :
    _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total (fun i => f (p i)) = _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total f := by
  have h := Equiv.sum_comp p f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  exact h

def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree (A : Adjacency) (i : Fin 7) := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total (A i)
def _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common (A : Adjacency) (i j : Fin 7) := _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total fun k => A i k * A j k

/-- Fifth moment of the two degrees, _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common-neighbor count and adjacency
of an ordered pair. Injectivity is _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_checked only on the enumerated family. -/
def signature (A : Adjacency) : ℕ :=
  _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total fun j =>
    (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A i + 7*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A j + 49*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common A i j + 343*A i j)^5

theorem signature_relabel (A : Adjacency) (p : Perm) :
    signature (fun i j => A (p i) (p j)) = signature A := by
  have d (i : Fin 7) : _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree (fun i j => A (p i) (p j)) i = _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A (p i) :=
    _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_permTotal p (A (p i))
  have c (i j : Fin 7) : _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common (fun i j => A (p i) (p j)) i j = _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common A (p i) (p j) :=
    _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_permTotal p (fun k => A (p i) k * A (p j) k)
  unfold signature
  simp only [d,c]
  rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_permTotal p (fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total fun j =>
    (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A i + 7*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A j + 49*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common A i j + 343*A i j)^5)]
  exact congrArg _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_total (funext fun i => _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_permTotal p (fun j =>
    (_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A (p i) + 7*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_degree A j + 49*_ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Orbits_common A (p i) j + 343*A (p i) j)^5))

end
end MorseAnd2DLJ.Seven
