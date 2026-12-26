module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Star
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8SparseGraphExclusion

@[expose] public section
set_option warningAsError false

/-! Weak edges and squared-distance boxes. Bounds come from the potential
and the separation result for a particular graph, never from a stored matrix. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation LJ8SparseGraphExclusion
namespace Pure3DLJ8
noncomputable section

def Weak (X : Config 8) (i j : Fin 8) := -(1/4 : ℝ) ≤ ljPair (sqDist X i j)

theorem long_weak {X : Config 8} {i j : Fin 8} (h : 199/100 < sqDist X i j) : Weak X i j := by
  have h1 : 1 ≤ (199/100 : ℝ) := by norm_num
  exact le_trans (by norm_num [ljPair])
    (ljPair_strictMonoOn.monotoneOn h1 (h1.trans h.le) h.le)

theorem strong_bound {X : Config 8} {i j : Fin 8} (h : ¬ Weak X i j) :
    sqDist X i j ≤ (strongHi:ℝ) := by
  by_contra! t
  have h1 : 1 ≤ (strongHi:ℝ) := by norm_num [strongHi]
  exact h (le_trans (by norm_num [ljPair,strongHi])
    (ljPair_strictMonoOn.monotoneOn h1 (h1.trans t.le) t.le))

theorem weak_bound {X : Config 8} {i j : Fin 8} (h : Weak X i j)
    (hd : (9013/10000 : ℝ)^2 ≤ sqDist X i j) : (weakLo:ℝ) ≤ sqDist X i j := by
  by_contra! t
  exact (ljPair_lt_neg_quarter_of_le_qlow _ hd (by simpa [weakLo] using t.le)).not_ge h

def Separated (X : Config 8) : Prop :=
  ∀ a b, a ≠ b → (9013/10000 : ℝ)^2 < sqDist X a b

/-- A counterexample needs two distinct long edges on opposite sides of
a shortest pair. This criterion is useful even before full separation. -/
theorem sparse_separation {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (he : ljEnergy X ≤ U8)
    (sparse : ∀ i j k l, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      Weak X j k → Weak X i l → False) : Separated X := by
  obtain ⟨i,j,hij,hm⟩ := shortest_pair X
  suffices h : (9013/10000 : ℝ)^2 < sqDist X i j from fun a b ne => h.trans_le (hm _ _ ne)
  by_contra! hd
  obtain ⟨k,ki,kj,_,hk⟩ := deep_opposite hs hf he i j hij hm hd
  rw [Pure3DSubclusters.sq_symm X i j] at hm hd
  obtain ⟨l,lj,li,_,hl⟩ := deep_opposite hs hf he j i hij.symm hm hd
  exact sparse i j k l hij ki kj li lj (long_weak hk) (long_weak hl)

/-- Lexicographic edge numbering in the v2 archive. -/
def edgeIndex (i j : Fin 8) : ℕ :=
  (min i.val j.val * (15 - min i.val j.val))/2 + max i.val j.val - min i.val j.val - 1

def HasMask (X : Config 8) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → (Weak X i j ↔ m.testBit (edgeIndex i j) = true)

theorem strong_box {X : Config 8} (hs : Separated X) {i j : Fin 8} (hne : i ≠ j)
    (h : ¬ Weak X i j) :
    (strongLo:ℝ) ≤ sqDist X i j ∧ sqDist X i j ≤ (strongHi:ℝ) :=
  ⟨by simpa [strongLo] using (hs i j hne).le, strong_bound h⟩

end
end Pure3DLJ8
