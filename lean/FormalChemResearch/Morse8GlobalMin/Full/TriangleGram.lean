module

public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedMatrix

@[expose] public section


/-! Compare the packed columns to choose one orientation of every entry.
The ordering need not identify a unique column. Equal columns check both. -/
namespace Morse8
set_option maxHeartbeats 1800000

variable {N : ℕ}

private theorem packed_swap (a b n : ℕ) : packedDot a b n = packedDot b a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packedDot,packedDot,ih,mul_comm]

private theorem tensor_swap (t : TensorPack N) (hs : ∀ i j, t.word i j = t.word j i)
    (e f : EdgePair N) : t.entry e f = t.entry f e := by
  unfold TensorPack.entry
  rw [hs f.1 e.1,hs f.2 e.2,hs f.2 e.1,hs f.1 e.2,
    packed_swap (t.word e.1 f.2) (t.word e.2 f.1),
    packed_swap (t.word f.1 f.2) (t.word e.1 e.2)]

private theorem reduced_swap (d : ProjectedMatrix N) (hs : ∀ i j, d.tensor.word i j = d.tensor.word j i)
    (i j : Axis N) : d.reduced i j = d.reduced j i := by
  rcases i with _|⟨(_|_),e⟩ <;> rcases j with _|⟨(_|_),f⟩ <;> try rfl
  · simp only [ProjectedMatrix.reduced,ProjectedMatrix.entry,TensorPack.block,
      tensor_swap d.tensor hs e f]
    by_cases h : e = f
    · subst f; rfl
    · simp [h,Ne.symm h]
  · by_cases h : e = f
    · subst f; rfl
    · simp [ProjectedMatrix.reduced,ProjectedMatrix.entry,TensorPack.block,h,Ne.symm h]

noncomputable def ProjectedMatrix.triangle (d : ProjectedMatrix N) :=
  decide ((axes N).card ≤ 57 ∧ ∀ i, ∑ k, d.projection i k = 0) &&
  d.tensor.ok && decide ((∀ i j, d.tensor.word i j = d.tensor.word j i) ∧
    ∀ i ∈ axes N, ∀ j ∈ axes N, d.factor i ≤ d.factor j →
      |d.reduced i j*unitZ - Convolution.fastDot (d.factor i) (d.factor j) (axes N).card| ≤ 500000000000000)

theorem ProjectedMatrix.of_triangle (d : ProjectedMatrix N) (h : d.triangle = true) : d.ok = true := by
  obtain ⟨ht,hm⟩ := Bool.and_eq_true_iff.mp h
  have hc := (of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1).1
  obtain ⟨hs,hg⟩ := of_decide_eq_true hm
  refine Bool.and_eq_true_iff.mpr ⟨ht,?_⟩
  unfold fastApprox
  simp only [decide_eq_true_eq]
  intro i hi j hj
  rcases le_total (d.factor i) (d.factor j) with h|h
  · exact hg i hi j hj h
  · have hv := hg j hj i hi h
    rw [reduced_swap d hs,Convolution.fast_eq _ _ _ hc,packed_swap] at hv
    rw [Convolution.fast_eq _ _ _ hc]
    exact hv

end Morse8
