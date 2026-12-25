module

public import FormalChemResearch.Morse8GlobalMin.Full.TriangleGram

@[expose] public section


/- Use the convolution identity for the tensor entries too. Enumerating
axes with a list keeps the inner check independent of membership proofs.
The list only needs to cover the axes. -/
namespace Morse8
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {N : ℕ}

noncomputable def TensorPack.fastEntry (t : TensorPack N) (e f : EdgePair N) : ℤ :=
  6*(Convolution.fastDot (t.word e.1 f.1) (t.word e.2 f.2) t.count +
     Convolution.fastDot (t.word e.2 f.1) (t.word e.1 f.2) t.count) -
  4*Convolution.fastDot (t.word e.1 e.2) (t.word f.1 f.2) t.count

noncomputable def TensorPack.fastBlock (t : TensorPack N) : Axis N → Axis N → ℤ
  | some (false,e), some (false,f) => t.fastEntry e f
  | _,_ => 0

theorem TensorPack.fastBlock_eq (t : TensorPack N) (hc : t.count ≤ 57) (i j : Axis N) :
    t.fastBlock i j = t.block i j := by
  rcases i with _|⟨(_|_),e⟩ <;> rcases j with _|⟨(_|_),f⟩ <;> try rfl
  simp only [fastBlock,fastEntry,block,entry,Convolution.fast_eq _ _ _ hc]

noncomputable def ProjectedMatrix.compact (d : ProjectedMatrix N) (xs : List (Axis N)) :=
  decide ((axes N).card ≤ 57 ∧ ∀ i, ∑ k, d.projection i k = 0) &&
  d.tensor.ok && decide (d.tensor.count ≤ 57 ∧ ∀ i j, d.tensor.word i j = d.tensor.word j i) &&
  xs.all fun i => xs.all fun j =>
    if d.factor i ≤ d.factor j then
      decide (|(d.entry i j - d.tensor.fastBlock i j)*unitZ -
        Convolution.fastDot (d.factor i) (d.factor j) (axes N).card| ≤ 500000000000000)
    else true

theorem ProjectedMatrix.of_compact (d : ProjectedMatrix N) (xs : List (Axis N))
    (hx : ∀ i ∈ axes N, i ∈ xs) (h : d.compact xs = true) : d.ok = true := by
  apply of_triangle
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨hc,hs⟩ := of_decide_eq_true h₄
  refine Bool.and_eq_true_iff.mpr ⟨h₃,decide_eq_true ⟨hs,?_⟩⟩
  intro i hi j hj hle
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h₂ i (hx i hi)) j (hx j hj)
  simp only [ite_eq_left hle,TensorPack.fastBlock_eq _ hc,decide_eq_true_eq] at hh
  exact hh

def octetAxes : List (Axis 8) :=
  none :: [false,true].flatMap fun b =>
    (List.finRange 8).flatMap fun i =>
      ((List.finRange 8).filter (i < ·)).map fun j => some (b,i,j)

theorem octetAxes_complete : ∀ i ∈ axes 8, i ∈ octetAxes := by decide +kernel

end Morse8
