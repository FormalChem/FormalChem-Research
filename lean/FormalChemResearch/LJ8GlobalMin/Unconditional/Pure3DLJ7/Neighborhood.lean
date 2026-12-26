module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.LocalPair
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Alignment

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
open LJ8RigidityUniqueness (frobSq)
namespace Pure3DLJ7
noncomputable section

theorem edgeBound (D : Config 7) (i j : Fin 7) (hij : i ≠ j) :
    sqDist D i j ≤ 2 * frobSq D := by
  let r := fun k => ∑ l, D k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 7)), r k ≤ frobSq D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hij,Fin.sum_univ_three] at le
  simp only [sqDist,Fin.sum_univ_three]
  linarith only [le,sq_nonneg (D i 0+D j 0),sq_nonneg (D i 1+D j 1),sq_nonneg (D i 2+D j 2)]

theorem cs (Y D : Config 7) (i j : Fin 7) :
    (projection Y D i j)^2 ≤ sqDist Y i j * sqDist D i j := by
  simp only [sqDist,projection,Fin.sum_univ_three]
  linarith only [sq_nonneg ((Y i 0-Y j 0)*(D i 1-D j 1)-(Y i 1-Y j 1)*(D i 0-D j 0)),
    sq_nonneg ((Y i 0-Y j 0)*(D i 2-D j 2)-(Y i 2-Y j 2)*(D i 0-D j 0)),
    sq_nonneg ((Y i 1-Y j 1)*(D i 2-D j 2)-(Y i 2-Y j 2)*(D i 1-D j 1))]


theorem sq_nonnegative (D : Config 7) (i j : Fin 7) : 0 ≤ sqDist D i j :=
  sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 3500000 in
theorem bands (p : Fin 7 × Fin 7) (hp : p ∈ unorderedPairs 7) :
    if p ∈ diagonals then
      262/100 ≤ sqDist witness p.1 p.2 ∧ sqDist witness p.1 p.2 ≤ 263/100
    else 987/1000 ≤ sqDist witness p.1 p.2 ∧ sqDist witness p.1 p.2 ≤ 10456/10000 := by
  simp only [pairs7,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [diagonals,sqDist,witness,Fin.sum_univ_three]

theorem deviation {X : Config 7} (h : Near X) {i j : Fin 7} (ne : i ≠ j) :
    sqDist (X-witness) i j ≤ 2/1000000 := by
  unfold Near at h
  linarith only [edgeBound (X-witness) i j ne,h]

theorem near_bands {X : Config 7} (h : Near X) (p : Fin 7 × Fin 7)
    (hp : p ∈ unorderedPairs 7) :
    if p ∈ diagonals then Long (sqDist X p.1 p.2) else Short (sqDist X p.1 p.2) := by
  obtain ⟨i,j⟩ := p
  have t := bands (i,j) hp
  have e := deviation h (show i ≠ j from (mem_filter.mp hp).2.ne)
  have hn := sq_nonnegative (X-witness) i j
  have hp' := cs witness (X-witness) i j
  have eq : sqDist X i j = sqDist witness i j +
      2*projection witness (X-witness) i j + sqDist (X-witness) i j := by
    simp only [sqDist,projection,Pi.sub_apply,Fin.sum_univ_three]
    ring
  dsimp only at t ⊢
  split_ifs at t ⊢
  · have hm := mul_le_mul t.2 e hn (by norm_num)
    constructor <;> linarith only [t.1,t.2,e,hn,eq,hp',hm,
      sq_nonneg (projection witness (X-witness) i j - 3/1000),
      sq_nonneg (projection witness (X-witness) i j + 3/1000)]
  · have hm := mul_le_mul t.2 e hn (by norm_num)
    constructor <;> linarith only [t.1,t.2,e,hn,eq,hp',hm,
      sq_nonneg (projection witness (X-witness) i j - 2/1000),
      sq_nonneg (projection witness (X-witness) i j + 2/1000)]

theorem edge_support {X Y : Config 7} (hx : Near X) (hy : Near Y)
    (p : Fin 7 × Fin 7) (hp : p ∈ unorderedPairs 7) :
    ljPair (sqDist X p.1 p.2) +
      Pure3DSubclusters.slope (sqDist X p.1 p.2) *
        (sqDist Y p.1 p.2 - sqDist X p.1 p.2 - sqDist (Y-X) p.1 p.2) +
        stiffness (Y-X) p ≤ ljPair (sqDist Y p.1 p.2) := by
  have tx := near_bands hx p hp
  have ty := near_bands hy p hp
  let D := Y-X
  let z := projection (X-witness) D p.1 p.2 + projection (Y-witness) D p.1 p.2
  have eq : sqDist Y p.1 p.2 - sqDist X p.1 p.2 = 2*projection witness D p.1 p.2 + z := by
    simp only [z,D,projection,sqDist,Pi.sub_apply,Fin.sum_univ_three]
    ring
  have hd := sq_nonnegative D p.1 p.2
  have hz : z^2 ≤ 1/10000*sqDist D p.1 p.2 := by
    have ne := (mem_filter.mp hp).2.ne
    have u := (cs (X-witness) D p.1 p.2).trans (mul_le_mul_of_nonneg_right (deviation hx ne) hd)
    have v := (cs (Y-witness) D p.1 p.2).trans (mul_le_mul_of_nonneg_right (deviation hy ne) hd)
    unfold z
    linarith only [hd,u,v,sq_nonneg (projection (X-witness) D p.1 p.2 -
      projection (Y-witness) D p.1 p.2)]
  unfold stiffness
  split_ifs at tx ty ⊢
  · exact long_edge tx ty hd eq hz
  · exact short_edge tx ty hd eq hz

end
end Pure3DLJ7
