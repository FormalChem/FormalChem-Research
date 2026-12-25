module

public import FormalChemResearch.ZZUnimodality.Bijection
public import FormalChemResearch.ZZUnimodality.CombGraph

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset Polynomial
open scoped Classical

theorem sextet_free (J : System) :
    (J : Set Cell).Pairwise (fun a b => Disjoint (vertices {a}) (vertices {b})) ↔
      free lattice J := by
  constructor
  · intro h a ha b hb ne e
    have hc := (common e).1
    rw [disjoint_iff_inter_eq_empty.mp (h ha hb ne),card_empty] at hc
    contradiction
  · intro h a ha b hb ne
    exact disjoint_left.mpr fun _ hx hy => h ha hb ne (contact ne hx hy)

theorem marked_sum {H : System} (hh : Catacondensed H) (ht : TwoClasses H) :
    zzPoly H = ∑ J ∈ sextets H, (X+1)^J.card := by
  calc
    _ = ∑ S ∈ sextets H, ∑ J ∈ sextets H, if S ⊆ J then (X:ℕ[X])^S.card else 0 := by
      apply Finset.sum_congr rfl
      intro S hs
      rw [marked_card hh ht hs,← sum_filter,sum_const,nsmul_eq_mul]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hj
      have e : (sextets H).filter (fun S => S ⊆ J) = J.powerset := by
        ext S
        rw [mem_filter,mem_powerset]
        refine and_iff_right_of_imp fun h => ?_
        exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans (mem_powerset.mp (mem_filter.mp hj).1)),
          (mem_filter.mp hj).2.mono (by exact h)⟩
      rw [← sum_filter,e]
      simpa using (Finset.prod_add_one (f := fun _ : Cell => (X:ℕ[X])) J).symm

theorem zz_shifted {H : System} (hh : Catacondensed H) (ht : TwoClasses H) :
    zzPoly H = shifted H := by
  have he : sextets H = H.powerset.filter (free lattice) := by
    ext J
    simp only [sextets,mem_filter,sextet_free]
  rw [marked_sum hh ht,he,shifted,indOn,← sum_filter]
  simp [pow_comp]

namespace Comb

theorem zz_comb (k : ℕ) : zzPoly (comb k) = model k :=
  (zz_shifted (comb_catacondensed k) (residues k)).trans (shifted_comb k)

theorem zz_tail (k : ℕ) :
    (zzPoly (comb k)).natDegree = 9*k+3 ∧ (zzPoly (comb k)).coeff (9*k+3) = 1 ∧
    (zzPoly (comb k)).coeff (9*k+2)+9*k+39 = 45*2^k ∧
    (5*2^k-4)^3 ≤ (zzPoly (comb k)).coeff (9*k+1) := by
  rw [zz_comb]
  exact tail k

theorem zz_defect (k : ℕ) :
    2^k * (zzPoly (comb k)).coeff (9*k+2)^2 ≤
      2025 * ((zzPoly (comb k)).coeff (9*k+1) * (zzPoly (comb k)).coeff (9*k+3)) := by
  rw [zz_comb]
  exact defect k

theorem right_half_comb (k i : ℕ) (h : 9*k+3 ≤ 2*i+1) :
    (zzPoly (comb k)).coeff (i+1) ≤ (zzPoly (comb k)).coeff i := by
  have he := zz_shifted (comb_catacondensed k) (residues k)
  have hd := (zz_tail k).1
  rw [he,shifted] at hd ⊢
  apply right_half
  simpa [natDegree_comp] using hd.le.trans h

end Comb

theorem unbounded_log_concavity_failure (M : ℕ) :
    ∃ H : System, IsBenzenoid H ∧ Catacondensed H ∧ Alternating H ∧
    0 < (zzPoly H).coeff 0 ∧ ∃ i, M * (zzPoly H).coeff (i+1)^2 <
      (zzPoly H).coeff i * (zzPoly H).coeff (i+2) := by
  obtain ⟨k,i,h⟩ := Comb.unbounded M
  refine ⟨Comb.comb k,(Comb.structure_counts k).1,Comb.comb_catacondensed k,
    Comb.alternating k,Comb.kekule k,i,?_⟩
  rwa [Comb.zz_comb]

theorem not_log_concave : ∃ H : System, IsBenzenoid H ∧ ¬LogConcave (zzPoly H) := by
  obtain ⟨H,h,_,_,_,i,hi⟩ := unbounded_log_concavity_failure 1
  rw [one_mul] at hi
  exact ⟨H,h,fun hl => hi.not_ge (hl i)⟩

end FormalChemResearch.ZZ
