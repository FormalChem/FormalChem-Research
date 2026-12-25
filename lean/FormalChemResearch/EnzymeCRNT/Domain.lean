module

public import FormalChemResearch.EnzymeCRNT.HalfTree

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

-- The multiplier gives D₀ ≥ 0 below the boundary. Above it, the paired
-- coordinate reductions terminate at a cubic, a zero term or a sparse leaf.
theorem upper_on_domain (check : envelope.nonneg = true) (leaf : ConditionalLeaf)
    (p : Params) (hp : CorePositive p) (hd : 0 ≤ (G_red p).det) : Upper p := by
  rcases le_total (6*N₆ p) (coefficients p).p₆ with h|h
  · exact band65535 (band_edge_of_check check) leaf hp h
  rw [determinant_split,← constant_term] at hd
  apply core_D hp (sub_nonneg.mp hd)
  have he := envelope_nonneg check p hp
  rw [bandPolynomial,← constant_term] at he
  have hw : 0 ≤ W₀ p := by
    obtain ⟨⟨a,e,u,w,g,_⟩,⟨c,f,r,t,l,_⟩,b,d,z,q,v,y⟩ := hp
    simp only [leftBranch,rightBranch] at *
    unfold W₀
    positivity
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h)]

theorem stability_on_domain (check : envelope.nonneg = true) (leaf : ConditionalLeaf) :
    StabilityClaim :=
  fun p hp hd => hurwitz_of_pointwise_upper hp hd
    (upper_on_domain check leaf p (core_positive hp) hd.le)
