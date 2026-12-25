module

public import FormalChemResearch.ZZUnimodality.Translation

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset SimpleGraph
open scoped Classical

def transport {V W : Type} {G : SimpleGraph V} {D : SimpleGraph W} (e : G ≃g D)
    (M : {M : G.Subgraph // M.IsPerfectMatching}) :
    {N : D.Subgraph // N.IsPerfectMatching} :=
  ⟨M.val.map e.toHom, M.property.1.map e.toHom e.injective, by
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,M.property.2 x,rfl⟩⟩

def matchingTransport {V W : Type} {G : SimpleGraph V} {D : SimpleGraph W} (e : G ≃g D) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ {N : D.Subgraph // N.IsPerfectMatching} where
  toFun := transport e
  invFun := transport e.symm
  left_inv _ := Subtype.ext (by simp [transport,← Subgraph.map_comp])
  right_inv _ := Subtype.ext (by simp [transport,← Subgraph.map_comp])

variable {H S : System}

theorem translated_sextets (d : Cell) (H : System) :
    sextets (translate d H) = (sextets H).image (translate d) := by
  rw [sextets,translate,powerset_image,filter_image,sextets]
  apply congrArg (Finset.image (translate d))
  ext J
  simp only [mem_filter,sextet_free,free_image lattice lattice _ (add_right_injective d) (tr_adj d)]

def translatedMarks (d : Cell) (H S : System) :
    ↥((sextets H).filter fun J => S ⊆ J) ≃
    ↥((sextets (translate d H)).filter fun J => translate d S ⊆ J) := by
  have inj : Function.Injective (translate d) := image_injective (add_right_injective d)
  have sub (J : System) : translate d S ⊆ translate d J ↔ S ⊆ J :=
    image_subset_image_iff (add_right_injective d)
  refine Equiv.ofBijective (fun J => ⟨translate d J.val,?_⟩) ?_
  · rw [translated_sextets,mem_filter]
    obtain ⟨hj,hs⟩ := mem_filter.mp J.property
    exact ⟨mem_image_of_mem _ hj,(sub _).mpr hs⟩
  constructor
  · exact fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  · rintro ⟨T,hT⟩
    rw [translated_sextets,mem_filter] at hT
    obtain ⟨⟨J,hj,rfl⟩,hs⟩ := (and_congr_left' mem_image).mp hT
    exact ⟨⟨J,mem_filter.mpr ⟨hj,(sub _).mp hs⟩⟩,rfl⟩

/-- A marked pair is indexed first by the sextets S and then by the independent
superset J. Independence in cell coordinates is given by sextet_free. -/
abbrev MarkedPair (H : System) :=
  Σ S : ↥(sextets H), ↥((sextets H).filter fun J => S.val ⊆ J)

theorem alternating_marked_bijection (hh : Catacondensed H) (ha : Alternating H) :
    ∃ e : ClarCover H ≃ MarkedPair H, ∀ c, (e c).1 = c.1 := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨d,hd⟩ := align hh p hp
  have ht : TwoClasses (translate d H) := by
    intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    rw [hd a h]
    omega
  have hs (S : ↥(sextets H)) : translate d S ∈ sextets (translate d H) := by
    rw [translated_sextets]
    exact mem_image_of_mem _ S.property
  refine ⟨Equiv.sigmaCongrRight (fun S =>
    (matchingTransport (tr_residual d H S)).trans
      ((markedEquiv (tr_cat d hh) ht (hs S)).trans (translatedMarks d H S).symm)),?_⟩
  exact fun _ => rfl

end FormalChemResearch.ZZ
