module

public import FormalChemResearch.ZZUnimodality.CombTheorems
public import FormalChemResearch.ZZUnimodality.Matching

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset Polynomial
open scoped Classical

theorem free_image {V W : Type} [DecidableEq W] (G : SimpleGraph V) (D : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) (he : ∀ x y, D.Adj (f x) (f y) ↔ G.Adj x y)
    (s : Finset V) : free D (s.image f) ↔ free G s := by
  rw [free,coe_image,hf.injOn.pairwise_image]
  exact ⟨fun h x hx y hy hn e => h hx hy hn ((he x y).mpr e),
    fun h x hx y hy hn e => h hx hy hn ((he x y).mp e)⟩

theorem ind_image {V W : Type} [DecidableEq W] (G : SimpleGraph V) (D : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) (he : ∀ x y, D.Adj (f x) (f y) ↔ G.Adj x y)
    (s : Finset V) : indOn D (s.image f) = indOn G s := by
  rw [indOn,powerset_image,sum_image (image_injective hf).injOn,indOn]
  apply Finset.sum_congr rfl
  intro t _
  simp only [free_image G D f hf he,card_image_of_injective _ hf]

theorem shifted_dual (H : System) :
    shifted H = (independencePoly (dualGraph H)).comp (X+1) := by
  have h := ind_image (dualGraph H) lattice Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) univ
  rw [indOn_univ, show (univ : Finset H).image Subtype.val = H by ext; simp] at h
  rw [shifted,h]

def translate (d : Cell) (H : System) := H.image (d + ·)

theorem tr_adj (d a b : Cell) : Adj (d+a) (d+b) ↔ Adj a b := by
  simp only [Adj,add_assoc,add_right_inj]

theorem tr_cat (d : Cell) {H : System} (h : Catacondensed H) : Catacondensed (translate d H) := by
  induction h with
  | start a => simpa [translate] using Catacondensed.start (d+a)
  | @attach H a _ fresh hu ih =>
    obtain ⟨b,⟨hb,he⟩,hu⟩ := hu
    rw [translate,image_insert]
    apply Catacondensed.attach ih (by simp [translate,fresh])
    refine ⟨d+b,⟨mem_image_of_mem _ hb,(tr_adj d a b).mpr he⟩,?_⟩
    rintro x ⟨hx,h⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact congrArg (d+·) (hu y ⟨hy,(tr_adj d a y).mp h⟩)

theorem tr_vertices (d : Cell) (H : System) :
    vertices (translate d H) = (vertices H).image (shift d) := by
  ext v
  simp only [translate,vertices,mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨c,⟨a,ha,rfl⟩,i,rfl⟩
    exact ⟨_,⟨a,ha,i,rfl⟩,(shift_corner d a i).symm⟩
  · rintro ⟨x,⟨a,ha,i,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,i,shift_corner d a i⟩

theorem tr_edges (d : Cell) (H : System) :
    edges (translate d H) = (edges H).image (Sym2.map (shift d)) := by
  ext e
  simp only [translate,edges,mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨c,⟨a,ha,rfl⟩,i,rfl⟩
    exact ⟨_,⟨a,ha,i,rfl⟩,by simp [side,shift_corner]⟩
  · rintro ⟨x,⟨a,ha,i,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,i,by simp [side,shift_corner]⟩

def tr_residual (d : Cell) (H S : System) :
    residual H S ≃g residual (translate d H) (translate d S) := by
  have he : vertices (translate d H) \ vertices (translate d S) =
      (vertices H \ vertices S).image (shift d) := by
    rw [tr_vertices,tr_vertices,image_sdiff _ _ (shift_inj d)]
  let f : ↥(vertices H \ vertices S) → ↥(vertices (translate d H) \ vertices (translate d S)) :=
    fun x => ⟨shift d x.val,by rw [he]; exact mem_image_of_mem _ x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (shift_inj d (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      rw [he] at hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨Equiv.ofBijective f hf,?_⟩
  intro x y
  change (SimpleGraph.fromEdgeSet (edges (translate d H) : Set Edge)).Adj
    (shift d x.val) (shift d y.val) ↔
    (SimpleGraph.fromEdgeSet (edges H : Set Edge)).Adj x.val y.val
  rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj,tr_edges]
  simp only [mem_coe,ne_eq,(shift_inj d).eq_iff]
  change Sym2.map (shift d) s(x.val,y.val) ∈ _ ∧ _ ↔ _
  simp only [mem_image,(edge_inj d).eq_iff,exists_eq_right]

theorem tr_zz (d : Cell) (H : System) : zzPoly (translate d H) = zzPoly H := by
  have hi : Function.Injective (d+·) := add_right_injective d
  have he : sextets (translate d H) = (sextets H).image (translate d) := by
    rw [sextets,translate,powerset_image,filter_image,sextets]
    apply congrArg (Finset.image (translate d))
    ext S
    simp only [mem_filter,sextet_free,free_image lattice lattice _ hi (tr_adj d)]
  have hinj : Function.Injective (translate d) := image_injective hi
  rw [zzPoly,he,sum_image hinj.injOn]
  apply Finset.sum_congr rfl
  intro S _
  have hc : Nat.card (Dimers H S) = Nat.card (Dimers (translate d H) (translate d S)) :=
    perfect_iso (tr_residual d H S)
  rw [← hc,translate,card_image_of_injective _ hi]

theorem align {H : System} (h : Catacondensed H) (phase : Cell → ℕ)
    (hp : ∀ a ∈ H, ∀ i : Fin 6, a + dir i ∈ H → i.val % 2 = phase a) :
    ∃ d : Cell, ∀ a ∈ H, residue (d+a) = (phase a:ℤ)%2 := by
  induction h with
  | start a =>
    refine ⟨((phase a:ℤ)%2-a.1,-a.2),?_⟩
    intro x hx
    rw [mem_singleton] at hx
    subst x
    simp [residue]
    omega
  | @attach H a _ _ hu ih =>
    obtain ⟨d,hd⟩ := ih (fun x hx i hi => hp x (mem_insert_of_mem hx) i (mem_insert_of_mem hi))
    refine ⟨d,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · obtain ⟨b,⟨hb,i,rfl⟩,_⟩ := hu
      have hf := hp x (mem_insert_self ..) i (mem_insert_of_mem hb)
      have e : x + dir i + dir (i+3) = x := by
        fin_cases i <;> simp [dir, Prod.ext_iff]
      have hg := hp _ (mem_insert_of_mem hb) (i+3) (by rw [e]; exact mem_insert_self ..)
      have h' := hd _ hb
      rw [← hf]
      rw [← hg] at h'
      fin_cases i <;> simp [residue,dir] at h' ⊢ <;> omega
    · exact hd x hx

theorem alternating_identity {H : System} (hh : Catacondensed H) (ha : Alternating H) :
    zzPoly H = (independencePoly (dualGraph H)).comp (X+1) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨d,hd⟩ := align hh p hp
  have ht : TwoClasses (translate d H) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [hd a ha]
    omega
  rw [← tr_zz d H,zz_shifted (tr_cat d hh) ht,← shifted_dual,shifted,translate,
      ind_image lattice lattice _ (add_right_injective d) (tr_adj d)]
  rfl

theorem alternating_right_half {H : System} (hh : Catacondensed H) (ha : Alternating H)
    {k : ℕ} (hk : (zzPoly H).natDegree ≤ 2*k+1) :
    (zzPoly H).coeff (k+1) ≤ (zzPoly H).coeff k :=
  shifted_right_half _ (alternating_identity hh ha) hk

end FormalChemResearch.ZZ
