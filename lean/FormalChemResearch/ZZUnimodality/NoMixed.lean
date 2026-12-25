module

public import FormalChemResearch.ZZUnimodality.Ownership

@[expose] public section
namespace FormalChemResearch.ZZ
open Finset
variable {H S : System} {a b : Cell} {v : Vertex}

theorem transition (f : Fin 6 → Prop) {i j : Fin 6} (hi : f i) (hj : ¬f j) :
    ∃ k, f k ∧ ¬f (k+1) := by
  by_contra! h
  have ht (n : ℕ) : f ((fun x : Fin 6 => x+1)^[n] i) := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih
  apply hj
  have e : (fun x : Fin 6 => x+1)^[(j-i).val] i = j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [← e]
  exact ht _

theorem side_injective (a : Cell) : Function.Injective (side a) := by
  intro i j h
  simp only [side,Sym2.eq_iff,(corner_injective a).eq_iff] at h
  fin_cases i <;> fin_cases j <;> revert h <;> decide

theorem two_neighbors {M : Dimers H S} (ht : TwoClasses H) (hs : S ∈ sextets H)
    (ha : a ∈ H) (hm : Mixed M a) :
    ∃ b ∈ H, ∃ c ∈ H, Adj a b ∧ Adj a c ∧ b ≠ c ∧ Mixed M b ∧ Mixed M c := by
  obtain ⟨v,w,hv,hw,hn⟩ := hm
  have h := hv.1
  simp [vertices] at h hw
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := hw
  obtain ⟨k,hk,hk'⟩ := transition (fun l => Own M a (corner a l)) hv hn
  obtain ⟨l,hl,hl'⟩ := transition (fun l => ¬Own M a (corner a l)) hn (not_not.mpr hv)
  have e (u : Fin 6) : RingEdge a (corner a u) (corner a (u+1)) :=
    (edge_index u).mpr ⟨_,Or.inl rfl,rfl⟩
  obtain ⟨b,hb,hba,hmb,eb⟩ := split_neighbor ht hs ha (e k) hk hk'
  obtain ⟨c,hc,hca,hmc,ec⟩ := split_neighbor ht hs ha (e l).symm (not_not.mp hl') hl
  have hab := edge_contact hba.symm (e k) eb
  have hac := edge_contact hca.symm (e l) ec.symm
  refine ⟨b,hb,c,hc,hab,hac,?_,hmb,hmc⟩
  rintro rfl
  have eq : side a k = side a l :=
    card_le_one.mp (common hab).2.le _ (mem_inter.mpr ⟨e k,eb⟩) _
      (mem_inter.mpr ⟨e l,ec.symm⟩)
  exact hl (side_injective a eq ▸ hk)

theorem no_core (P : Cell → Prop) (hh : Catacondensed H)
    (h : ∀ a ∈ H, P a →
      ∃ b ∈ H, ∃ c ∈ H, Adj a b ∧ Adj a c ∧ b ≠ c ∧ P b ∧ P c) :
    ∀ a ∈ H, ¬ P a := by
  induction hh with
  | start x =>
    intro a ha hp
    obtain ⟨b,hb,c,hc,_,_,ne,_⟩ := h a ha hp
    exact ne ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm)
  | @attach T x _ _ hu ih =>
    have hn : ¬P x := by
      intro hp
      obtain ⟨b,hb,c,hc,hb',hc',ne,_⟩ := h x (mem_insert_self ..) hp
      have hbx := ((adj_iff_bounds _ _).mp hb').1.symm
      have hcx := ((adj_iff_bounds _ _).mp hc').1.symm
      exact ne (hu.unique ⟨(mem_insert.mp hb).resolve_left hbx,hb'⟩
        ⟨(mem_insert.mp hc).resolve_left hcx,hc'⟩)
    have old {y : Cell} (hy : y ∈ insert x T) (hp : P y) : y ∈ T :=
      (mem_insert.mp hy).resolve_left (by rintro rfl; contradiction)
    intro a ha hp
    refine ih ?_ a (old ha hp) hp
    intro y hy hpy
    obtain ⟨b,hb,c,hc,hb',hc',ne,pb,pc⟩ := h y (mem_insert_of_mem hy) hpy
    exact ⟨b,old hb pb,c,old hc pc,hb',hc',ne,pb,pc⟩

theorem full_owner {M : Dimers H S} (hh : Catacondensed H) (ht : TwoClasses H)
    (hs : S ∈ sextets H) (ha : a ∈ H) (h : Own M a v) :
    ∀ w ∈ vertices {a}, Own M a w := by
  intro w hw
  by_contra hn
  exact no_core (Mixed M) hh (fun _ => two_neighbors ht hs) a ha ⟨v,w,h,hw,hn⟩

end FormalChemResearch.ZZ
