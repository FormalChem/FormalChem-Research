module

public import FormalChemResearch.FancherHorowitz.Certificates.Cycle6
public import FormalChemResearch.FancherHorowitz.Certificates.G5
public import FormalChemResearch.FancherHorowitz.Certificates.H58
public import FormalChemResearch.FancherHorowitz.Certificates.K4
public import FormalChemResearch.FancherHorowitz.Certificates.K23

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates

/-- The same integer normal works simultaneously at every root.
Rows include a fixed point at their root, common to every competing row. -/
def Exposed (G : Network) (k : Nat) : Prop :=
  let rs := (List.range G.length).map (rows G)
  let fs := candidates rs
  fs.length = k ∧ ∀ f ∈ fs, f.length = G.length ∧
    ∃ L : List Nat, L.length = G.length ^ 2 ∧
      ∀ pair ∈ rs.zip f, pair.2 ∈ pair.1 ∧
        ∀ y ∈ pair.1, y ≠ pair.2 → score G.length L y.1 < score G.length L pair.2.1

theorem check_sound {G : Network} {counts : List Nat} {k : Nat} {packed : List Nat}
    (h : check G counts k packed = true) : Exposed G k := by
  let rs := (List.range G.length).map (rows G)
  let fs := candidates rs
  have hn : rs.length = G.length := by simp [rs]
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.2, ?_⟩
  intro f hf
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (show f ∈ fs from hf)
  have hm : (f, i.val) ∈ fs.zipIdx := by
    rw [← hi]
    exact List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩
  have hd := h.2 _ hm
  let L := packed.map fun a => (a >>> (4*i.val)) % 16
  change dominates rs f L = true at hd
  simp only [dominates, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, decide_eq_true_eq, hn] at hd
  refine ⟨hd.1.1, L, hd.1.2, ?_⟩
  rintro ⟨row,x⟩ hx
  have hc := hd.2 (row,x) hx
  exact ⟨hc.1, fun y hy hne => (hc.2 y hy).resolve_left hne⟩

theorem per_root_642 :
    Exposed G5.graph 12 ∧ Exposed H58.graph 12 ∧ Exposed K4.graph 346 ∧
    Exposed Cycle6.graph 8 ∧ Exposed K23.graph 264 :=
  ⟨check_sound G5.per_root, check_sound H58.per_root, check_sound K4.per_root,
   check_sound Cycle6.per_root, check_sound K23.per_root⟩

end FormalChemResearch.FancherHorowitz.Certificates
