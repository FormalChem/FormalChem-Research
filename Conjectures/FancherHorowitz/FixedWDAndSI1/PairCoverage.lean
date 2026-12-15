import Conjectures.FancherHorowitz.FixedWDAndSI1.IntegerDominance

/-! To bound the number of unique families it suffices to reject some pairs of trees.
Each rejection supplies two replacement trees with the same parent multiset at
each vertex. No converse to the pair criterion is assumed. -/

namespace FancherHorowitz.FixedWDAndSI1

variable {N : ℕ} {G : Fin N → Fin N → Prop}

private theorem incidence_add_root {r : Fin N} (T : RootedTree G r) (u v : Fin N) :
    incidence T (u,v) + (if u = r ∧ r = v then 1 else 0) =
      if T.parent u = v then 1 else 0 := by
  by_cases hu : u = r
  · subst u; simp [incidence, T.root_fixed]
  · simp [incidence, RootedTree.usesEdge, hu]

/-- Replacing trees at two distinct roots while preserving every unordered
pair of parents cannot change the edge multiset. -/
theorem unique_pair {σ : TreeFamily G} (hu : IsUniquelyConstructable G σ)
    {r s : Fin N} (hrs : s < r) (T : RootedTree G r) (U : RootedTree G s)
    (hp : ∀ v, ((σ r).parent v = T.parent v ∧ (σ s).parent v = U.parent v) ∨
      ((σ r).parent v = U.parent v ∧ (σ s).parent v = T.parent v)) : T = σ r := by
  let τ := Function.update σ r T
  have hs : τ s = σ s := Function.update_of_ne hrs.ne _ _
  have he : edgeMultiset (Function.update τ s U) = edgeMultiset σ := by
    funext ⟨u,v⟩
    have h1 := edgeMultiset_update σ r T (u,v)
    have h2 := edgeMultiset_update τ s U (u,v)
    rw [hs] at h2
    have hp' : incidence (σ r) (u,v) + incidence (σ s) (u,v) =
        incidence T (u,v) + incidence U (u,v) := by
      have h3 := incidence_add_root (σ r) u v
      have h4 := incidence_add_root (σ s) u v
      have h5 := incidence_add_root T u v
      have h6 := incidence_add_root U u v
      rcases hp u with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] at h3 <;> rw [hb] at h4 <;> omega
    change edgeMultiset τ (u,v) + _ = _ at h1
    omega
  have eq := congrFun (hu _ he) r
  rw [Function.update_of_ne hrs.ne'] at eq
  exact (Function.update_self r T σ).symm.trans eq

abbrev Replacements (n : ℕ) := Vector (Vector ℕ n) n

namespace Rows

variable (P : Rows N) (hp : ∀ r, 0 < (P r).length) (A : Replacements N)

/-- Lower triangular table, one byte per pair in row-major order.
The two nibbles give the replacement tree indices. An unchanged pair is retained. -/
def byte (r : Fin N) (i : P.Id r) (s : Fin N) (j : P.Id s) : ℕ :=
  (A.get r).get s / 256 ^ (i.val * (P s).length + j.val) % 256

def keep (r : Fin N) (i : P.Id r) (s : Fin N) (j : P.Id s) : Bool :=
  decide (r ≤ s) || decide (P.byte A r i s j = 16 * i.val + j.val)

def pick (r : Fin N) (i : ℕ) : P.Id r :=
  ⟨i % (P r).length, Nat.mod_lt _ (hp r)⟩

/-- The replacements are witnesses, independently checked against the parent rows. -/
abbrev PairChecks (r : Fin N) := ∀ (s : Fin N) (i : P.Id r) (j : P.Id s),
  P.keep A r i s j = false →
    let a := P.pick hp r (P.byte A r i s j / 16)
    let b := P.pick hp s (P.byte A r i s j % 16)
    a ≠ i ∧ ∀ v, (P.parents r i v = P.parents r a v ∧ P.parents s j v = P.parents s b v) ∨
      (P.parents r i v = P.parents s b v ∧ P.parents s j v = P.parents r a v)

def candidates : List P.Index :=
  assignments (fun r => P.pick hp r 0) (fun r => List.finRange (P r).length)
    (P.keep A) (List.finRange N).reverse

theorem mem_candidates (hv : P.Valid G) (hd : P.Distinct)
    (ha : ∀ r, P.PairChecks hp A r) (x : P.Index)
    (hu : IsUniquelyConstructable G (P.family hv x)) : x ∈ P.candidates hp A := by
  apply mem_assignments _ _ _ _ (fun r => List.mem_finRange _)
  intro r s
  by_contra! hn
  have hf : P.keep A r (x r) s (x s) = false := by simpa using hn
  have hrs : s < r := lt_of_not_ge fun h => by simp [keep, h] at hf
  obtain ⟨hne, he⟩ := ha r s (x r) (x s) hf
  have eq := unique_pair hu hrs
    (P.tree hv r (P.pick hp r (P.byte A r (x r) s (x s) / 16)))
    (P.tree hv s (P.pick hp s (P.byte A r (x r) s (x s) % 16))) he
  exact hne (hd r _ _ (congrFun (congrArg RootedTree.parent eq)))

/-- A strictly increasing list of certified indices attaining the upper bound
from pair exclusions exhausts the uniquely constructable families. -/
theorem cover [DecidableRel G] (hv : P.Valid G) (hc : ∀ r, search G r = P r)
    (hd : P.Distinct) (ha : ∀ r, P.PairChecks hp A r)
    {q : ℕ} (x : Fin q → P.Index) (hi : StrictMono fun k => P.rank (x k))
    (hu : ∀ k, IsDominant G (P.family hv (x k))) (hlen : (P.candidates hp A).length = q)
    (σ : TreeFamily G) :
    IsUniquelyConstructable G σ ↔ ∃ k, P.family hv (x k) = σ := by
  classical
  have hinj : Function.Injective x := fun a b h => hi.injective (congrArg P.rank h)
  have he : Finset.univ.image x = (P.candidates hp A).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (P.mem_candidates hp A hv hd ha (x k)
        (hu k).isUniquelyConstructable)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, ← hlen]
      exact List.toFinset_card_le _
  constructor
  · intro hσ
    choose y hy using fun r => P.tree_surjective G hv hc r (σ r)
    have ey : P.family hv y = σ := funext hy
    have hm := P.mem_candidates hp A hv hd ha y (ey.symm ▸ hσ)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (he.symm ▸ (List.mem_toFinset.mpr hm) :
      y ∈ Finset.univ.image x)
    exact ⟨k, (congrArg (P.family hv) hk).trans ey⟩
  · rintro ⟨k, rfl⟩
    exact (hu k).isUniquelyConstructable

end Rows

/-- SI Theorem 1 on a specified graph, together with the exact cardinality and
an integer witness for each family. -/
def CertifiedSI1 (G : Fin N → Fin N → Prop) (q : ℕ) : Prop :=
  (∀ σ, IsUniquelyConstructable G σ ↔ IsDominant G σ) ∧
    ∃ (f : Fin q → TreeFamily G) (L : Fin q → Fin N → Fin N → ℤ),
      Function.Injective f ∧ (∀ k, IntegerDominates (f k) (L k)) ∧
        ∀ σ, IsUniquelyConstructable G σ ↔ ∃ k, f k = σ

theorem certifiedSI1_of_cover {q : ℕ} {f : Fin q → TreeFamily G} {L : Fin q → Fin N → Fin N → ℤ}
    (hi : Function.Injective f) (hc : ∀ k, IntegerDominates (f k) (L k))
    (hu : ∀ σ, IsUniquelyConstructable G σ ↔ ∃ k, f k = σ) : CertifiedSI1 G q := by
  refine ⟨fun σ => ⟨fun hσ => ?_, IsDominant.isUniquelyConstructable⟩, f, L, hi, hc, hu⟩
  obtain ⟨k, rfl⟩ := (hu σ).mp hσ
  exact (hc k).isDominant

end FancherHorowitz.FixedWDAndSI1
