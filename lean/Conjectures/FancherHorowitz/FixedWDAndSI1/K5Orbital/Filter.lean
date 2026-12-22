import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Exchanges

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

def index (x : ℕ) : I := ⟨x % 125, Nat.mod_lt _ (by decide)⟩

def samePair (a b c d : V) : Bool :=
  (a == c && b == d) || (a == d && b == c)

/-- Check that the second tree really changes and that each unordered pair
of parents is preserved. All four maps come from the validated tree table. -/
def exchange (r s : V) (i j a b : I) : Bool :=
  let p := parent r i
  let q := parent s j
  let u := parent r a
  let w := parent s b
  (List.finRange 5).any (fun v => q v != w v) &&
    (List.finRange 5).all (fun v => samePair (q v) (p v) (w v) (u v))

def keep (r s : V) (i j : I) : Bool :=
  let h := hint r s i j
  h == 0 || !exchange r s i j (index ((h-1)/128)) (index ((h-1)%128))

def cut (r s : V) (i : I) (xs : List I) := xs.filter (keep r s i)

theorem keep_unique {x : V → I} (hu : IsUniquelyConstructable G (family x))
    {r s : V} (hrs : r < s) : keep r s (x r) (x s) = true := by
  suffices h : ∀ a b, exchange r s (x r) (x s) a b = false by simp [keep, h]
  intro a b
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hne, hp⟩ := Bool.and_eq_true_iff.mp he
  have eq := unique_pair hu hrs (tree s b) (tree r a) (fun v => by
    simpa only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, family, tree]
      using List.all_eq_true.mp hp v (List.mem_finRange _))
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hne
  have e : parent s (x s) v = parent s b v :=
    congrFun (congrArg RootedTree.parent eq.symm) v
  simp [e] at hv

theorem mem_cut {x : V → I} (hu : IsUniquelyConstructable G (family x))
    {r s : V} (hrs : r < s) {xs : List I} (hm : x s ∈ xs) :
    x s ∈ cut r s (x r) xs := List.mem_filter.mpr ⟨hm, keep_unique hu hrs⟩

abbrev Tail := I × I × I × I

/-- For each fixed tree at 0, filter every remaining list against each new
coordinate. Every exclusion has its own exchange proof via keep_unique. -/
def candidates (i : I) : List Tail :=
  let all := List.finRange 125
  let b := cut 0 2 i all
  let c := cut 0 3 i all
  let d := cut 0 4 i all
  (cut 0 1 i all).flatMap fun j =>
    let c' := cut 1 3 j c
    let d' := cut 1 4 j d
    (cut 1 2 j b).flatMap fun k =>
      let d'' := cut 2 4 k d'
      (cut 2 3 k c').flatMap fun l =>
        (cut 3 4 l d'').map fun m => (j,k,l,m)

theorem mem_candidates {x : V → I} (hu : IsUniquelyConstructable G (family x)) :
    (x 1, x 2, x 3, x 4) ∈ candidates (x 0) := by
  refine List.mem_flatMap.mpr ⟨x 1, ?_, List.mem_flatMap.mpr ⟨x 2, ?_,
    List.mem_flatMap.mpr ⟨x 3, ?_, List.mem_map.mpr ⟨x 4, ?_, rfl⟩⟩⟩⟩
  all_goals
    repeat apply mem_cut hu (by decide)
    exact List.mem_finRange _

end FancherHorowitz.FixedWDAndSI1.K5Orbital
