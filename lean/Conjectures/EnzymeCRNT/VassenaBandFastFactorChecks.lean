import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandFastFactorChecks
open Conjectures.EnzymeCRNT.VassenaBandFastCore
open Conjectures.EnzymeCRNT.VassenaBandFastData

theorem c2_eq : c2Blocks = coefficients8.c2.blocks := by decide +kernel
theorem c3_eq : c3Blocks = coefficients8.c3.blocks := by decide +kernel
theorem c4_eq : c4Blocks = coefficients8.c4.blocks := by decide +kernel
theorem P5_eq : P5Blocks = coefficients8.P5.blocks := by decide +kernel
theorem remainder_eq : P6m6N6Blocks = P6m6N6_8.blocks := by decide +kernel
theorem l5_eq : l5Blocks = l5_8.blocks := by decide +kernel
theorem d2_eq : d2Map.toList = deltaTwo8.blocks := by decide +kernel
theorem negD2_eq : negD2Map.toList = (-deltaTwo8).blocks := by decide +kernel
theorem negL5_eq : negL5Map.toList = (-l5_8).blocks := by decide +kernel
theorem W0_eq : W0Map.toList = W0_8.blocks := by decide +kernel

theorem d2_ordered : d2Map.bstOrdered = true := by decide +kernel
theorem negD2_ordered : negD2Map.bstOrdered = true := by decide +kernel
theorem d2c3_ordered : d2c3Map.bstOrdered = true := by decide +kernel
theorem negD2c2_ordered : negD2c2Map.bstOrdered = true := by decide +kernel
theorem negL5_ordered : negL5Map.bstOrdered = true := by decide +kernel
theorem W0_ordered : W0Map.bstOrdered = true := by decide +kernel

theorem c2_bounded : blocksBounded8 1 1 c2Blocks = true := by decide +kernel
theorem c3_bounded : blocksBounded8 1 1 c3Blocks = true := by decide +kernel
theorem c4_bounded : blocksBounded8 1 1 c4Blocks = true := by decide +kernel
theorem P5_bounded : blocksBounded8 1 1 P5Blocks = true := by decide +kernel
theorem remainder_bounded : blocksBounded8 1 1 P6m6N6Blocks = true := by decide +kernel
theorem l5_bounded : blocksBounded8 2 2 l5Blocks = true := by decide +kernel
theorem d2_bounded : blocksBounded8 3 3 d2Map.toList = true := by decide +kernel
theorem negD2_bounded : blocksBounded8 3 3 negD2Map.toList = true := by decide +kernel
theorem d2c3_bounded : blocksBounded8 3 3 d2c3Map.toList = true := by decide +kernel
theorem negD2c2_bounded : blocksBounded8 3 3 negD2c2Map.toList = true := by decide +kernel
theorem negL5_bounded : blocksBounded8 2 2 negL5Map.toList = true := by decide +kernel
theorem W0_bounded : blocksBounded8 3 3 W0Map.toList = true := by decide +kernel

private def treeKeys : KeyTree → List Nat
  | .leaf => []
  | .node k l r => treeKeys l ++ k :: treeKeys r

private theorem mem_treeKeys {k : Nat} {t : KeyTree} (h : t.mem k = true) : k ∈ treeKeys t := by
  induction t with
  | leaf => simp [KeyTree.mem] at h
  | node j l r il ir =>
    by_cases hj : k = j
    · simp [treeKeys, hj]
    · by_cases hlt : k < j
      · have hl : l.mem k = true := by simpa [KeyTree.mem, hj, hlt] using h
        simp [treeKeys, il hl]
      · have hr : r.mem k = true := by simpa [KeyTree.mem, hj, hlt] using h
        simp [treeKeys, ir hr]

private theorem sound_of_keys {t : KeyTree} {ks : List Nat} (he : treeKeys t = ks) :
    ∀ k, t.mem k = true → k ∈ ks := fun _ h => he ▸ mem_treeKeys h

theorem d2c3KeysTree_sound : ∀ k, d2c3KeysTree.mem k = true → k ∈ d2c3Map.toList.map Prod.fst :=
  sound_of_keys (by decide +kernel)
theorem negD2c2KeysTree_sound : ∀ k, negD2c2KeysTree.mem k = true → k ∈ negD2c2Map.toList.map Prod.fst :=
  sound_of_keys (by decide +kernel)

private abbrev Within (a b : List Nat) := ∀ k ∈ a, k ∈ b

private theorem withinJoin {a b c : List Nat} (ha : Within a c) (hb : Within b c) :
    Within (a ++ b) c := fun k hk => (List.mem_append.mp hk).elim (ha k) (hb k)

private theorem soundSlice {t : KeyTree} {src dst : List Nat} {o n : Nat}
    (he : treeKeys t = (src.drop o).take n) (hs : Within src dst) :
    ∀ k, t.mem k = true → k ∈ dst := by
  intro k h
  have hm := mem_treeKeys h
  rw [he] at hm
  exact hs k (List.mem_of_mem_drop (List.mem_of_mem_take hm))

private theorem soundNode {j : Nat} {l r : KeyTree} {xs : List Nat}
    (hj : j ∈ xs) (hl : ∀ k, l.mem k = true → k ∈ xs)
    (hr : ∀ k, r.mem k = true → k ∈ xs) :
    ∀ k, (KeyTree.node j l r).mem k = true → k ∈ xs := by
  intro k h
  by_cases he : k = j
  · exact he ▸ hj
  · by_cases hlt : k < j
    · exact hl k (by simpa [KeyTree.mem, he, hlt] using h)
    · exact hr k (by simpa [KeyTree.mem, he, hlt] using h)

private theorem increasingAppend (xs : List Nat) (y : Nat) (ys : List Nat)
    (hx : increasing (xs ++ [y]) = true) (hy : increasing (y :: ys) = true) :
    increasing (xs ++ y :: ys) = true := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    cases xs with
    | nil => simpa [increasing, hy] using hx
    | cons b rest =>
      have hh := Bool.and_eq_true_iff.mp hx
      exact Bool.and_eq_true_iff.mpr ⟨hh.1, ih hh.2⟩

private theorem increasingJoin {xs ys : List Nat} {y : Nat} (h : ys.head? = some y)
    (hx : increasing (xs ++ [y]) = true) (hy : increasing ys = true) :
    increasing (xs ++ ys) = true := by
  cases ys with
  | nil => cases h
  | cons a rest =>
    cases h
    exact increasingAppend xs _ rest hx hy

private def grid (t : KeyTree) (a b : List Nat) : Bool :=
  a.all fun i => b.all fun j => t.mem (i+j)

private theorem gridLeft {t : KeyTree} {a b c : List Nat}
    (h : grid t a c = true) (g : grid t b c = true) : grid t (a++b) c = true := by
  change ((a ++ b).all _) = true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h, g⟩

private theorem gridRight {t : KeyTree} {a b c : List Nat}
    (h : grid t a b = true) (g : grid t a c = true) : grid t a (b++c) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp h i hi, List.all_eq_true.mp g i hi⟩

private theorem coversOfGrid {t : KeyTree} {s l : Blocks8} {a b : List Nat}
    (ha : s.map Prod.fst = a) (hb : l.map Prod.fst = b) (hc : grid t a b = true) :
    coversMap t s l = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  exact List.all_eq_true.mp (List.all_eq_true.mp hc u.1 (ha ▸ List.mem_map_of_mem hu)) v.1
    (hb ▸ List.mem_map_of_mem hv)

private def sliceCheck (s : Blocks8) (l out : BlockMap) (k : Nat) : Bool :=
  match out.lookup k with
  | none => false
  | some v => decide (v = cauchyMapAt8 k s l)

private theorem lookupInList {k : Nat} {v : Poly8} {t : BlockMap} :
    t.lookup k = some v → (k, v) ∈ t.toList := by
  induction t with
  | empty => intro h; cases h
  | node j p l r il ir =>
    intro h
    by_cases he : k = j
    · subst k
      simp only [BlockMap.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst v
      exact List.mem_append_right _ (.head _)
    · by_cases hlt : k < j
      · exact List.mem_append_left _ (il (by simpa [BlockMap.lookup, he, hlt] using h))
      · exact List.mem_append_right _ (.tail _ (ir (by simpa [BlockMap.lookup, he, hlt] using h)))

private theorem slicesOfCheck {s : Blocks8} {l out : BlockMap} {ks : List Nat}
    (hks : out.toList.map Prod.fst = ks) (hc : ks.all (sliceCheck s l out) = true) :
    ∀ k v, out.lookup k = some v → v = cauchyMapAt8 k s l := by
  intro k v hv
  have hmem : (k,v) ∈ out.toList := lookupInList hv
  have h := List.all_eq_true.mp hc k (hks ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
  simpa [sliceCheck, hv] using h

private theorem allJoin {p : Nat → Bool} {a b : List Nat}
    (h : a.all p = true) (g : b.all p = true) : (a++b).all p = true := by
  rw [List.all_append, h, g]; rfl

-- Generated finite certificates.

private theorem within0 : Within shard00 allBandKeys := fun _ h => (List.mem_append_left _ h)

private theorem within1 : Within shard01 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_left _ h))

private theorem within2 : Within shard02 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_left _ h)))

private theorem within3 : Within shard03 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_left _ h))))

private theorem within4 : Within shard04 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_left _ h)))))

private theorem within5 : Within shard05 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_left _ h))))))

private theorem within6 : Within shard06 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_left _ h)))))))

private theorem within7 : Within shard07 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_left _ h))))))))

private theorem within8 : Within shard08 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_left _ h)))))))))

private theorem within9 : Within shard09 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_left _ h))))))))))

private theorem within10 : Within shard10 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_left _ h)))))))))))

private theorem within11 : Within shard11 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_left _ h))))))))))))

private theorem within12 : Within shard12 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_left _ h)))))))))))))

private theorem within13 : Within shard13 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_left _ h))))))))))))))

private theorem within14 : Within shard14 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_left _ h)))))))))))))))

private theorem within15 : Within shard15 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_left _ h))))))))))))))))

private theorem within16 : Within shard16 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_left _ h)))))))))))))))))

private theorem within17 : Within shard17 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_left _ h))))))))))))))))))

private theorem within18 : Within shard18 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_left _ h)))))))))))))))))))

private theorem within19 : Within shard19 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_left _ h))))))))))))))))))))

private theorem within20 : Within shard20 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_left _ h)))))))))))))))))))))

private theorem within21 : Within shard21 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_left _ h))))))))))))))))))))))

private theorem within22 : Within shard22 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_left _ h)))))))))))))))))))))))

private theorem within23 : Within shard23 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_left _ h))))))))))))))))))))))))

private theorem within24 : Within shard24 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_left _ h)))))))))))))))))))))))))

private theorem within25 : Within shard25 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_left _ h))))))))))))))))))))))))))

private theorem within26 : Within shard26 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_left _ h)))))))))))))))))))))))))))

private theorem within27 : Within shard27 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_left _ h))))))))))))))))))))))))))))

private theorem within28 : Within shard28 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_left _ h)))))))))))))))))))))))))))))

private theorem within29 : Within shard29 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_left _ h))))))))))))))))))))))))))))))

private theorem within30 : Within shard30 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_left _ h)))))))))))))))))))))))))))))))

private theorem within31 : Within shard31 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_left _ h))))))))))))))))))))))))))))))))

private theorem within32 : Within shard32 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))

private theorem within33 : Within shard33 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))

private theorem within34 : Within shard34 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))

private theorem within35 : Within shard35 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))

private theorem within36 : Within shard36 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))

private theorem within37 : Within shard37 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))

private theorem within38 : Within shard38 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))

private theorem within39 : Within shard39 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))

private theorem within40 : Within shard40 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))

private theorem within41 : Within shard41 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))

private theorem within42 : Within shard42 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))

private theorem within43 : Within shard43 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))

private theorem within44 : Within shard44 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))

private theorem within45 : Within shard45 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))

private theorem within46 : Within shard46 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))

private theorem within47 : Within shard47 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within48 : Within shard48 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within49 : Within shard49 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within50 : Within shard50 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within51 : Within shard51 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within52 : Within shard52 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within53 : Within shard53 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within54 : Within shard54 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within55 : Within shard55 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within56 : Within shard56 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within57 : Within shard57 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within58 : Within shard58 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within59 : Within shard59 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_right shard58 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within60 : Within shard60 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_right shard58 (List.mem_append_right shard59 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within61 : Within shard61 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_right shard58 (List.mem_append_right shard59 (List.mem_append_right shard60 (List.mem_append_left _ h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within62 : Within shard62 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_right shard58 (List.mem_append_right shard59 (List.mem_append_right shard60 (List.mem_append_right shard61 (List.mem_append_left _ h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem within63 : Within shard63 allBandKeys := fun _ h => (List.mem_append_right shard00 (List.mem_append_right shard01 (List.mem_append_right shard02 (List.mem_append_right shard03 (List.mem_append_right shard04 (List.mem_append_right shard05 (List.mem_append_right shard06 (List.mem_append_right shard07 (List.mem_append_right shard08 (List.mem_append_right shard09 (List.mem_append_right shard10 (List.mem_append_right shard11 (List.mem_append_right shard12 (List.mem_append_right shard13 (List.mem_append_right shard14 (List.mem_append_right shard15 (List.mem_append_right shard16 (List.mem_append_right shard17 (List.mem_append_right shard18 (List.mem_append_right shard19 (List.mem_append_right shard20 (List.mem_append_right shard21 (List.mem_append_right shard22 (List.mem_append_right shard23 (List.mem_append_right shard24 (List.mem_append_right shard25 (List.mem_append_right shard26 (List.mem_append_right shard27 (List.mem_append_right shard28 (List.mem_append_right shard29 (List.mem_append_right shard30 (List.mem_append_right shard31 (List.mem_append_right shard32 (List.mem_append_right shard33 (List.mem_append_right shard34 (List.mem_append_right shard35 (List.mem_append_right shard36 (List.mem_append_right shard37 (List.mem_append_right shard38 (List.mem_append_right shard39 (List.mem_append_right shard40 (List.mem_append_right shard41 (List.mem_append_right shard42 (List.mem_append_right shard43 (List.mem_append_right shard44 (List.mem_append_right shard45 (List.mem_append_right shard46 (List.mem_append_right shard47 (List.mem_append_right shard48 (List.mem_append_right shard49 (List.mem_append_right shard50 (List.mem_append_right shard51 (List.mem_append_right shard52 (List.mem_append_right shard53 (List.mem_append_right shard54 (List.mem_append_right shard55 (List.mem_append_right shard56 (List.mem_append_right shard57 (List.mem_append_right shard58 (List.mem_append_right shard59 (List.mem_append_right shard60 (List.mem_append_right shard61 (List.mem_append_right shard62 h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem treePart0000000 : ∀ k, allKeysTree_sub_0000000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard00) (o := 0) (n := 113) (by decide +kernel) within0

private theorem treePart0000001 : ∀ k, allKeysTree_sub_0000001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard00) (o := 114) (n := 113) (by decide +kernel) within0

private theorem treePart0000010 : ∀ k, allKeysTree_sub_0000010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard01) (o := 1) (n := 113) (by decide +kernel) within1

private theorem treePart0000011 : ∀ k, allKeysTree_sub_0000011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard01) (o := 115) (n := 113) (by decide +kernel) within1

private theorem treePart0000100 : ∀ k, allKeysTree_sub_0000100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard02) (o := 1) (n := 113) (by decide +kernel) within2

private theorem treePart0000101 : ∀ k, allKeysTree_sub_0000101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard02) (o := 115) (n := 113) (by decide +kernel) within2

private theorem treePart0000110 : ∀ k, allKeysTree_sub_0000110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard03) (o := 1) (n := 113) (by decide +kernel) within3

private theorem treePart0000111 : ∀ k, allKeysTree_sub_0000111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard03) (o := 115) (n := 113) (by decide +kernel) within3

private theorem treePart0001000 : ∀ k, allKeysTree_sub_0001000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard04) (o := 1) (n := 113) (by decide +kernel) within4

private theorem treePart0001001 : ∀ k, allKeysTree_sub_0001001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard04) (o := 115) (n := 113) (by decide +kernel) within4

private theorem treePart0001010 : ∀ k, allKeysTree_sub_0001010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard05) (o := 1) (n := 113) (by decide +kernel) within5

private theorem treePart0001011 : ∀ k, allKeysTree_sub_0001011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard05) (o := 115) (n := 113) (by decide +kernel) within5

private theorem treePart0001100 : ∀ k, allKeysTree_sub_0001100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard06) (o := 1) (n := 113) (by decide +kernel) within6

private theorem treePart0001101 : ∀ k, allKeysTree_sub_0001101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard06) (o := 115) (n := 113) (by decide +kernel) within6

private theorem treePart0001110 : ∀ k, allKeysTree_sub_0001110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard07) (o := 1) (n := 113) (by decide +kernel) within7

private theorem treePart0001111 : ∀ k, allKeysTree_sub_0001111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard07) (o := 115) (n := 113) (by decide +kernel) within7

private theorem treePart0010000 : ∀ k, allKeysTree_sub_0010000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard08) (o := 1) (n := 113) (by decide +kernel) within8

private theorem treePart0010001 : ∀ k, allKeysTree_sub_0010001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard08) (o := 115) (n := 113) (by decide +kernel) within8

private theorem treePart0010010 : ∀ k, allKeysTree_sub_0010010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard09) (o := 1) (n := 113) (by decide +kernel) within9

private theorem treePart0010011 : ∀ k, allKeysTree_sub_0010011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard09) (o := 115) (n := 113) (by decide +kernel) within9

private theorem treePart0010100 : ∀ k, allKeysTree_sub_0010100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard10) (o := 1) (n := 113) (by decide +kernel) within10

private theorem treePart0010101 : ∀ k, allKeysTree_sub_0010101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard10) (o := 115) (n := 113) (by decide +kernel) within10

private theorem treePart0010110 : ∀ k, allKeysTree_sub_0010110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard11) (o := 1) (n := 113) (by decide +kernel) within11

private theorem treePart0010111 : ∀ k, allKeysTree_sub_0010111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard11) (o := 115) (n := 113) (by decide +kernel) within11

private theorem treePart0011000 : ∀ k, allKeysTree_sub_0011000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard12) (o := 1) (n := 113) (by decide +kernel) within12

private theorem treePart0011001 : ∀ k, allKeysTree_sub_0011001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard12) (o := 115) (n := 113) (by decide +kernel) within12

private theorem treePart0011010 : ∀ k, allKeysTree_sub_0011010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard13) (o := 1) (n := 113) (by decide +kernel) within13

private theorem treePart0011011 : ∀ k, allKeysTree_sub_0011011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard13) (o := 115) (n := 113) (by decide +kernel) within13

private theorem treePart0011100 : ∀ k, allKeysTree_sub_0011100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard14) (o := 1) (n := 113) (by decide +kernel) within14

private theorem treePart0011101 : ∀ k, allKeysTree_sub_0011101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard14) (o := 115) (n := 113) (by decide +kernel) within14

private theorem treePart0011110 : ∀ k, allKeysTree_sub_0011110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard15) (o := 1) (n := 113) (by decide +kernel) within15

private theorem treePart0011111 : ∀ k, allKeysTree_sub_0011111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard15) (o := 115) (n := 113) (by decide +kernel) within15

private theorem treePart0100000 : ∀ k, allKeysTree_sub_0100000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard16) (o := 1) (n := 113) (by decide +kernel) within16

private theorem treePart0100001 : ∀ k, allKeysTree_sub_0100001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard16) (o := 115) (n := 113) (by decide +kernel) within16

private theorem treePart0100010 : ∀ k, allKeysTree_sub_0100010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard17) (o := 1) (n := 113) (by decide +kernel) within17

private theorem treePart0100011 : ∀ k, allKeysTree_sub_0100011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard17) (o := 115) (n := 113) (by decide +kernel) within17

private theorem treePart0100100 : ∀ k, allKeysTree_sub_0100100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard18) (o := 1) (n := 113) (by decide +kernel) within18

private theorem treePart0100101 : ∀ k, allKeysTree_sub_0100101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard18) (o := 115) (n := 113) (by decide +kernel) within18

private theorem treePart0100110 : ∀ k, allKeysTree_sub_0100110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard19) (o := 1) (n := 113) (by decide +kernel) within19

private theorem treePart0100111 : ∀ k, allKeysTree_sub_0100111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard19) (o := 115) (n := 113) (by decide +kernel) within19

private theorem treePart0101000 : ∀ k, allKeysTree_sub_0101000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard20) (o := 1) (n := 113) (by decide +kernel) within20

private theorem treePart0101001 : ∀ k, allKeysTree_sub_0101001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard20) (o := 115) (n := 113) (by decide +kernel) within20

private theorem treePart0101010 : ∀ k, allKeysTree_sub_0101010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard21) (o := 1) (n := 113) (by decide +kernel) within21

private theorem treePart0101011 : ∀ k, allKeysTree_sub_0101011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard21) (o := 115) (n := 113) (by decide +kernel) within21

private theorem treePart0101100 : ∀ k, allKeysTree_sub_0101100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard22) (o := 1) (n := 113) (by decide +kernel) within22

private theorem treePart0101101 : ∀ k, allKeysTree_sub_0101101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard22) (o := 115) (n := 113) (by decide +kernel) within22

private theorem treePart0101110 : ∀ k, allKeysTree_sub_0101110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard23) (o := 1) (n := 113) (by decide +kernel) within23

private theorem treePart0101111 : ∀ k, allKeysTree_sub_0101111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard23) (o := 115) (n := 113) (by decide +kernel) within23

private theorem treePart0110000 : ∀ k, allKeysTree_sub_0110000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard24) (o := 1) (n := 113) (by decide +kernel) within24

private theorem treePart0110001 : ∀ k, allKeysTree_sub_0110001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard24) (o := 115) (n := 113) (by decide +kernel) within24

private theorem treePart0110010 : ∀ k, allKeysTree_sub_0110010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard25) (o := 1) (n := 113) (by decide +kernel) within25

private theorem treePart0110011 : ∀ k, allKeysTree_sub_0110011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard25) (o := 115) (n := 113) (by decide +kernel) within25

private theorem treePart0110100 : ∀ k, allKeysTree_sub_0110100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard26) (o := 1) (n := 113) (by decide +kernel) within26

private theorem treePart0110101 : ∀ k, allKeysTree_sub_0110101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard26) (o := 115) (n := 113) (by decide +kernel) within26

private theorem treePart0110110 : ∀ k, allKeysTree_sub_0110110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard27) (o := 1) (n := 113) (by decide +kernel) within27

private theorem treePart0110111 : ∀ k, allKeysTree_sub_0110111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard27) (o := 115) (n := 113) (by decide +kernel) within27

private theorem treePart0111000 : ∀ k, allKeysTree_sub_0111000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard28) (o := 1) (n := 113) (by decide +kernel) within28

private theorem treePart0111001 : ∀ k, allKeysTree_sub_0111001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard28) (o := 115) (n := 113) (by decide +kernel) within28

private theorem treePart0111010 : ∀ k, allKeysTree_sub_0111010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard29) (o := 1) (n := 113) (by decide +kernel) within29

private theorem treePart0111011 : ∀ k, allKeysTree_sub_0111011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard29) (o := 115) (n := 113) (by decide +kernel) within29

private theorem treePart0111100 : ∀ k, allKeysTree_sub_0111100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard30) (o := 1) (n := 113) (by decide +kernel) within30

private theorem treePart0111101 : ∀ k, allKeysTree_sub_0111101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard30) (o := 115) (n := 113) (by decide +kernel) within30

private theorem treePart0111110 : ∀ k, allKeysTree_sub_0111110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard31) (o := 1) (n := 113) (by decide +kernel) within31

private theorem treePart0111111 : ∀ k, allKeysTree_sub_0111111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard31) (o := 115) (n := 113) (by decide +kernel) within31

private theorem treePart1000000 : ∀ k, allKeysTree_sub_1000000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard32) (o := 1) (n := 113) (by decide +kernel) within32

private theorem treePart1000001 : ∀ k, allKeysTree_sub_1000001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard32 ++ shard33)) (o := 115) (n := 113) (by decide +kernel) (withinJoin within32 within33)

private theorem treePart1000010 : ∀ k, allKeysTree_sub_1000010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard33) (o := 2) (n := 113) (by decide +kernel) within33

private theorem treePart1000011 : ∀ k, allKeysTree_sub_1000011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard33 ++ shard34)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within33 within34)

private theorem treePart1000100 : ∀ k, allKeysTree_sub_1000100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard34) (o := 2) (n := 113) (by decide +kernel) within34

private theorem treePart1000101 : ∀ k, allKeysTree_sub_1000101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard34 ++ shard35)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within34 within35)

private theorem treePart1000110 : ∀ k, allKeysTree_sub_1000110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard35) (o := 2) (n := 113) (by decide +kernel) within35

private theorem treePart1000111 : ∀ k, allKeysTree_sub_1000111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard35 ++ shard36)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within35 within36)

private theorem treePart1001000 : ∀ k, allKeysTree_sub_1001000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard36) (o := 2) (n := 113) (by decide +kernel) within36

private theorem treePart1001001 : ∀ k, allKeysTree_sub_1001001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard36 ++ shard37)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within36 within37)

private theorem treePart1001010 : ∀ k, allKeysTree_sub_1001010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard37) (o := 2) (n := 113) (by decide +kernel) within37

private theorem treePart1001011 : ∀ k, allKeysTree_sub_1001011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard37 ++ shard38)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within37 within38)

private theorem treePart1001100 : ∀ k, allKeysTree_sub_1001100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard38) (o := 2) (n := 113) (by decide +kernel) within38

private theorem treePart1001101 : ∀ k, allKeysTree_sub_1001101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard38 ++ shard39)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within38 within39)

private theorem treePart1001110 : ∀ k, allKeysTree_sub_1001110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard39) (o := 2) (n := 113) (by decide +kernel) within39

private theorem treePart1001111 : ∀ k, allKeysTree_sub_1001111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard39 ++ shard40)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within39 within40)

private theorem treePart1010000 : ∀ k, allKeysTree_sub_1010000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard40) (o := 2) (n := 113) (by decide +kernel) within40

private theorem treePart1010001 : ∀ k, allKeysTree_sub_1010001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard40 ++ shard41)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within40 within41)

private theorem treePart1010010 : ∀ k, allKeysTree_sub_1010010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard41) (o := 2) (n := 113) (by decide +kernel) within41

private theorem treePart1010011 : ∀ k, allKeysTree_sub_1010011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard41 ++ shard42)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within41 within42)

private theorem treePart1010100 : ∀ k, allKeysTree_sub_1010100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard42) (o := 2) (n := 113) (by decide +kernel) within42

private theorem treePart1010101 : ∀ k, allKeysTree_sub_1010101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard42 ++ shard43)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within42 within43)

private theorem treePart1010110 : ∀ k, allKeysTree_sub_1010110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard43) (o := 2) (n := 113) (by decide +kernel) within43

private theorem treePart1010111 : ∀ k, allKeysTree_sub_1010111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard43 ++ shard44)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within43 within44)

private theorem treePart1011000 : ∀ k, allKeysTree_sub_1011000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard44) (o := 2) (n := 113) (by decide +kernel) within44

private theorem treePart1011001 : ∀ k, allKeysTree_sub_1011001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard44 ++ shard45)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within44 within45)

private theorem treePart1011010 : ∀ k, allKeysTree_sub_1011010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard45) (o := 2) (n := 113) (by decide +kernel) within45

private theorem treePart1011011 : ∀ k, allKeysTree_sub_1011011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard45 ++ shard46)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within45 within46)

private theorem treePart1011100 : ∀ k, allKeysTree_sub_1011100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard46) (o := 2) (n := 113) (by decide +kernel) within46

private theorem treePart1011101 : ∀ k, allKeysTree_sub_1011101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard46 ++ shard47)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within46 within47)

private theorem treePart1011110 : ∀ k, allKeysTree_sub_1011110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard47) (o := 2) (n := 113) (by decide +kernel) within47

private theorem treePart1011111 : ∀ k, allKeysTree_sub_1011111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard47 ++ shard48)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within47 within48)

private theorem treePart1100000 : ∀ k, allKeysTree_sub_1100000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard48) (o := 2) (n := 113) (by decide +kernel) within48

private theorem treePart1100001 : ∀ k, allKeysTree_sub_1100001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard48 ++ shard49)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within48 within49)

private theorem treePart1100010 : ∀ k, allKeysTree_sub_1100010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard49) (o := 2) (n := 113) (by decide +kernel) within49

private theorem treePart1100011 : ∀ k, allKeysTree_sub_1100011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard49 ++ shard50)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within49 within50)

private theorem treePart1100100 : ∀ k, allKeysTree_sub_1100100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard50) (o := 2) (n := 113) (by decide +kernel) within50

private theorem treePart1100101 : ∀ k, allKeysTree_sub_1100101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard50 ++ shard51)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within50 within51)

private theorem treePart1100110 : ∀ k, allKeysTree_sub_1100110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard51) (o := 2) (n := 113) (by decide +kernel) within51

private theorem treePart1100111 : ∀ k, allKeysTree_sub_1100111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard51 ++ shard52)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within51 within52)

private theorem treePart1101000 : ∀ k, allKeysTree_sub_1101000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard52) (o := 2) (n := 113) (by decide +kernel) within52

private theorem treePart1101001 : ∀ k, allKeysTree_sub_1101001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard52 ++ shard53)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within52 within53)

private theorem treePart1101010 : ∀ k, allKeysTree_sub_1101010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard53) (o := 2) (n := 113) (by decide +kernel) within53

private theorem treePart1101011 : ∀ k, allKeysTree_sub_1101011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard53 ++ shard54)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within53 within54)

private theorem treePart1101100 : ∀ k, allKeysTree_sub_1101100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard54) (o := 2) (n := 113) (by decide +kernel) within54

private theorem treePart1101101 : ∀ k, allKeysTree_sub_1101101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard54 ++ shard55)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within54 within55)

private theorem treePart1101110 : ∀ k, allKeysTree_sub_1101110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard55) (o := 2) (n := 113) (by decide +kernel) within55

private theorem treePart1101111 : ∀ k, allKeysTree_sub_1101111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard55 ++ shard56)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within55 within56)

private theorem treePart1110000 : ∀ k, allKeysTree_sub_1110000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard56) (o := 2) (n := 113) (by decide +kernel) within56

private theorem treePart1110001 : ∀ k, allKeysTree_sub_1110001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard56 ++ shard57)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within56 within57)

private theorem treePart1110010 : ∀ k, allKeysTree_sub_1110010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard57) (o := 2) (n := 113) (by decide +kernel) within57

private theorem treePart1110011 : ∀ k, allKeysTree_sub_1110011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard57 ++ shard58)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within57 within58)

private theorem treePart1110100 : ∀ k, allKeysTree_sub_1110100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard58) (o := 2) (n := 113) (by decide +kernel) within58

private theorem treePart1110101 : ∀ k, allKeysTree_sub_1110101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard58 ++ shard59)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within58 within59)

private theorem treePart1110110 : ∀ k, allKeysTree_sub_1110110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard59) (o := 2) (n := 113) (by decide +kernel) within59

private theorem treePart1110111 : ∀ k, allKeysTree_sub_1110111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard59 ++ shard60)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within59 within60)

private theorem treePart1111000 : ∀ k, allKeysTree_sub_1111000.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard60) (o := 2) (n := 113) (by decide +kernel) within60

private theorem treePart1111001 : ∀ k, allKeysTree_sub_1111001.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard60 ++ shard61)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within60 within61)

private theorem treePart1111010 : ∀ k, allKeysTree_sub_1111010.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard61) (o := 2) (n := 113) (by decide +kernel) within61

private theorem treePart1111011 : ∀ k, allKeysTree_sub_1111011.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard61 ++ shard62)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within61 within62)

private theorem treePart1111100 : ∀ k, allKeysTree_sub_1111100.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard62) (o := 2) (n := 113) (by decide +kernel) within62

private theorem treePart1111101 : ∀ k, allKeysTree_sub_1111101.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := (shard62 ++ shard63)) (o := 116) (n := 113) (by decide +kernel) (withinJoin within62 within63)

private theorem treePart1111110 : ∀ k, allKeysTree_sub_1111110.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard63) (o := 2) (n := 113) (by decide +kernel) within63

private theorem treePart1111111 : ∀ k, allKeysTree_sub_1111111.mem k = true → k ∈ allBandKeys :=
  soundSlice (src := shard63) (o := 116) (n := 112) (by decide +kernel) within63

theorem allKeysTree_sound : ∀ k, allKeysTree.mem k = true → k ∈ allBandKeys :=
 (soundNode (within32 268705794 (by decide +kernel))
 (soundNode (within16 17830160 (by decide +kernel))
 (soundNode (within8 1318914 (by decide +kernel))
 (soundNode (within4 205569 (by decide +kernel))
 (soundNode (within2 73779 (by decide +kernel))
 (soundNode (within1 12338 (by decide +kernel))
 (soundNode (within0 4608 (by decide +kernel))
 treePart0000000
 treePart0000001)
 (soundNode (within1 65840 (by decide +kernel))
 treePart0000010
 treePart0000011))
 (soundNode (within3 135712 (by decide +kernel))
 (soundNode (within2 82176 (by decide +kernel))
 treePart0000100
 treePart0000101)
 (soundNode (within3 147712 (by decide +kernel))
 treePart0000110
 treePart0000111)))
 (soundNode (within6 1118483 (by decide +kernel))
 (soundNode (within5 1056802 (by decide +kernel))
 (soundNode (within4 1048836 (by decide +kernel))
 treePart0001000
 treePart0001001)
 (soundNode (within5 1064977 (by decide +kernel))
 treePart0001010
 treePart0001011))
 (soundNode (within7 1184020 (by decide +kernel))
 (soundNode (within6 1126688 (by decide +kernel))
 treePart0001100
 treePart0001101)
 (soundNode (within7 1245203 (by decide +kernel))
 treePart0001110
 treePart0001111))))
 (soundNode (within12 3346434 (by decide +kernel))
 (soundNode (within10 2232576 (by decide +kernel))
 (soundNode (within9 2113808 (by decide +kernel))
 (soundNode (within8 2101776 (by decide +kernel))
 treePart0010000
 treePart0010001)
 (soundNode (within9 2170929 (by decide +kernel))
 treePart0010010
 treePart0010011))
 (soundNode (within11 3153924 (by decide +kernel))
 (soundNode (within10 2302209 (by decide +kernel))
 treePart0010100
 treePart0010101)
 (soundNode (within11 3219457 (by decide +kernel))
 treePart0010110
 treePart0010111)))
 (soundNode (within14 16847152 (by decide +kernel))
 (soundNode (within13 16781617 (by decide +kernel))
 (soundNode (within12 4325378 (by decide +kernel))
 treePart0011000
 treePart0011001)
 (soundNode (within13 16790034 (by decide +kernel))
 treePart0011010
 treePart0011011))
 (soundNode (within15 16916482 (by decide +kernel))
 (soundNode (within14 16855825 (by decide +kernel))
 treePart0011100
 treePart0011101)
 (soundNode (within15 16978435 (by decide +kernel))
 treePart0011110
 treePart0011111)))))
 (soundNode (within24 34672914 (by decide +kernel))
 (soundNode (within20 19075329 (by decide +kernel))
 (soundNode (within18 18022400 (by decide +kernel))
 (soundNode (within17 17895955 (by decide +kernel))
 (soundNode (within16 17838610 (by decide +kernel))
 treePart0100000
 treePart0100001)
 (soundNode (within17 17957122 (by decide +kernel))
 treePart0100010
 treePart0100011))
 (soundNode (within19 18939905 (by decide +kernel))
 (soundNode (within18 18878498 (by decide +kernel))
 treePart0100100
 treePart0100101)
 (soundNode (within19 18952465 (by decide +kernel))
 treePart0100110
 treePart0100111)))
 (soundNode (within22 33567264 (by decide +kernel))
 (soundNode (within21 20123648 (by decide +kernel))
 (soundNode (within20 19988481 (by decide +kernel))
 treePart0101000
 treePart0101001)
 (soundNode (within21 33554977 (by decide +kernel))
 treePart0101010
 treePart0101011))
 (soundNode (within23 33693968 (by decide +kernel))
 (soundNode (within22 33628450 (by decide +kernel))
 treePart0101100
 treePart0101101)
 (soundNode (within23 34611457 (by decide +kernel))
 treePart0101110
 treePart0101111))))
 (soundNode (within28 52498688 (by decide +kernel))
 (soundNode (within26 36770048 (by decide +kernel))
 (soundNode (within25 35660320 (by decide +kernel))
 (soundNode (within24 34738705 (by decide +kernel))
 treePart0110000
 treePart0110001)
 (soundNode (within25 35782914 (by decide +kernel))
 treePart0110010
 treePart0110011))
 (soundNode (within27 50409745 (by decide +kernel))
 (soundNode (within26 50336528 (by decide +kernel))
 treePart0110100
 treePart0110101)
 (soundNode (within27 51449904 (by decide +kernel))
 treePart0110110
 treePart0110111)))
 (soundNode (within30 268501764 (by decide +kernel))
 (soundNode (within29 268436243 (by decide +kernel))
 (soundNode (within28 68161584 (by decide +kernel))
 treePart0111000
 treePart0111001)
 (soundNode (within29 268444160 (by decide +kernel))
 treePart0111010
 treePart0111011))
 (soundNode (within31 268570657 (by decide +kernel))
 (soundNode (within30 268509713 (by decide +kernel))
 treePart0111100
 treePart0111101)
 (soundNode (within31 268632336 (by decide +kernel))
 treePart0111110
 treePart0111111))))))
 (soundNode (within48 321916928 (by decide +kernel))
 (soundNode (within40 286265361 (by decide +kernel))
 (soundNode (within36 270610449 (by decide +kernel))
 (soundNode (within34 269619200 (by decide +kernel))
 (soundNode (within33 269549572 (by decide +kernel))
 (soundNode (within32 269488640 (by decide +kernel))
 treePart1000000
 treePart1000001)
 (soundNode (within33 269557763 (by decide +kernel))
 treePart1000010
 treePart1000011))
 (soundNode (within35 270536705 (by decide +kernel))
 (soundNode (within34 269684740 (by decide +kernel))
 treePart1000100
 treePart1000101)
 (soundNode (within35 270598148 (by decide +kernel))
 treePart1000110
 treePart1000111)))
 (soundNode (within38 285220914 (by decide +kernel))
 (soundNode (within37 271646737 (by decide +kernel))
 (soundNode (within36 270733569 (by decide +kernel))
 treePart1001000
 treePart1001001)
 (soundNode (within37 285212706 (by decide +kernel))
 treePart1001010
 treePart1001011))
 (soundNode (within39 285343747 (by decide +kernel))
 (soundNode (within38 285282321 (by decide +kernel))
 treePart1001100
 treePart1001101)
 (soundNode (within39 285356545 (by decide +kernel))
 treePart1001110
 treePart1001111))))
 (soundNode (within44 302055424 (by decide +kernel))
 (soundNode (within42 287314464 (by decide +kernel))
 (soundNode (within41 286335520 (by decide +kernel))
 (soundNode (within40 286326787 (by decide +kernel))
 treePart1010000
 treePart1010001)
 (soundNode (within41 286457858 (by decide +kernel))
 treePart1010010
 treePart1010011))
 (soundNode (within43 288362496 (by decide +kernel))
 (soundNode (within42 287383584 (by decide +kernel))
 treePart1010100
 treePart1010101)
 (soundNode (within43 301989953 (by decide +kernel))
 treePart1010110
 treePart1010111)))
 (soundNode (within46 304091170 (by decide +kernel))
 (soundNode (within45 303042849 (by decide +kernel))
 (soundNode (within44 302120978 (by decide +kernel))
 treePart1011000
 treePart1011001)
 (soundNode (within45 303108610 (by decide +kernel))
 treePart1011010
 treePart1011011))
 (soundNode (within47 318775569 (by decide +kernel))
 (soundNode (within46 304226320 (by decide +kernel))
 treePart1011100
 treePart1011101)
 (soundNode (within47 319824128 (by decide +kernel))
 treePart1011110
 treePart1011111)))))
 (soundNode (within56 555745537 (by decide +kernel))
 (soundNode (within52 538055184 (by decide +kernel))
 (soundNode (within50 537006353 (by decide +kernel))
 (soundNode (within49 536879619 (by decide +kernel))
 (soundNode (within48 536871427 (by decide +kernel))
 treePart1100000
 treePart1100001)
 (soundNode (within49 536941075 (by decide +kernel))
 treePart1100010
 treePart1100011))
 (soundNode (within51 537924114 (by decide +kernel))
 (soundNode (within50 537133570 (by decide +kernel))
 treePart1100100
 treePart1100101)
 (soundNode (within51 537989377 (by decide +kernel))
 treePart1100110
 treePart1100111)))
 (soundNode (within54 553714689 (by decide +kernel))
 (soundNode (within53 539099139 (by decide +kernel))
 (soundNode (within52 538972194 (by decide +kernel))
 treePart1101000
 treePart1101001)
 (soundNode (within53 553652243 (by decide +kernel))
 treePart1101010
 treePart1101011))
 (soundNode (within55 554700833 (by decide +kernel))
 (soundNode (within54 553783552 (by decide +kernel))
 treePart1101100
 treePart1101101)
 (soundNode (within55 554766609 (by decide +kernel))
 treePart1101110
 treePart1101111))))
 (soundNode (within60 805441536 (by decide +kernel))
 (soundNode (within58 571609345 (by decide +kernel))
 (soundNode (within57 570491392 (by decide +kernel))
 (soundNode (within56 555880705 (by decide +kernel))
 treePart1110000
 treePart1110001)
 (soundNode (within57 571474689 (by decide +kernel))
 treePart1110010
 treePart1110011))
 (soundNode (within59 605032480 (by decide +kernel))
 (soundNode (within58 587268352 (by decide +kernel))
 treePart1110100
 treePart1110101)
 (soundNode (within59 805371952 (by decide +kernel))
 treePart1110110
 treePart1110111)))
 (soundNode (within62 823136514 (by decide +kernel))
 (soundNode (within61 806555650 (by decide +kernel))
 (soundNode (within60 806359313 (by decide +kernel))
 treePart1111000
 treePart1111001)
 (soundNode (within61 822149905 (by decide +kernel))
 treePart1111010
 treePart1111011))
 (soundNode (within63 855638544 (by decide +kernel))
 (soundNode (within62 838865409 (by decide +kernel))
 treePart1111100
 treePart1111101)
 (soundNode (within63 1073873155 (by decide +kernel))
 treePart1111110
 treePart1111111)))))))

private theorem inc0 : increasing (shard00 ++ [12338]) = true := by decide +kernel

private theorem inc1 : increasing (shard01 ++ [73779]) = true := by decide +kernel

private theorem inc2 : increasing (shard02 ++ [135712]) = true := by decide +kernel

private theorem inc3 : increasing (shard03 ++ [205569]) = true := by decide +kernel

private theorem inc4 : increasing (shard04 ++ [1056802]) = true := by decide +kernel

private theorem inc5 : increasing (shard05 ++ [1118483]) = true := by decide +kernel

private theorem inc6 : increasing (shard06 ++ [1184020]) = true := by decide +kernel

private theorem inc7 : increasing (shard07 ++ [1318914]) = true := by decide +kernel

private theorem inc8 : increasing (shard08 ++ [2113808]) = true := by decide +kernel

private theorem inc9 : increasing (shard09 ++ [2232576]) = true := by decide +kernel

private theorem inc10 : increasing (shard10 ++ [3153924]) = true := by decide +kernel

private theorem inc11 : increasing (shard11 ++ [3346434]) = true := by decide +kernel

private theorem inc12 : increasing (shard12 ++ [16781617]) = true := by decide +kernel

private theorem inc13 : increasing (shard13 ++ [16847152]) = true := by decide +kernel

private theorem inc14 : increasing (shard14 ++ [16916482]) = true := by decide +kernel

private theorem inc15 : increasing (shard15 ++ [17830160]) = true := by decide +kernel

private theorem inc16 : increasing (shard16 ++ [17895955]) = true := by decide +kernel

private theorem inc17 : increasing (shard17 ++ [18022400]) = true := by decide +kernel

private theorem inc18 : increasing (shard18 ++ [18939905]) = true := by decide +kernel

private theorem inc19 : increasing (shard19 ++ [19075329]) = true := by decide +kernel

private theorem inc20 : increasing (shard20 ++ [20123648]) = true := by decide +kernel

private theorem inc21 : increasing (shard21 ++ [33567264]) = true := by decide +kernel

private theorem inc22 : increasing (shard22 ++ [33693968]) = true := by decide +kernel

private theorem inc23 : increasing (shard23 ++ [34672914]) = true := by decide +kernel

private theorem inc24 : increasing (shard24 ++ [35660320]) = true := by decide +kernel

private theorem inc25 : increasing (shard25 ++ [36770048]) = true := by decide +kernel

private theorem inc26 : increasing (shard26 ++ [50409745]) = true := by decide +kernel

private theorem inc27 : increasing (shard27 ++ [52498688]) = true := by decide +kernel

private theorem inc28 : increasing (shard28 ++ [268436243]) = true := by decide +kernel

private theorem inc29 : increasing (shard29 ++ [268501764]) = true := by decide +kernel

private theorem inc30 : increasing (shard30 ++ [268570657]) = true := by decide +kernel

private theorem inc31 : increasing (shard31 ++ [268705794]) = true := by decide +kernel

private theorem inc32 : increasing (shard32 ++ [269549571]) = true := by decide +kernel

private theorem inc33 : increasing (shard33 ++ [269615890]) = true := by decide +kernel

private theorem inc34 : increasing (shard34 ++ [270536704]) = true := by decide +kernel

private theorem inc35 : increasing (shard35 ++ [270610448]) = true := by decide +kernel

private theorem inc36 : increasing (shard36 ++ [271646736]) = true := by decide +kernel

private theorem inc37 : increasing (shard37 ++ [285220913]) = true := by decide +kernel

private theorem inc38 : increasing (shard38 ++ [285343746]) = true := by decide +kernel

private theorem inc39 : increasing (shard39 ++ [286265360]) = true := by decide +kernel

private theorem inc40 : increasing (shard40 ++ [286335505]) = true := by decide +kernel

private theorem inc41 : increasing (shard41 ++ [287314450]) = true := by decide +kernel

private theorem inc42 : increasing (shard42 ++ [288358689]) = true := by decide +kernel

private theorem inc43 : increasing (shard43 ++ [302002944]) = true := by decide +kernel

private theorem inc44 : increasing (shard44 ++ [303042848]) = true := by decide +kernel

private theorem inc45 : increasing (shard45 ++ [304091169]) = true := by decide +kernel

private theorem inc46 : increasing (shard46 ++ [318775568]) = true := by decide +kernel

private theorem inc47 : increasing (shard47 ++ [321913104]) = true := by decide +kernel

private theorem inc48 : increasing (shard48 ++ [536879618]) = true := by decide +kernel

private theorem inc49 : increasing (shard49 ++ [537006352]) = true := by decide +kernel

private theorem inc50 : increasing (shard50 ++ [537924113]) = true := by decide +kernel

private theorem inc51 : increasing (shard51 ++ [538055170]) = true := by decide +kernel

private theorem inc52 : increasing (shard52 ++ [539099138]) = true := by decide +kernel

private theorem inc53 : increasing (shard53 ++ [553714688]) = true := by decide +kernel

private theorem inc54 : increasing (shard54 ++ [554700832]) = true := by decide +kernel

private theorem inc55 : increasing (shard55 ++ [555745536]) = true := by decide +kernel

private theorem inc56 : increasing (shard56 ++ [570491185]) = true := by decide +kernel

private theorem inc57 : increasing (shard57 ++ [571609344]) = true := by decide +kernel

private theorem inc58 : increasing (shard58 ++ [605032464]) = true := by decide +kernel

private theorem inc59 : increasing (shard59 ++ [805438465]) = true := by decide +kernel

private theorem inc60 : increasing (shard60 ++ [806555649]) = true := by decide +kernel

private theorem inc61 : increasing (shard61 ++ [823136513]) = true := by decide +kernel

private theorem inc62 : increasing (shard62 ++ [855638529]) = true := by decide +kernel

private theorem inc63 : increasing shard63 = true := by decide +kernel

theorem allBandKeys_increasing : increasing allBandKeys = true :=
  (increasingJoin (xs := shard00) (y := 12338) (by rfl) inc0 (increasingJoin (xs := shard01) (y := 73779) (by rfl) inc1 (increasingJoin (xs := shard02) (y := 135712) (by rfl) inc2 (increasingJoin (xs := shard03) (y := 205569) (by rfl) inc3 (increasingJoin (xs := shard04) (y := 1056802) (by rfl) inc4 (increasingJoin (xs := shard05) (y := 1118483) (by rfl) inc5 (increasingJoin (xs := shard06) (y := 1184020) (by rfl) inc6 (increasingJoin (xs := shard07) (y := 1318914) (by rfl) inc7 (increasingJoin (xs := shard08) (y := 2113808) (by rfl) inc8 (increasingJoin (xs := shard09) (y := 2232576) (by rfl) inc9 (increasingJoin (xs := shard10) (y := 3153924) (by rfl) inc10 (increasingJoin (xs := shard11) (y := 3346434) (by rfl) inc11 (increasingJoin (xs := shard12) (y := 16781617) (by rfl) inc12 (increasingJoin (xs := shard13) (y := 16847152) (by rfl) inc13 (increasingJoin (xs := shard14) (y := 16916482) (by rfl) inc14 (increasingJoin (xs := shard15) (y := 17830160) (by rfl) inc15 (increasingJoin (xs := shard16) (y := 17895955) (by rfl) inc16 (increasingJoin (xs := shard17) (y := 18022400) (by rfl) inc17 (increasingJoin (xs := shard18) (y := 18939905) (by rfl) inc18 (increasingJoin (xs := shard19) (y := 19075329) (by rfl) inc19 (increasingJoin (xs := shard20) (y := 20123648) (by rfl) inc20 (increasingJoin (xs := shard21) (y := 33567264) (by rfl) inc21 (increasingJoin (xs := shard22) (y := 33693968) (by rfl) inc22 (increasingJoin (xs := shard23) (y := 34672914) (by rfl) inc23 (increasingJoin (xs := shard24) (y := 35660320) (by rfl) inc24 (increasingJoin (xs := shard25) (y := 36770048) (by rfl) inc25 (increasingJoin (xs := shard26) (y := 50409745) (by rfl) inc26 (increasingJoin (xs := shard27) (y := 52498688) (by rfl) inc27 (increasingJoin (xs := shard28) (y := 268436243) (by rfl) inc28 (increasingJoin (xs := shard29) (y := 268501764) (by rfl) inc29 (increasingJoin (xs := shard30) (y := 268570657) (by rfl) inc30 (increasingJoin (xs := shard31) (y := 268705794) (by rfl) inc31 (increasingJoin (xs := shard32) (y := 269549571) (by rfl) inc32 (increasingJoin (xs := shard33) (y := 269615890) (by rfl) inc33 (increasingJoin (xs := shard34) (y := 270536704) (by rfl) inc34 (increasingJoin (xs := shard35) (y := 270610448) (by rfl) inc35 (increasingJoin (xs := shard36) (y := 271646736) (by rfl) inc36 (increasingJoin (xs := shard37) (y := 285220913) (by rfl) inc37 (increasingJoin (xs := shard38) (y := 285343746) (by rfl) inc38 (increasingJoin (xs := shard39) (y := 286265360) (by rfl) inc39 (increasingJoin (xs := shard40) (y := 286335505) (by rfl) inc40 (increasingJoin (xs := shard41) (y := 287314450) (by rfl) inc41 (increasingJoin (xs := shard42) (y := 288358689) (by rfl) inc42 (increasingJoin (xs := shard43) (y := 302002944) (by rfl) inc43 (increasingJoin (xs := shard44) (y := 303042848) (by rfl) inc44 (increasingJoin (xs := shard45) (y := 304091169) (by rfl) inc45 (increasingJoin (xs := shard46) (y := 318775568) (by rfl) inc46 (increasingJoin (xs := shard47) (y := 321913104) (by rfl) inc47 (increasingJoin (xs := shard48) (y := 536879618) (by rfl) inc48 (increasingJoin (xs := shard49) (y := 537006352) (by rfl) inc49 (increasingJoin (xs := shard50) (y := 537924113) (by rfl) inc50 (increasingJoin (xs := shard51) (y := 538055170) (by rfl) inc51 (increasingJoin (xs := shard52) (y := 539099138) (by rfl) inc52 (increasingJoin (xs := shard53) (y := 553714688) (by rfl) inc53 (increasingJoin (xs := shard54) (y := 554700832) (by rfl) inc54 (increasingJoin (xs := shard55) (y := 555745536) (by rfl) inc55 (increasingJoin (xs := shard56) (y := 570491185) (by rfl) inc56 (increasingJoin (xs := shard57) (y := 571609344) (by rfl) inc57 (increasingJoin (xs := shard58) (y := 605032464) (by rfl) inc58 (increasingJoin (xs := shard59) (y := 805438465) (by rfl) inc59 (increasingJoin (xs := shard60) (y := 806555649) (by rfl) inc60 (increasingJoin (xs := shard61) (y := 823136513) (by rfl) inc61 (increasingJoin (xs := shard62) (y := 855638529) (by rfl) inc62 inc63)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def P5Blocks_ks0 : List Nat := [1, 16, 17, 256]

private def P5Blocks_ks1 : List Nat := [257, 4096, 4097, 4112]

private def P5Blocks_ks2 : List Nat := [4113, 4352, 4353, 65537]

private def P5Blocks_ks3 : List Nat := [65792, 65793, 69632, 69633]

private def P5Blocks_ks4 : List Nat := [69888, 69889, 1048577, 1048592]

private def P5Blocks_ks5 : List Nat := [1048593, 1052672, 1052673, 1052688]

private def P5Blocks_ks6 : List Nat := [1052689, 1114113, 1118208, 1118209]

private def P5Blocks_ks7 : List Nat := [16777232, 16777472, 16781312, 16781328]

private def P5Blocks_ks8 : List Nat := [16781568, 17825808, 17829888, 17829904]

private def P5Blocks_ks9 : List Nat := [268435457, 268435472, 268435473, 268435712]

private def P5Blocks_ks10 : List Nat := [268435713, 268500993, 268501248, 268501249]

private def P5Blocks_ks11 : List Nat := [285212688, 285212928]

private def P5Blocks_keys := (((P5Blocks_ks0 ++ (P5Blocks_ks1 ++ P5Blocks_ks2)) ++ (P5Blocks_ks3 ++ (P5Blocks_ks4 ++ P5Blocks_ks5))) ++ ((P5Blocks_ks6 ++ (P5Blocks_ks7 ++ P5Blocks_ks8)) ++ (P5Blocks_ks9 ++ (P5Blocks_ks10 ++ P5Blocks_ks11))))

private theorem P5Blocks_keys_eq : P5Blocks.map Prod.fst = P5Blocks_keys := by decide +kernel

private def P6m6N6Blocks_ks0 : List Nat := [17, 4097, 4113, 4352]

private def P6m6N6Blocks_ks1 : List Nat := [4353, 65793, 69633, 69888]

private def P6m6N6Blocks_ks2 : List Nat := [69889, 1048593, 1052673, 1052688]

private def P6m6N6Blocks_ks3 : List Nat := [1052689, 1118209, 16781328, 16781568]

private def P6m6N6Blocks_ks4 : List Nat := [17829904, 268435473, 268435713, 268501249]

private def P6m6N6Blocks_keys := ((P6m6N6Blocks_ks0 ++ P6m6N6Blocks_ks1) ++ (P6m6N6Blocks_ks2 ++ (P6m6N6Blocks_ks3 ++ P6m6N6Blocks_ks4)))

private theorem P6m6N6Blocks_keys_eq : P6m6N6Blocks.map Prod.fst = P6m6N6Blocks_keys := by decide +kernel

private def W0Map_ks0 : List Nat := [0, 1, 4096, 65536, 1048576, 16777216, 16781312, 17825792, 33554432, 33558528, 34603008, 50331648, 50331904, 50335744, 51380224, 268435456, 268435457, 268500992, 285212672, 301989888, 318767104, 536870912, 536870913, 536936448, 553648128, 570425344, 805306368, 805306369, 805306384, 805371904, 822083584]

private def W0Map_keys := W0Map_ks0

private theorem W0Map_keys_eq : W0Map.toList.map Prod.fst = W0Map_keys := by decide +kernel

private def c2Blocks_ks0 : List Nat := [0, 1, 16, 17]

private def c2Blocks_ks1 : List Nat := [256, 257, 4096, 4097]

private def c2Blocks_ks2 : List Nat := [4112, 4352, 65536, 65537]

private def c2Blocks_ks3 : List Nat := [65792, 69632, 1048576, 1048577]

private def c2Blocks_ks4 : List Nat := [1048592, 1052672, 1114112, 16777216]

private def c2Blocks_ks5 : List Nat := [16777232, 16777472, 16781312, 17825792]

private def c2Blocks_ks6 : List Nat := [268435456, 268435457, 268435472, 268435712]

private def c2Blocks_ks7 : List Nat := [268500992, 285212672]

private def c2Blocks_keys := (((c2Blocks_ks0 ++ c2Blocks_ks1) ++ (c2Blocks_ks2 ++ c2Blocks_ks3)) ++ ((c2Blocks_ks4 ++ c2Blocks_ks5) ++ (c2Blocks_ks6 ++ c2Blocks_ks7)))

private theorem c2Blocks_keys_eq : c2Blocks.map Prod.fst = c2Blocks_keys := by decide +kernel

private def c3Blocks_ks0 : List Nat := [0, 1, 16, 17]

private def c3Blocks_ks1 : List Nat := [256, 257, 4096, 4097]

private def c3Blocks_ks2 : List Nat := [4112, 4113, 4352, 4353]

private def c3Blocks_ks3 : List Nat := [65536, 65537, 65792, 65793]

private def c3Blocks_ks4 : List Nat := [69632, 69633, 69888, 1048576]

private def c3Blocks_ks5 : List Nat := [1048577, 1048592, 1048593, 1052672]

private def c3Blocks_ks6 : List Nat := [1052673, 1052688, 1114112, 1114113]

private def c3Blocks_ks7 : List Nat := [1118208, 16777216, 16777232, 16777472]

private def c3Blocks_ks8 : List Nat := [16781312, 16781328, 16781568, 17825792]

private def c3Blocks_ks9 : List Nat := [17825808, 17829888, 268435456, 268435457]

private def c3Blocks_ks10 : List Nat := [268435472, 268435473, 268435712, 268435713]

private def c3Blocks_ks11 : List Nat := [268500992, 268500993, 268501248, 285212672]

private def c3Blocks_ks12 : List Nat := [285212688, 285212928]

private def c3Blocks_keys := (((c3Blocks_ks0 ++ (c3Blocks_ks1 ++ c3Blocks_ks2)) ++ (c3Blocks_ks3 ++ (c3Blocks_ks4 ++ c3Blocks_ks5))) ++ ((c3Blocks_ks6 ++ (c3Blocks_ks7 ++ c3Blocks_ks8)) ++ ((c3Blocks_ks9 ++ c3Blocks_ks10) ++ (c3Blocks_ks11 ++ c3Blocks_ks12))))

private theorem c3Blocks_keys_eq : c3Blocks.map Prod.fst = c3Blocks_keys := by decide +kernel

private def c4Blocks_ks0 : List Nat := [0, 1, 16, 17]

private def c4Blocks_ks1 : List Nat := [256, 257, 4096, 4097]

private def c4Blocks_ks2 : List Nat := [4112, 4113, 4352, 4353]

private def c4Blocks_ks3 : List Nat := [65536, 65537, 65792, 65793]

private def c4Blocks_ks4 : List Nat := [69632, 69633, 69888, 69889]

private def c4Blocks_ks5 : List Nat := [1048576, 1048577, 1048592, 1048593]

private def c4Blocks_ks6 : List Nat := [1052672, 1052673, 1052688, 1052689]

private def c4Blocks_ks7 : List Nat := [1114112, 1114113, 1118208, 1118209]

private def c4Blocks_ks8 : List Nat := [16777216, 16777232, 16777472, 16781312]

private def c4Blocks_ks9 : List Nat := [16781328, 16781568, 17825792, 17825808]

private def c4Blocks_ks10 : List Nat := [17829888, 17829904, 268435456, 268435457]

private def c4Blocks_ks11 : List Nat := [268435472, 268435473, 268435712, 268435713]

private def c4Blocks_ks12 : List Nat := [268500992, 268500993, 268501248, 268501249]

private def c4Blocks_ks13 : List Nat := [285212672, 285212688, 285212928]

private def c4Blocks_keys := (((c4Blocks_ks0 ++ (c4Blocks_ks1 ++ c4Blocks_ks2)) ++ ((c4Blocks_ks3 ++ c4Blocks_ks4) ++ (c4Blocks_ks5 ++ c4Blocks_ks6))) ++ ((c4Blocks_ks7 ++ (c4Blocks_ks8 ++ c4Blocks_ks9)) ++ ((c4Blocks_ks10 ++ c4Blocks_ks11) ++ (c4Blocks_ks12 ++ c4Blocks_ks13))))

private theorem c4Blocks_keys_eq : c4Blocks.map Prod.fst = c4Blocks_keys := by decide +kernel

private def d2Map_ks0 : List Nat := [0, 1, 2, 16, 17, 18, 32, 33, 256, 257, 258, 272, 273, 512, 513, 4096, 4097, 4098, 4112, 4113, 4128, 4352, 4353, 4368, 4608, 8192, 8193, 8208, 8448, 65536, 65537, 65538]

private def d2Map_ks1 : List Nat := [65552, 65553, 65792, 65793, 65808, 66048, 69632, 69633, 69648, 69888, 73728, 131072, 131073, 131328, 135168, 1048576, 1048577, 1048578, 1048592, 1048593, 1048608, 1048832, 1048833, 1048848, 1052672, 1052673, 1052688, 1052928, 1056768, 1114112, 1114113, 1114128]

private def d2Map_ks2 : List Nat := [1114368, 1118208, 1179648, 2097152, 2097153, 2097168, 2101248, 2162688, 16777216, 16777217, 16777232, 16777233, 16777248, 16777472, 16777473, 16777488, 16777728, 16781312, 16781313, 16781328, 16781568, 16785408, 16842752, 16842753, 16842768, 16843008, 16846848, 17825792, 17825793, 17825808, 17826048, 17829888]

private def d2Map_ks3 : List Nat := [17891328, 18874368, 33554432, 33554448, 33554688, 33558528, 34603008, 268435456, 268435457, 268435458, 268435472, 268435473, 268435488, 268435712, 268435713, 268435728, 268435968, 268439552, 268439553, 268439568, 268439808, 268500992, 268500993, 268501008, 268501248, 268505088, 268566528, 269484032, 269484033, 269484048, 269484288, 269488128]

private def d2Map_ks4 : List Nat := [269549568, 285212672, 285212673, 285212688, 285212928, 285216768, 285278208, 286261248, 301989888, 536870912, 536870913, 536870928, 536871168, 536936448, 553648128]

private def d2Map_keys := ((d2Map_ks0 ++ d2Map_ks1) ++ (d2Map_ks2 ++ (d2Map_ks3 ++ d2Map_ks4)))

private theorem d2Map_keys_eq : d2Map.toList.map Prod.fst = d2Map_keys := by decide +kernel

private def d2c3Map_ks0 : List Nat := [0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 256, 257, 258, 259, 272, 273, 274, 275, 288, 289, 290, 512, 513, 514, 515, 528, 529]

private def d2c3Map_ks1 : List Nat := [530, 768, 769, 770, 4096, 4097, 4098, 4099, 4112, 4113, 4114, 4115, 4128, 4129, 4130, 4131, 4144, 4145, 4146, 4352, 4353, 4354, 4355, 4368, 4369, 4370, 4371, 4384, 4385, 4386, 4608, 4609]

private def d2c3Map_ks2 : List Nat := [4610, 4611, 4624, 4625, 4626, 4864, 4865, 4866, 8192, 8193, 8194, 8195, 8208, 8209, 8210, 8211, 8224, 8225, 8226, 8240, 8241, 8448, 8449, 8450, 8451, 8464, 8465, 8466, 8480, 8481, 8704, 8705]

private def d2c3Map_ks3 : List Nat := [8706, 8720, 8721, 8960, 8961, 12288, 12289, 12290, 12304, 12305, 12306, 12320, 12321, 12544, 12545, 12546, 12560, 12561, 12800, 12801, 65536, 65537, 65538, 65539, 65552, 65553, 65554, 65555, 65568, 65569, 65570, 65792]

private def d2c3Map_ks4 : List Nat := [65793, 65794, 65795, 65808, 65809, 65810, 65811, 65824, 65825, 65826, 66048, 66049, 66050, 66051, 66064, 66065, 66066, 66304, 66305, 66306, 69632, 69633, 69634, 69635, 69648, 69649, 69650, 69651, 69664, 69665, 69666, 69888]

private def d2c3Map_ks5 : List Nat := [69889, 69890, 69891, 69904, 69905, 69906, 69920, 69921, 70144, 70145, 70146, 70160, 70161, 70400, 70401, 73728, 73729, 73730, 73731, 73744, 73745, 73746, 73760, 73761, 73984, 73985, 73986, 74000, 74001, 74016, 74240, 74241]

private def d2c3Map_ks6 : List Nat := [74256, 74496, 77824, 77825, 77826, 77840, 77841, 78080, 78081, 78096, 78336, 131072, 131073, 131074, 131075, 131088, 131089, 131090, 131328, 131329, 131330, 131331, 131344, 131345, 131346, 131584, 131585, 131586, 131600, 131601, 131840, 131841]

private def d2c3Map_ks7 : List Nat := [135168, 135169, 135170, 135171, 135184, 135185, 135186, 135424, 135425, 135426, 135440, 135441, 135680, 135681, 135696, 135936, 139264, 139265, 139266, 139280, 139281, 139520, 139521, 139536, 139776, 143360, 143361, 143616, 196608, 196609, 196610, 196864]

private def d2c3Map_ks8 : List Nat := [196865, 196866, 197120, 197121, 200704, 200705, 200706, 200960, 200961, 201216, 204800, 204801, 205056, 1048576, 1048577, 1048578, 1048579, 1048592, 1048593, 1048594, 1048595, 1048608, 1048609, 1048610, 1048611, 1048624, 1048625, 1048626, 1048832, 1048833, 1048834, 1048835]

private def d2c3Map_ks9 : List Nat := [1048848, 1048849, 1048850, 1048851, 1048864, 1048865, 1048866, 1049088, 1049089, 1049090, 1049104, 1049105, 1049106, 1052672, 1052673, 1052674, 1052675, 1052688, 1052689, 1052690, 1052691, 1052704, 1052705, 1052706, 1052720, 1052721, 1052928, 1052929, 1052930, 1052931, 1052944, 1052945]

private def d2c3Map_ks10 : List Nat := [1052946, 1052960, 1052961, 1053184, 1053185, 1053186, 1053200, 1053201, 1056768, 1056769, 1056770, 1056771, 1056784, 1056785, 1056786, 1056800, 1056801, 1056816, 1057024, 1057025, 1057026, 1057040, 1057041, 1057056, 1057280, 1057281, 1057296, 1060864, 1060865, 1060866, 1060880, 1060881]

private def d2c3Map_ks11 : List Nat := [1060896, 1061120, 1061121, 1061136, 1114112, 1114113, 1114114, 1114115, 1114128, 1114129, 1114130, 1114131, 1114144, 1114145, 1114146, 1114368, 1114369, 1114370, 1114371, 1114384, 1114385, 1114386, 1114400, 1114401, 1114624, 1114625, 1114626, 1114640, 1114641, 1118208, 1118209, 1118210]

private def d2c3Map_ks12 : List Nat := [1118211, 1118224, 1118225, 1118226, 1118240, 1118241, 1118464, 1118465, 1118466, 1118480, 1118481, 1118496, 1118720, 1118721, 1118736, 1122304, 1122305, 1122306, 1122320, 1122321, 1122336, 1122560, 1122561, 1122576, 1122816, 1126400, 1126401, 1126416, 1126656, 1179648, 1179649, 1179650]

private def d2c3Map_ks13 : List Nat := [1179651, 1179664, 1179665, 1179666, 1179904, 1179905, 1179906, 1179920, 1179921, 1180160, 1180161, 1183744, 1183745, 1183746, 1183760, 1183761, 1184000, 1184001, 1184016, 1184256, 1187840, 1187841, 1187856, 1188096, 1191936, 1245184, 1245185, 1245186, 1245440, 1245441, 1249280, 1249281]

private def d2c3Map_ks14 : List Nat := [1249536, 1253376, 2097152, 2097153, 2097154, 2097155, 2097168, 2097169, 2097170, 2097171, 2097184, 2097185, 2097186, 2097200, 2097201, 2097408, 2097409, 2097410, 2097424, 2097425, 2097426, 2097440, 2097441, 2101248, 2101249, 2101250, 2101251, 2101264, 2101265, 2101266, 2101280, 2101281]

private def d2c3Map_ks15 : List Nat := [2101296, 2101504, 2101505, 2101506, 2101520, 2101521, 2101536, 2105344, 2105345, 2105346, 2105360, 2105361, 2105376, 2105600, 2105601, 2105616, 2109440, 2109441, 2109456, 2162688, 2162689, 2162690, 2162691, 2162704, 2162705, 2162706, 2162720, 2162721, 2162944, 2162945, 2162946, 2162960]

private def d2c3Map_ks16 : List Nat := [2162961, 2166784, 2166785, 2166786, 2166800, 2166801, 2166816, 2167040, 2167041, 2167056, 2170880, 2170881, 2170896, 2171136, 2174976, 2228224, 2228225, 2228226, 2228240, 2228241, 2228480, 2228481, 2232320, 2232321, 2232336, 2232576, 2236416, 2293760, 2293761, 2297856, 3145728, 3145729]

private def d2c3Map_ks17 : List Nat := [3145730, 3145744, 3145745, 3145746, 3145760, 3145761, 3149824, 3149825, 3149826, 3149840, 3149841, 3149856, 3153920, 3153921, 3153936, 3211264, 3211265, 3211266, 3211280, 3211281, 3215360, 3215361, 3215376, 3219456, 3276800, 3276801, 3280896, 16777216, 16777217, 16777218, 16777232, 16777233]

private def d2c3Map_ks18 : List Nat := [16777234, 16777248, 16777249, 16777250, 16777264, 16777265, 16777472, 16777473, 16777474, 16777488, 16777489, 16777490, 16777504, 16777505, 16777728, 16777729, 16777730, 16777744, 16777745, 16777984, 16777985, 16781312, 16781313, 16781314, 16781328, 16781329, 16781330, 16781344, 16781345, 16781346, 16781360, 16781361]

private def d2c3Map_ks19 : List Nat := [16781568, 16781569, 16781570, 16781584, 16781585, 16781586, 16781600, 16781601, 16781824, 16781825, 16781826, 16781840, 16781841, 16782080, 16782081, 16785408, 16785409, 16785410, 16785424, 16785425, 16785426, 16785440, 16785441, 16785456, 16785664, 16785665, 16785666, 16785680, 16785681, 16785696, 16785920, 16785921]

private def d2c3Map_ks20 : List Nat := [16785936, 16786176, 16789504, 16789505, 16789520, 16789521, 16789536, 16789760, 16789761, 16789776, 16790016, 16842752, 16842753, 16842754, 16842768, 16842769, 16842770, 16842784, 16842785, 16843008, 16843009, 16843010, 16843024, 16843025, 16843026, 16843040, 16843041, 16843264, 16843265, 16843266, 16843280, 16843281]

private def d2c3Map_ks21 : List Nat := [16843520, 16843521, 16846848, 16846849, 16846850, 16846864, 16846865, 16846866, 16846880, 16846881, 16847104, 16847105, 16847106, 16847120, 16847121, 16847136, 16847360, 16847361, 16847376, 16847616, 16850944, 16850945, 16850946, 16850960, 16850961, 16850976, 16851200, 16851201, 16851216, 16851456, 16855040, 16855041]

private def d2c3Map_ks22 : List Nat := [16855056, 16855296, 16908288, 16908289, 16908290, 16908304, 16908305, 16908544, 16908545, 16908546, 16908560, 16908561, 16908800, 16908801, 16912384, 16912385, 16912386, 16912400, 16912401, 16912640, 16912641, 16912656, 16912896, 16916480, 16916481, 16916496, 16916736, 17825792, 17825793, 17825794, 17825808, 17825809]

private def d2c3Map_ks23 : List Nat := [17825810, 17825824, 17825825, 17825826, 17825840, 17825841, 17826048, 17826049, 17826050, 17826064, 17826065, 17826066, 17826080, 17826081, 17826304, 17826305, 17826320, 17826321, 17829888, 17829889, 17829890, 17829904, 17829905, 17829906, 17829920, 17829921, 17829936, 17830144, 17830145, 17830146, 17830160, 17830161]

private def d2c3Map_ks24 : List Nat := [17830176, 17830400, 17830401, 17830416, 17833984, 17833985, 17833986, 17834000, 17834001, 17834016, 17834240, 17834241, 17834256, 17834496, 17838080, 17838081, 17838096, 17838336, 17891328, 17891329, 17891330, 17891344, 17891345, 17891346, 17891360, 17891361, 17891584, 17891585, 17891586, 17891600, 17891601, 17891616]

private def d2c3Map_ks25 : List Nat := [17891840, 17891841, 17891856, 17895424, 17895425, 17895426, 17895440, 17895441, 17895456, 17895680, 17895681, 17895696, 17895936, 17899520, 17899521, 17899536, 17899776, 17903616, 17956864, 17956865, 17956866, 17956880, 17956881, 17957120, 17957121, 17957136, 17960960, 17960961, 17960976, 17961216, 17965056, 18874368]

private def d2c3Map_ks26 : List Nat := [18874369, 18874370, 18874384, 18874385, 18874386, 18874400, 18874401, 18874416, 18874624, 18874625, 18874640, 18874641, 18874656, 18878464, 18878465, 18878466, 18878480, 18878481, 18878496, 18878720, 18878721, 18878736, 18882560, 18882561, 18882576, 18882816, 18886656, 18939904, 18939905, 18939906, 18939920, 18939921]

private def d2c3Map_ks27 : List Nat := [18939936, 18940160, 18940161, 18940176, 18944000, 18944001, 18944016, 18944256, 18948096, 19005440, 19005441, 19005456, 19009536, 19922944, 19922945, 19922960, 19922961, 19922976, 19927040, 19927041, 19927056, 19931136, 19988480, 19988481, 19988496, 19992576, 33554432, 33554433, 33554448, 33554449, 33554464, 33554465]

private def d2c3Map_ks28 : List Nat := [33554480, 33554688, 33554689, 33554704, 33554705, 33554720, 33554944, 33554945, 33554960, 33555200, 33558528, 33558529, 33558544, 33558545, 33558560, 33558561, 33558576, 33558784, 33558785, 33558800, 33558801, 33558816, 33559040, 33559041, 33559056, 33559296, 33562624, 33562625, 33562640, 33562641, 33562656, 33562880]

private def d2c3Map_ks29 : List Nat := [33562881, 33562896, 33563136, 33566720, 33566736, 33566976, 33619968, 33619969, 33619984, 33619985, 33620000, 33620224, 33620225, 33620240, 33620241, 33620480, 33620481, 33624064, 33624065, 33624080, 33624081, 33624096, 33624320, 33624321, 33624336, 33624576, 33628160, 33628161, 33628176, 33628416, 34603008, 34603009]

private def d2c3Map_ks30 : List Nat := [34603024, 34603025, 34603040, 34603041, 34603056, 34603264, 34603265, 34603280, 34603281, 34603296, 34603520, 34603536, 34607104, 34607105, 34607120, 34607121, 34607136, 34607360, 34607361, 34607376, 34607616, 34611200, 34611201, 34611216, 34611456, 34615296, 34668544, 34668545, 34668560, 34668561, 34668576, 34668800]

private def d2c3Map_ks31 : List Nat := [34668801, 34668816, 34672640, 34672641, 34672656, 34672896, 34676736, 35651584, 35651585, 35651600, 35651601, 35651616, 35651840, 35651856, 35655680, 35655681, 35655696, 35655936, 35659776, 35717120, 35717121, 35717136, 35721216, 36700160, 36700176, 36704256, 50331648, 50331664, 50331680, 50331904, 50331920, 50332160]

private def d2c3Map_ks32 : List Nat := [50335744, 50335760, 50335776, 50336000, 50336016, 50336256, 50339840, 50339856, 50340096, 51380224, 51380240, 51380256, 51380480, 51380496, 51384320, 51384336, 51384576, 51388416, 52428800, 52428816, 52432896, 268435456, 268435457, 268435458, 268435459, 268435472, 268435473, 268435474, 268435475, 268435488, 268435489, 268435490]

private def d2c3Map_ks33 : List Nat := [268435491, 268435504, 268435505, 268435506, 268435712, 268435713, 268435714, 268435715, 268435728, 268435729, 268435730, 268435731, 268435744, 268435745, 268435746, 268435968, 268435969, 268435970, 268435971, 268435984, 268435985, 268435986, 268436224, 268436225, 268436226, 268439552, 268439553, 268439554, 268439555, 268439568, 268439569, 268439570]

private def d2c3Map_ks34 : List Nat := [268439571, 268439584, 268439585, 268439586, 268439600, 268439601, 268439808, 268439809, 268439810, 268439811, 268439824, 268439825, 268439826, 268439840, 268439841, 268440064, 268440065, 268440066, 268440080, 268440081, 268440320, 268440321, 268443648, 268443649, 268443650, 268443664, 268443665, 268443666, 268443680, 268443681, 268443904, 268443905]

private def d2c3Map_ks35 : List Nat := [268443906, 268443920, 268443921, 268444160, 268444161, 268500992, 268500993, 268500994, 268500995, 268501008, 268501009, 268501010, 268501011, 268501024, 268501025, 268501026, 268501248, 268501249, 268501250, 268501251, 268501264, 268501265, 268501266, 268501280, 268501281, 268501504, 268501505, 268501506, 268501520, 268501521, 268501760, 268501761]

private def d2c3Map_ks36 : List Nat := [268505088, 268505089, 268505090, 268505091, 268505104, 268505105, 268505106, 268505120, 268505121, 268505344, 268505345, 268505346, 268505360, 268505361, 268505376, 268505600, 268505601, 268505616, 268505856, 268509184, 268509185, 268509186, 268509200, 268509201, 268509440, 268509441, 268509456, 268509696, 268566528, 268566529, 268566530, 268566531]

private def d2c3Map_ks37 : List Nat := [268566544, 268566545, 268566546, 268566784, 268566785, 268566786, 268566800, 268566801, 268567040, 268567041, 268567056, 268567296, 268570624, 268570625, 268570626, 268570640, 268570641, 268570880, 268570881, 268570896, 268571136, 268574720, 268574721, 268574976, 268632064, 268632065, 268632066, 268632320, 268632321, 268632576, 268636160, 268636161]

private def d2c3Map_ks38 : List Nat := [268636416, 269484032, 269484033, 269484034, 269484035, 269484048, 269484049, 269484050, 269484051, 269484064, 269484065, 269484066, 269484080, 269484081, 269484288, 269484289, 269484290, 269484291, 269484304, 269484305, 269484306, 269484320, 269484321, 269484544, 269484545, 269484546, 269484560, 269484561, 269488128, 269488129, 269488130, 269488131]

private def d2c3Map_ks39 : List Nat := [269488144, 269488145, 269488146, 269488160, 269488161, 269488176, 269488384, 269488385, 269488386, 269488400, 269488401, 269488416, 269488640, 269488641, 269488656, 269492224, 269492225, 269492226, 269492240, 269492241, 269492256, 269492480, 269492481, 269492496, 269549568, 269549569, 269549570, 269549571, 269549584, 269549585, 269549586, 269549600]

private def d2c3Map_ks40 : List Nat := [269549601, 269549824, 269549825, 269549826, 269549840, 269549841, 269549856, 269550080, 269550081, 269550096, 269553664, 269553665, 269553666, 269553680, 269553681, 269553696, 269553920, 269553921, 269553936, 269554176, 269557760, 269557761, 269557776, 269558016, 269615104, 269615105, 269615106, 269615120, 269615121, 269615360, 269615361, 269615376]

private def d2c3Map_ks41 : List Nat := [269615616, 269619200, 269619201, 269619216, 269619456, 269623296, 269680640, 269680641, 269680896, 269684736, 270532608, 270532609, 270532610, 270532624, 270532625, 270532626, 270532640, 270532641, 270532864, 270532865, 270532866, 270532880, 270532881, 270536704, 270536705, 270536706, 270536720, 270536721, 270536736, 270536960, 270536961, 270536976]

private def d2c3Map_ks42 : List Nat := [270540800, 270540801, 270540816, 270598144, 270598145, 270598146, 270598160, 270598161, 270598400, 270598401, 270598416, 270602240, 270602241, 270602256, 270602496, 270606336, 270663680, 270663681, 270663936, 270667776, 285212672, 285212673, 285212674, 285212688, 285212689, 285212690, 285212704, 285212705, 285212706, 285212720, 285212721, 285212928]

private def d2c3Map_ks43 : List Nat := [285212929, 285212930, 285212944, 285212945, 285212946, 285212960, 285212961, 285213184, 285213185, 285213186, 285213200, 285213201, 285213440, 285213441, 285216768, 285216769, 285216770, 285216784, 285216785, 285216786, 285216800, 285216801, 285216816, 285217024, 285217025, 285217026, 285217040, 285217041, 285217056, 285217280, 285217281, 285217296]

private def d2c3Map_ks44 : List Nat := [285217536, 285220864, 285220865, 285220880, 285220881, 285220896, 285221120, 285221121, 285221136, 285221376, 285278208, 285278209, 285278210, 285278224, 285278225, 285278226, 285278240, 285278241, 285278464, 285278465, 285278466, 285278480, 285278481, 285278496, 285278720, 285278721, 285278736, 285278976, 285282304, 285282305, 285282306, 285282320]

private def d2c3Map_ks45 : List Nat := [285282321, 285282336, 285282560, 285282561, 285282576, 285282816, 285286400, 285286401, 285286416, 285286656, 285343744, 285343745, 285343746, 285343760, 285343761, 285344000, 285344001, 285344016, 285344256, 285347840, 285347841, 285347856, 285348096, 286261248, 286261249, 286261250, 286261264, 286261265, 286261266, 286261280, 286261281, 286261296]

private def d2c3Map_ks46 : List Nat := [286261504, 286261505, 286261506, 286261520, 286261521, 286261536, 286261760, 286261761, 286261776, 286265344, 286265345, 286265346, 286265360, 286265361, 286265376, 286265600, 286265601, 286265616, 286265856, 286269440, 286269441, 286269456, 286269696, 286326784, 286326785, 286326786, 286326800, 286326801, 286326816, 286327040, 286327041, 286327056]

private def d2c3Map_ks47 : List Nat := [286327296, 286330880, 286330881, 286330896, 286331136, 286334976, 286392320, 286392321, 286392336, 286392576, 286396416, 287309824, 287309825, 287309840, 287309841, 287309856, 287310080, 287310081, 287310096, 287313920, 287313921, 287313936, 287314176, 287318016, 287375360, 287375361, 287375376, 287375616, 287379456, 301989888, 301989889, 301989904]

private def d2c3Map_ks48 : List Nat := [301989905, 301989920, 301989921, 301989936, 301990144, 301990145, 301990160, 301990161, 301990176, 301990400, 301990401, 301990416, 301990656, 301993984, 301993985, 301994000, 301994001, 301994016, 301994240, 301994241, 301994256, 301994496, 301998080, 301998096, 301998336, 302055424, 302055425, 302055440, 302055441, 302055456, 302055680, 302055681]

private def d2c3Map_ks49 : List Nat := [302055696, 302055936, 302059520, 302059521, 302059536, 302059776, 303038464, 303038465, 303038480, 303038481, 303038496, 303038720, 303038721, 303038736, 303038976, 303042560, 303042561, 303042576, 303042816, 303046656, 303104000, 303104001, 303104016, 303104256, 303108096, 304087040, 304087056, 304087296, 304091136, 318767104, 318767120, 318767136]

private def d2c3Map_ks50 : List Nat := [318767360, 318767376, 318767616, 318771200, 318771216, 318771456, 319815680, 319815696, 319815936, 319819776, 536870912, 536870913, 536870914, 536870915, 536870928, 536870929, 536870930, 536870931, 536870944, 536870945, 536870946, 536870960, 536870961, 536871168, 536871169, 536871170, 536871171, 536871184, 536871185, 536871186, 536871200, 536871201]

private def d2c3Map_ks51 : List Nat := [536871424, 536871425, 536871426, 536871440, 536871441, 536871680, 536871681, 536875008, 536875009, 536875010, 536875024, 536875025, 536875026, 536875040, 536875041, 536875264, 536875265, 536875266, 536875280, 536875281, 536875520, 536875521, 536936448, 536936449, 536936450, 536936451, 536936464, 536936465, 536936466, 536936480, 536936481, 536936704]

private def d2c3Map_ks52 : List Nat := [536936705, 536936706, 536936720, 536936721, 536936736, 536936960, 536936961, 536936976, 536937216, 536940544, 536940545, 536940546, 536940560, 536940561, 536940800, 536940801, 536940816, 536941056, 537001984, 537001985, 537001986, 537002000, 537002001, 537002240, 537002241, 537002256, 537002496, 537006080, 537006081, 537006336, 537067520, 537067521]

private def d2c3Map_ks53 : List Nat := [537067776, 537919488, 537919489, 537919490, 537919504, 537919505, 537919506, 537919520, 537919521, 537919744, 537919745, 537919746, 537919760, 537919761, 537920000, 537920001, 537923584, 537923585, 537923586, 537923600, 537923601, 537923616, 537923840, 537923841, 537923856, 537985024, 537985025, 537985026, 537985040, 537985041, 537985280, 537985281]

private def d2c3Map_ks54 : List Nat := [537985296, 537985536, 537989120, 537989121, 537989136, 537989376, 538050560, 538050561, 538050816, 538054656, 553648128, 553648129, 553648130, 553648144, 553648145, 553648146, 553648160, 553648161, 553648176, 553648384, 553648385, 553648386, 553648400, 553648401, 553648416, 553648640, 553648641, 553648656, 553648896, 553652224, 553652225, 553652240]

private def d2c3Map_ks55 : List Nat := [553652241, 553652256, 553652480, 553652481, 553652496, 553652736, 553713664, 553713665, 553713666, 553713680, 553713681, 553713696, 553713920, 553713921, 553713936, 553714176, 553717760, 553717761, 553717776, 553718016, 553779200, 553779201, 553779216, 553779456, 554696704, 554696705, 554696720, 554696721, 554696736, 554696960, 554696961, 554696976]

private def d2c3Map_ks56 : List Nat := [554697216, 554700800, 554700801, 554700816, 554701056, 554762240, 554762241, 554762256, 554762496, 554766336, 570425344, 570425345, 570425360, 570425361, 570425376, 570425600, 570425601, 570425616, 570425856, 570429440, 570429456, 570429696, 570490880, 570490881, 570490896, 570491136, 571473920, 571473936, 571474176, 571478016, 587202560, 587202576]

private def d2c3Map_ks57 : List Nat := [587202816, 805306368, 805306369, 805306370, 805306384, 805306385, 805306386, 805306400, 805306401, 805306624, 805306625, 805306626, 805306640, 805306641, 805306880, 805306881, 805371904, 805371905, 805371906, 805371920, 805371921, 805372160, 805372161, 805372176, 805372416, 805437440, 805437441, 805437696, 822083584, 822083585, 822083600, 822083601]

private def d2c3Map_ks58 : List Nat := [822083616, 822083840, 822083841, 822083856, 822084096, 822149120, 822149121, 822149136, 822149376, 838860800, 838860816, 838861056]

private def d2c3Map_keys := (((((d2c3Map_ks0 ++ (d2c3Map_ks1 ++ d2c3Map_ks2)) ++ ((d2c3Map_ks3 ++ d2c3Map_ks4) ++ (d2c3Map_ks5 ++ d2c3Map_ks6))) ++ ((d2c3Map_ks7 ++ (d2c3Map_ks8 ++ d2c3Map_ks9)) ++ ((d2c3Map_ks10 ++ d2c3Map_ks11) ++ (d2c3Map_ks12 ++ d2c3Map_ks13)))) ++ (((d2c3Map_ks14 ++ (d2c3Map_ks15 ++ d2c3Map_ks16)) ++ ((d2c3Map_ks17 ++ d2c3Map_ks18) ++ (d2c3Map_ks19 ++ d2c3Map_ks20))) ++ (((d2c3Map_ks21 ++ d2c3Map_ks22) ++ (d2c3Map_ks23 ++ d2c3Map_ks24)) ++ ((d2c3Map_ks25 ++ d2c3Map_ks26) ++ (d2c3Map_ks27 ++ d2c3Map_ks28))))) ++ ((((d2c3Map_ks29 ++ (d2c3Map_ks30 ++ d2c3Map_ks31)) ++ ((d2c3Map_ks32 ++ d2c3Map_ks33) ++ (d2c3Map_ks34 ++ d2c3Map_ks35))) ++ (((d2c3Map_ks36 ++ d2c3Map_ks37) ++ (d2c3Map_ks38 ++ d2c3Map_ks39)) ++ ((d2c3Map_ks40 ++ d2c3Map_ks41) ++ (d2c3Map_ks42 ++ d2c3Map_ks43)))) ++ (((d2c3Map_ks44 ++ (d2c3Map_ks45 ++ d2c3Map_ks46)) ++ ((d2c3Map_ks47 ++ d2c3Map_ks48) ++ (d2c3Map_ks49 ++ d2c3Map_ks50))) ++ (((d2c3Map_ks51 ++ d2c3Map_ks52) ++ (d2c3Map_ks53 ++ d2c3Map_ks54)) ++ ((d2c3Map_ks55 ++ d2c3Map_ks56) ++ (d2c3Map_ks57 ++ d2c3Map_ks58))))))

private theorem d2c3Map_keys_eq : d2c3Map.toList.map Prod.fst = d2c3Map_keys := by decide +kernel

private def l5Blocks_ks0 : List Nat := [0, 1, 2, 16]

private def l5Blocks_ks1 : List Nat := [17, 18, 32, 33]

private def l5Blocks_ks2 : List Nat := [256, 257, 258, 272]

private def l5Blocks_ks3 : List Nat := [273, 512, 513, 4096]

private def l5Blocks_ks4 : List Nat := [4097, 4098, 4112, 4113]

private def l5Blocks_ks5 : List Nat := [4114, 4128, 4129, 4352]

private def l5Blocks_ks6 : List Nat := [4353, 4354, 4368, 4369]

private def l5Blocks_ks7 : List Nat := [4608, 4609, 8192, 8193]

private def l5Blocks_ks8 : List Nat := [8208, 8209, 8448, 8449]

private def l5Blocks_ks9 : List Nat := [65536, 65537, 65538, 65552]

private def l5Blocks_ks10 : List Nat := [65553, 65792, 65793, 65794]

private def l5Blocks_ks11 : List Nat := [65808, 65809, 66048, 66049]

private def l5Blocks_ks12 : List Nat := [69632, 69633, 69634, 69648]

private def l5Blocks_ks13 : List Nat := [69649, 69888, 69889, 69890]

private def l5Blocks_ks14 : List Nat := [69904, 69905, 70144, 70145]

private def l5Blocks_ks15 : List Nat := [73728, 73729, 73984, 73985]

private def l5Blocks_ks16 : List Nat := [131072, 131073, 131328, 131329]

private def l5Blocks_ks17 : List Nat := [135168, 135169, 135424, 135425]

private def l5Blocks_ks18 : List Nat := [1048576, 1048577, 1048578, 1048592]

private def l5Blocks_ks19 : List Nat := [1048593, 1048594, 1048608, 1048609]

private def l5Blocks_ks20 : List Nat := [1048832, 1048833, 1048848, 1048849]

private def l5Blocks_ks21 : List Nat := [1052672, 1052673, 1052674, 1052688]

private def l5Blocks_ks22 : List Nat := [1052689, 1052690, 1052704, 1052705]

private def l5Blocks_ks23 : List Nat := [1052928, 1052929, 1052944, 1052945]

private def l5Blocks_ks24 : List Nat := [1056768, 1056769, 1056784, 1056785]

private def l5Blocks_ks25 : List Nat := [1114112, 1114113, 1114114, 1114128]

private def l5Blocks_ks26 : List Nat := [1114129, 1114368, 1114369, 1118208]

private def l5Blocks_ks27 : List Nat := [1118209, 1118210, 1118224, 1118225]

private def l5Blocks_ks28 : List Nat := [1118464, 1118465, 1122304, 1122305]

private def l5Blocks_ks29 : List Nat := [1179648, 1179649, 1183744, 1183745]

private def l5Blocks_ks30 : List Nat := [2097152, 2097153, 2097168, 2097169]

private def l5Blocks_ks31 : List Nat := [2101248, 2101249, 2101264, 2101265]

private def l5Blocks_ks32 : List Nat := [2162688, 2162689, 2166784, 2166785]

private def l5Blocks_ks33 : List Nat := [16777216, 16777217, 16777232, 16777233]

private def l5Blocks_ks34 : List Nat := [16777248, 16777472, 16777473, 16777488]

private def l5Blocks_ks35 : List Nat := [16777728, 16781312, 16781313, 16781328]

private def l5Blocks_ks36 : List Nat := [16781329, 16781344, 16781568, 16781569]

private def l5Blocks_ks37 : List Nat := [16781584, 16781824, 16785408, 16785424]

private def l5Blocks_ks38 : List Nat := [16785664, 16842752, 16842753, 16842768]

private def l5Blocks_ks39 : List Nat := [16843008, 16843009, 16846848, 16846849]

private def l5Blocks_ks40 : List Nat := [16846864, 16847104, 16847105, 17825792]

private def l5Blocks_ks41 : List Nat := [17825793, 17825808, 17825809, 17825824]

private def l5Blocks_ks42 : List Nat := [17826048, 17826064, 17829888, 17829889]

private def l5Blocks_ks43 : List Nat := [17829904, 17829905, 17829920, 17830144]

private def l5Blocks_ks44 : List Nat := [17830160, 17833984, 17834000, 17891328]

private def l5Blocks_ks45 : List Nat := [17891329, 17891344, 17895424, 17895425]

private def l5Blocks_ks46 : List Nat := [17895440, 18874368, 18874384, 18878464]

private def l5Blocks_ks47 : List Nat := [18878480, 33554432, 33554448, 33554688]

private def l5Blocks_ks48 : List Nat := [33558528, 33558544, 33558784, 34603008]

private def l5Blocks_ks49 : List Nat := [34603024, 34607104, 34607120, 268435456]

private def l5Blocks_ks50 : List Nat := [268435457, 268435458, 268435472, 268435473]

private def l5Blocks_ks51 : List Nat := [268435474, 268435488, 268435489, 268435712]

private def l5Blocks_ks52 : List Nat := [268435713, 268435714, 268435728, 268435729]

private def l5Blocks_ks53 : List Nat := [268435968, 268435969, 268439552, 268439553]

private def l5Blocks_ks54 : List Nat := [268439568, 268439569, 268439808, 268439809]

private def l5Blocks_ks55 : List Nat := [268500992, 268500993, 268500994, 268501008]

private def l5Blocks_ks56 : List Nat := [268501009, 268501248, 268501249, 268501250]

private def l5Blocks_ks57 : List Nat := [268501264, 268501265, 268501504, 268501505]

private def l5Blocks_ks58 : List Nat := [268505088, 268505089, 268505344, 268505345]

private def l5Blocks_ks59 : List Nat := [268566528, 268566529, 268566784, 268566785]

private def l5Blocks_ks60 : List Nat := [269484032, 269484033, 269484048, 269484049]

private def l5Blocks_ks61 : List Nat := [269484288, 269484289, 269488128, 269488129]

private def l5Blocks_ks62 : List Nat := [269488144, 269488145, 269549568, 269549569]

private def l5Blocks_ks63 : List Nat := [269549824, 269549825, 269553664, 269553665]

private def l5Blocks_ks64 : List Nat := [285212672, 285212673, 285212688, 285212689]

private def l5Blocks_ks65 : List Nat := [285212704, 285212928, 285212929, 285212944]

private def l5Blocks_ks66 : List Nat := [285213184, 285216768, 285216784, 285217024]

private def l5Blocks_ks67 : List Nat := [285278208, 285278209, 285278224, 285278464]

private def l5Blocks_ks68 : List Nat := [285278465, 286261248, 286261264, 286261504]

private def l5Blocks_ks69 : List Nat := [286265344, 286265360, 301989888, 301989904]

private def l5Blocks_ks70 : List Nat := [301990144, 536870912, 536870913, 536870928]

private def l5Blocks_ks71 : List Nat := [536870929, 536871168, 536871169, 536936448]

private def l5Blocks_ks72 : List Nat := [536936449, 536936704, 536936705, 553648128]

private def l5Blocks_ks73 : List Nat := [553648144, 553648384]

private def l5Blocks_keys := ((((((l5Blocks_ks0 ++ l5Blocks_ks1) ++ (l5Blocks_ks2 ++ l5Blocks_ks3)) ++ ((l5Blocks_ks4 ++ l5Blocks_ks5) ++ (l5Blocks_ks6 ++ (l5Blocks_ks7 ++ l5Blocks_ks8)))) ++ (((l5Blocks_ks9 ++ l5Blocks_ks10) ++ (l5Blocks_ks11 ++ l5Blocks_ks12)) ++ ((l5Blocks_ks13 ++ l5Blocks_ks14) ++ (l5Blocks_ks15 ++ (l5Blocks_ks16 ++ l5Blocks_ks17))))) ++ ((((l5Blocks_ks18 ++ l5Blocks_ks19) ++ (l5Blocks_ks20 ++ l5Blocks_ks21)) ++ ((l5Blocks_ks22 ++ l5Blocks_ks23) ++ (l5Blocks_ks24 ++ (l5Blocks_ks25 ++ l5Blocks_ks26)))) ++ (((l5Blocks_ks27 ++ l5Blocks_ks28) ++ (l5Blocks_ks29 ++ (l5Blocks_ks30 ++ l5Blocks_ks31))) ++ ((l5Blocks_ks32 ++ l5Blocks_ks33) ++ (l5Blocks_ks34 ++ (l5Blocks_ks35 ++ l5Blocks_ks36)))))) ++ (((((l5Blocks_ks37 ++ l5Blocks_ks38) ++ (l5Blocks_ks39 ++ l5Blocks_ks40)) ++ ((l5Blocks_ks41 ++ l5Blocks_ks42) ++ (l5Blocks_ks43 ++ (l5Blocks_ks44 ++ l5Blocks_ks45)))) ++ (((l5Blocks_ks46 ++ l5Blocks_ks47) ++ (l5Blocks_ks48 ++ l5Blocks_ks49)) ++ ((l5Blocks_ks50 ++ l5Blocks_ks51) ++ (l5Blocks_ks52 ++ (l5Blocks_ks53 ++ l5Blocks_ks54))))) ++ ((((l5Blocks_ks55 ++ l5Blocks_ks56) ++ (l5Blocks_ks57 ++ l5Blocks_ks58)) ++ ((l5Blocks_ks59 ++ l5Blocks_ks60) ++ (l5Blocks_ks61 ++ (l5Blocks_ks62 ++ l5Blocks_ks63)))) ++ (((l5Blocks_ks64 ++ l5Blocks_ks65) ++ (l5Blocks_ks66 ++ (l5Blocks_ks67 ++ l5Blocks_ks68))) ++ ((l5Blocks_ks69 ++ l5Blocks_ks70) ++ (l5Blocks_ks71 ++ (l5Blocks_ks72 ++ l5Blocks_ks73)))))))

private theorem l5Blocks_keys_eq : l5Blocks.map Prod.fst = l5Blocks_keys := by decide +kernel

private def negD2Map_ks0 : List Nat := [0, 1, 2, 16, 17, 18, 32, 33, 256, 257, 258, 272, 273, 512, 513, 4096, 4097, 4098, 4112, 4113, 4128, 4352, 4353, 4368, 4608, 8192, 8193, 8208, 8448, 65536, 65537, 65538]

private def negD2Map_ks1 : List Nat := [65552, 65553, 65792, 65793, 65808, 66048, 69632, 69633, 69648, 69888, 73728, 131072, 131073, 131328, 135168, 1048576, 1048577, 1048578, 1048592, 1048593, 1048608, 1048832, 1048833, 1048848, 1052672, 1052673, 1052688, 1052928, 1056768, 1114112, 1114113, 1114128]

private def negD2Map_ks2 : List Nat := [1114368, 1118208, 1179648, 2097152, 2097153, 2097168, 2101248, 2162688, 16777216, 16777217, 16777232, 16777233, 16777248, 16777472, 16777473, 16777488, 16777728, 16781312, 16781313, 16781328, 16781568, 16785408, 16842752, 16842753, 16842768, 16843008, 16846848, 17825792, 17825793, 17825808, 17826048, 17829888]

private def negD2Map_ks3 : List Nat := [17891328, 18874368, 33554432, 33554448, 33554688, 33558528, 34603008, 268435456, 268435457, 268435458, 268435472, 268435473, 268435488, 268435712, 268435713, 268435728, 268435968, 268439552, 268439553, 268439568, 268439808, 268500992, 268500993, 268501008, 268501248, 268505088, 268566528, 269484032, 269484033, 269484048, 269484288, 269488128]

private def negD2Map_ks4 : List Nat := [269549568, 285212672, 285212673, 285212688, 285212928, 285216768, 285278208, 286261248, 301989888, 536870912, 536870913, 536870928, 536871168, 536936448, 553648128]

private def negD2Map_keys := ((negD2Map_ks0 ++ negD2Map_ks1) ++ (negD2Map_ks2 ++ (negD2Map_ks3 ++ negD2Map_ks4)))

private theorem negD2Map_keys_eq : negD2Map.toList.map Prod.fst = negD2Map_keys := by decide +kernel

private def negD2c2Map_ks0 : List Nat := [0, 1, 2, 3, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 256, 257, 258, 259, 272, 273, 274, 275, 288, 289, 290, 512, 513, 514, 515, 528, 529]

private def negD2c2Map_ks1 : List Nat := [530, 768, 769, 770, 4096, 4097, 4098, 4099, 4112, 4113, 4114, 4115, 4128, 4129, 4130, 4144, 4145, 4352, 4353, 4354, 4355, 4368, 4369, 4370, 4384, 4385, 4608, 4609, 4610, 4624, 4625, 4864]

private def negD2c2Map_ks2 : List Nat := [4865, 8192, 8193, 8194, 8195, 8208, 8209, 8210, 8224, 8225, 8240, 8448, 8449, 8450, 8464, 8465, 8480, 8704, 8705, 8720, 8960, 12288, 12289, 12290, 12304, 12305, 12320, 12544, 12545, 12560, 12800, 65536]

private def negD2c2Map_ks3 : List Nat := [65537, 65538, 65539, 65552, 65553, 65554, 65555, 65568, 65569, 65570, 65792, 65793, 65794, 65795, 65808, 65809, 65810, 65824, 65825, 66048, 66049, 66050, 66064, 66065, 66304, 66305, 69632, 69633, 69634, 69635, 69648, 69649]

private def negD2c2Map_ks4 : List Nat := [69650, 69664, 69665, 69888, 69889, 69890, 69904, 69905, 69920, 70144, 70145, 70160, 70400, 73728, 73729, 73730, 73744, 73745, 73760, 73984, 73985, 74000, 74240, 77824, 77825, 77840, 78080, 131072, 131073, 131074, 131075, 131088]

private def negD2c2Map_ks5 : List Nat := [131089, 131090, 131328, 131329, 131330, 131344, 131345, 131584, 131585, 131600, 131840, 135168, 135169, 135170, 135184, 135185, 135424, 135425, 135440, 135680, 139264, 139265, 139280, 139520, 143360, 196608, 196609, 196610, 196864, 196865, 197120, 200704]

private def negD2c2Map_ks6 : List Nat := [200705, 200960, 204800, 1048576, 1048577, 1048578, 1048579, 1048592, 1048593, 1048594, 1048595, 1048608, 1048609, 1048610, 1048624, 1048625, 1048832, 1048833, 1048834, 1048835, 1048848, 1048849, 1048850, 1048864, 1048865, 1049088, 1049089, 1049090, 1049104, 1049105, 1052672, 1052673]

private def negD2c2Map_ks7 : List Nat := [1052674, 1052675, 1052688, 1052689, 1052690, 1052704, 1052705, 1052720, 1052928, 1052929, 1052930, 1052944, 1052945, 1052960, 1053184, 1053185, 1053200, 1056768, 1056769, 1056770, 1056784, 1056785, 1056800, 1057024, 1057025, 1057040, 1057280, 1060864, 1060865, 1060880, 1061120, 1114112]

private def negD2c2Map_ks8 : List Nat := [1114113, 1114114, 1114115, 1114128, 1114129, 1114130, 1114144, 1114145, 1114368, 1114369, 1114370, 1114384, 1114385, 1114400, 1114624, 1114625, 1114640, 1118208, 1118209, 1118210, 1118224, 1118225, 1118240, 1118464, 1118465, 1118480, 1118720, 1122304, 1122305, 1122320, 1122560, 1126400]

private def negD2c2Map_ks9 : List Nat := [1179648, 1179649, 1179650, 1179664, 1179665, 1179904, 1179905, 1179920, 1180160, 1183744, 1183745, 1183760, 1184000, 1187840, 1245184, 1245185, 1245440, 1249280, 2097152, 2097153, 2097154, 2097155, 2097168, 2097169, 2097170, 2097184, 2097185, 2097200, 2097408, 2097409, 2097410, 2097424]

private def negD2c2Map_ks10 : List Nat := [2097425, 2097440, 2101248, 2101249, 2101250, 2101264, 2101265, 2101280, 2101504, 2101505, 2101520, 2105344, 2105345, 2105360, 2105600, 2109440, 2162688, 2162689, 2162690, 2162704, 2162705, 2162720, 2162944, 2162945, 2162960, 2166784, 2166785, 2166800, 2167040, 2170880, 2228224, 2228225]

private def negD2c2Map_ks11 : List Nat := [2228240, 2228480, 2232320, 2293760, 3145728, 3145729, 3145730, 3145744, 3145745, 3145760, 3149824, 3149825, 3149840, 3153920, 3211264, 3211265, 3211280, 3215360, 3276800, 16777216, 16777217, 16777218, 16777232, 16777233, 16777234, 16777248, 16777249, 16777250, 16777264, 16777265, 16777472, 16777473]

private def negD2c2Map_ks12 : List Nat := [16777474, 16777488, 16777489, 16777490, 16777504, 16777505, 16777728, 16777729, 16777730, 16777744, 16777745, 16777984, 16777985, 16781312, 16781313, 16781314, 16781328, 16781329, 16781330, 16781344, 16781345, 16781360, 16781568, 16781569, 16781570, 16781584, 16781585, 16781600, 16781824, 16781825, 16781840, 16782080]

private def negD2c2Map_ks13 : List Nat := [16785408, 16785409, 16785410, 16785424, 16785425, 16785440, 16785664, 16785665, 16785680, 16785920, 16789504, 16789505, 16789520, 16789760, 16842752, 16842753, 16842754, 16842768, 16842769, 16842770, 16842784, 16842785, 16843008, 16843009, 16843010, 16843024, 16843025, 16843040, 16843264, 16843265, 16843280, 16843520]

private def negD2c2Map_ks14 : List Nat := [16846848, 16846849, 16846850, 16846864, 16846865, 16846880, 16847104, 16847105, 16847120, 16847360, 16850944, 16850945, 16850960, 16851200, 16855040, 16908288, 16908289, 16908290, 16908304, 16908305, 16908544, 16908545, 16908560, 16908800, 16912384, 16912385, 16912400, 16912640, 16916480, 17825792, 17825793, 17825794]

private def negD2c2Map_ks15 : List Nat := [17825808, 17825809, 17825810, 17825824, 17825825, 17825840, 17826048, 17826049, 17826050, 17826064, 17826065, 17826080, 17826304, 17826305, 17826320, 17829888, 17829889, 17829890, 17829904, 17829905, 17829920, 17830144, 17830145, 17830160, 17830400, 17833984, 17833985, 17834000, 17834240, 17838080, 17891328, 17891329]

private def negD2c2Map_ks16 : List Nat := [17891330, 17891344, 17891345, 17891360, 17891584, 17891585, 17891600, 17891840, 17895424, 17895425, 17895440, 17895680, 17899520, 17956864, 17956865, 17956880, 17957120, 17960960, 18874368, 18874369, 18874370, 18874384, 18874385, 18874400, 18874624, 18874625, 18874640, 18878464, 18878465, 18878480, 18878720, 18882560]

private def negD2c2Map_ks17 : List Nat := [18939904, 18939905, 18939920, 18940160, 18944000, 19005440, 19922944, 19922945, 19922960, 19927040, 19988480, 33554432, 33554433, 33554448, 33554449, 33554464, 33554465, 33554480, 33554688, 33554689, 33554704, 33554705, 33554720, 33554944, 33554945, 33554960, 33555200, 33558528, 33558529, 33558544, 33558545, 33558560]

private def negD2c2Map_ks18 : List Nat := [33558784, 33558785, 33558800, 33559040, 33562624, 33562625, 33562640, 33562880, 33566720, 33619968, 33619969, 33619984, 33619985, 33620000, 33620224, 33620225, 33620240, 33620480, 33624064, 33624065, 33624080, 33624320, 33628160, 34603008, 34603009, 34603024, 34603025, 34603040, 34603264, 34603265, 34603280, 34603520]

private def negD2c2Map_ks19 : List Nat := [34607104, 34607105, 34607120, 34607360, 34611200, 34668544, 34668545, 34668560, 34668800, 34672640, 35651584, 35651585, 35651600, 35651840, 35655680, 35717120, 36700160, 50331648, 50331664, 50331680, 50331904, 50331920, 50332160, 50335744, 50335760, 50336000, 50339840, 51380224, 51380240, 51380480, 51384320, 52428800]

private def negD2c2Map_ks20 : List Nat := [268435456, 268435457, 268435458, 268435459, 268435472, 268435473, 268435474, 268435475, 268435488, 268435489, 268435490, 268435504, 268435505, 268435712, 268435713, 268435714, 268435715, 268435728, 268435729, 268435730, 268435744, 268435745, 268435968, 268435969, 268435970, 268435984, 268435985, 268436224, 268436225, 268439552, 268439553, 268439554]

private def negD2c2Map_ks21 : List Nat := [268439555, 268439568, 268439569, 268439570, 268439584, 268439585, 268439600, 268439808, 268439809, 268439810, 268439824, 268439825, 268439840, 268440064, 268440065, 268440080, 268440320, 268443648, 268443649, 268443650, 268443664, 268443665, 268443680, 268443904, 268443905, 268443920, 268444160, 268500992, 268500993, 268500994, 268500995, 268501008]

private def negD2c2Map_ks22 : List Nat := [268501009, 268501010, 268501024, 268501025, 268501248, 268501249, 268501250, 268501264, 268501265, 268501280, 268501504, 268501505, 268501520, 268501760, 268505088, 268505089, 268505090, 268505104, 268505105, 268505120, 268505344, 268505345, 268505360, 268505600, 268509184, 268509185, 268509200, 268509440, 268566528, 268566529, 268566530, 268566544]

private def negD2c2Map_ks23 : List Nat := [268566545, 268566784, 268566785, 268566800, 268567040, 268570624, 268570625, 268570640, 268570880, 268574720, 268632064, 268632065, 268632320, 268636160, 269484032, 269484033, 269484034, 269484035, 269484048, 269484049, 269484050, 269484064, 269484065, 269484080, 269484288, 269484289, 269484290, 269484304, 269484305, 269484320, 269484544, 269484545]

private def negD2c2Map_ks24 : List Nat := [269484560, 269488128, 269488129, 269488130, 269488144, 269488145, 269488160, 269488384, 269488385, 269488400, 269488640, 269492224, 269492225, 269492240, 269492480, 269549568, 269549569, 269549570, 269549584, 269549585, 269549600, 269549824, 269549825, 269549840, 269550080, 269553664, 269553665, 269553680, 269553920, 269557760, 269615104, 269615105]

private def negD2c2Map_ks25 : List Nat := [269615120, 269615360, 269619200, 269680640, 270532608, 270532609, 270532610, 270532624, 270532625, 270532640, 270532864, 270532865, 270532880, 270536704, 270536705, 270536720, 270536960, 270540800, 270598144, 270598145, 270598160, 270598400, 270602240, 270663680, 285212672, 285212673, 285212674, 285212688, 285212689, 285212690, 285212704, 285212705]

private def negD2c2Map_ks26 : List Nat := [285212720, 285212928, 285212929, 285212930, 285212944, 285212945, 285212960, 285213184, 285213185, 285213200, 285213440, 285216768, 285216769, 285216770, 285216784, 285216785, 285216800, 285217024, 285217025, 285217040, 285217280, 285220864, 285220865, 285220880, 285221120, 285278208, 285278209, 285278210, 285278224, 285278225, 285278240, 285278464]

private def negD2c2Map_ks27 : List Nat := [285278465, 285278480, 285278720, 285282304, 285282305, 285282320, 285282560, 285286400, 285343744, 285343745, 285343760, 285344000, 285347840, 286261248, 286261249, 286261250, 286261264, 286261265, 286261280, 286261504, 286261505, 286261520, 286261760, 286265344, 286265345, 286265360, 286265600, 286269440, 286326784, 286326785, 286326800, 286327040]

private def negD2c2Map_ks28 : List Nat := [286330880, 286392320, 287309824, 287309825, 287309840, 287310080, 287313920, 287375360, 301989888, 301989889, 301989904, 301989905, 301989920, 301990144, 301990145, 301990160, 301990400, 301993984, 301993985, 301994000, 301994240, 301998080, 302055424, 302055425, 302055440, 302055680, 302059520, 303038464, 303038465, 303038480, 303038720, 303042560]

private def negD2c2Map_ks29 : List Nat := [303104000, 304087040, 318767104, 318767120, 318767360, 318771200, 319815680, 536870912, 536870913, 536870914, 536870915, 536870928, 536870929, 536870930, 536870944, 536870945, 536870960, 536871168, 536871169, 536871170, 536871184, 536871185, 536871200, 536871424, 536871425, 536871440, 536871680, 536875008, 536875009, 536875010, 536875024, 536875025]

private def negD2c2Map_ks30 : List Nat := [536875040, 536875264, 536875265, 536875280, 536875520, 536936448, 536936449, 536936450, 536936464, 536936465, 536936480, 536936704, 536936705, 536936720, 536936960, 536940544, 536940545, 536940560, 536940800, 537001984, 537001985, 537002000, 537002240, 537006080, 537067520, 537919488, 537919489, 537919490, 537919504, 537919505, 537919520, 537919744]

private def negD2c2Map_ks31 : List Nat := [537919745, 537919760, 537920000, 537923584, 537923585, 537923600, 537923840, 537985024, 537985025, 537985040, 537985280, 537989120, 538050560, 553648128, 553648129, 553648130, 553648144, 553648145, 553648160, 553648384, 553648385, 553648400, 553648640, 553652224, 553652225, 553652240, 553652480, 553713664, 553713665, 553713680, 553713920, 553717760]

private def negD2c2Map_ks32 : List Nat := [553779200, 554696704, 554696705, 554696720, 554696960, 554700800, 554762240, 570425344, 570425345, 570425360, 570425600, 570429440, 570490880, 571473920, 587202560, 805306368, 805306369, 805306370, 805306384, 805306385, 805306400, 805306624, 805306625, 805306640, 805306880, 805371904, 805371905, 805371920, 805372160, 805437440, 822083584, 822083585]

private def negD2c2Map_ks33 : List Nat := [822083600, 822083840, 822149120, 838860800]

private def negD2c2Map_keys := (((((negD2c2Map_ks0 ++ negD2c2Map_ks1) ++ (negD2c2Map_ks2 ++ negD2c2Map_ks3)) ++ ((negD2c2Map_ks4 ++ negD2c2Map_ks5) ++ (negD2c2Map_ks6 ++ negD2c2Map_ks7))) ++ (((negD2c2Map_ks8 ++ negD2c2Map_ks9) ++ (negD2c2Map_ks10 ++ negD2c2Map_ks11)) ++ ((negD2c2Map_ks12 ++ negD2c2Map_ks13) ++ (negD2c2Map_ks14 ++ (negD2c2Map_ks15 ++ negD2c2Map_ks16))))) ++ ((((negD2c2Map_ks17 ++ negD2c2Map_ks18) ++ (negD2c2Map_ks19 ++ negD2c2Map_ks20)) ++ ((negD2c2Map_ks21 ++ negD2c2Map_ks22) ++ (negD2c2Map_ks23 ++ negD2c2Map_ks24))) ++ (((negD2c2Map_ks25 ++ negD2c2Map_ks26) ++ (negD2c2Map_ks27 ++ negD2c2Map_ks28)) ++ ((negD2c2Map_ks29 ++ negD2c2Map_ks30) ++ (negD2c2Map_ks31 ++ (negD2c2Map_ks32 ++ negD2c2Map_ks33))))))

private theorem negD2c2Map_keys_eq : negD2c2Map.toList.map Prod.fst = negD2c2Map_keys := by decide +kernel

private def negL5Map_ks0 : List Nat := [0, 1, 2, 16, 17, 18, 32, 33, 256, 257, 258, 272, 273, 512, 513, 4096, 4097, 4098, 4112, 4113, 4114, 4128, 4129, 4352, 4353, 4354, 4368, 4369, 4608, 4609, 8192, 8193]

private def negL5Map_ks1 : List Nat := [8208, 8209, 8448, 8449, 65536, 65537, 65538, 65552, 65553, 65792, 65793, 65794, 65808, 65809, 66048, 66049, 69632, 69633, 69634, 69648, 69649, 69888, 69889, 69890, 69904, 69905, 70144, 70145, 73728, 73729, 73984, 73985]

private def negL5Map_ks2 : List Nat := [131072, 131073, 131328, 131329, 135168, 135169, 135424, 135425, 1048576, 1048577, 1048578, 1048592, 1048593, 1048594, 1048608, 1048609, 1048832, 1048833, 1048848, 1048849, 1052672, 1052673, 1052674, 1052688, 1052689, 1052690, 1052704, 1052705, 1052928, 1052929, 1052944, 1052945]

private def negL5Map_ks3 : List Nat := [1056768, 1056769, 1056784, 1056785, 1114112, 1114113, 1114114, 1114128, 1114129, 1114368, 1114369, 1118208, 1118209, 1118210, 1118224, 1118225, 1118464, 1118465, 1122304, 1122305, 1179648, 1179649, 1183744, 1183745, 2097152, 2097153, 2097168, 2097169, 2101248, 2101249, 2101264, 2101265]

private def negL5Map_ks4 : List Nat := [2162688, 2162689, 2166784, 2166785, 16777216, 16777217, 16777232, 16777233, 16777248, 16777472, 16777473, 16777488, 16777728, 16781312, 16781313, 16781328, 16781329, 16781344, 16781568, 16781569, 16781584, 16781824, 16785408, 16785424, 16785664, 16842752, 16842753, 16842768, 16843008, 16843009, 16846848, 16846849]

private def negL5Map_ks5 : List Nat := [16846864, 16847104, 16847105, 17825792, 17825793, 17825808, 17825809, 17825824, 17826048, 17826064, 17829888, 17829889, 17829904, 17829905, 17829920, 17830144, 17830160, 17833984, 17834000, 17891328, 17891329, 17891344, 17895424, 17895425, 17895440, 18874368, 18874384, 18878464, 18878480, 33554432, 33554448, 33554688]

private def negL5Map_ks6 : List Nat := [33558528, 33558544, 33558784, 34603008, 34603024, 34607104, 34607120, 268435456, 268435457, 268435458, 268435472, 268435473, 268435474, 268435488, 268435489, 268435712, 268435713, 268435714, 268435728, 268435729, 268435968, 268435969, 268439552, 268439553, 268439568, 268439569, 268439808, 268439809, 268500992, 268500993, 268500994, 268501008]

private def negL5Map_ks7 : List Nat := [268501009, 268501248, 268501249, 268501250, 268501264, 268501265, 268501504, 268501505, 268505088, 268505089, 268505344, 268505345, 268566528, 268566529, 268566784, 268566785, 269484032, 269484033, 269484048, 269484049, 269484288, 269484289, 269488128, 269488129, 269488144, 269488145, 269549568, 269549569, 269549824, 269549825, 269553664, 269553665]

private def negL5Map_ks8 : List Nat := [285212672, 285212673, 285212688, 285212689, 285212704, 285212928, 285212929, 285212944, 285213184, 285216768, 285216784, 285217024, 285278208, 285278209, 285278224, 285278464, 285278465, 286261248, 286261264, 286261504, 286265344, 286265360, 301989888, 301989904, 301990144, 536870912, 536870913, 536870928, 536870929, 536871168, 536871169, 536936448]

private def negL5Map_ks9 : List Nat := [536936449, 536936704, 536936705, 553648128, 553648144, 553648384]

private def negL5Map_keys := (((negL5Map_ks0 ++ negL5Map_ks1) ++ (negL5Map_ks2 ++ (negL5Map_ks3 ++ negL5Map_ks4))) ++ ((negL5Map_ks5 ++ negL5Map_ks6) ++ (negL5Map_ks7 ++ (negL5Map_ks8 ++ negL5Map_ks9))))

private theorem negL5Map_keys_eq : negL5Map.toList.map Prod.fst = negL5Map_keys := by decide +kernel

private theorem cover_d2c3_0_0 : grid d2c3KeysTree c3Blocks_ks0 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_0_1 : grid d2c3KeysTree c3Blocks_ks0 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_0_2 : grid d2c3KeysTree c3Blocks_ks0 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_0_3 : grid d2c3KeysTree c3Blocks_ks0 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_0_4 : grid d2c3KeysTree c3Blocks_ks0 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_0 : grid d2c3KeysTree c3Blocks_ks0 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_0_0 cover_d2c3_0_1) (gridRight cover_d2c3_0_2 (gridRight cover_d2c3_0_3 cover_d2c3_0_4)))

private theorem cover_d2c3_1_0 : grid d2c3KeysTree c3Blocks_ks1 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_1_1 : grid d2c3KeysTree c3Blocks_ks1 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_1_2 : grid d2c3KeysTree c3Blocks_ks1 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_1_3 : grid d2c3KeysTree c3Blocks_ks1 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_1_4 : grid d2c3KeysTree c3Blocks_ks1 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_1 : grid d2c3KeysTree c3Blocks_ks1 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_1_0 cover_d2c3_1_1) (gridRight cover_d2c3_1_2 (gridRight cover_d2c3_1_3 cover_d2c3_1_4)))

private theorem cover_d2c3_2_0 : grid d2c3KeysTree c3Blocks_ks2 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_2_1 : grid d2c3KeysTree c3Blocks_ks2 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_2_2 : grid d2c3KeysTree c3Blocks_ks2 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_2_3 : grid d2c3KeysTree c3Blocks_ks2 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_2_4 : grid d2c3KeysTree c3Blocks_ks2 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_2 : grid d2c3KeysTree c3Blocks_ks2 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_2_0 cover_d2c3_2_1) (gridRight cover_d2c3_2_2 (gridRight cover_d2c3_2_3 cover_d2c3_2_4)))

private theorem cover_d2c3_3_0 : grid d2c3KeysTree c3Blocks_ks3 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_3_1 : grid d2c3KeysTree c3Blocks_ks3 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_3_2 : grid d2c3KeysTree c3Blocks_ks3 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_3_3 : grid d2c3KeysTree c3Blocks_ks3 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_3_4 : grid d2c3KeysTree c3Blocks_ks3 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_3 : grid d2c3KeysTree c3Blocks_ks3 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_3_0 cover_d2c3_3_1) (gridRight cover_d2c3_3_2 (gridRight cover_d2c3_3_3 cover_d2c3_3_4)))

private theorem cover_d2c3_4_0 : grid d2c3KeysTree c3Blocks_ks4 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_4_1 : grid d2c3KeysTree c3Blocks_ks4 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_4_2 : grid d2c3KeysTree c3Blocks_ks4 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_4_3 : grid d2c3KeysTree c3Blocks_ks4 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_4_4 : grid d2c3KeysTree c3Blocks_ks4 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_4 : grid d2c3KeysTree c3Blocks_ks4 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_4_0 cover_d2c3_4_1) (gridRight cover_d2c3_4_2 (gridRight cover_d2c3_4_3 cover_d2c3_4_4)))

private theorem cover_d2c3_5_0 : grid d2c3KeysTree c3Blocks_ks5 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_5_1 : grid d2c3KeysTree c3Blocks_ks5 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_5_2 : grid d2c3KeysTree c3Blocks_ks5 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_5_3 : grid d2c3KeysTree c3Blocks_ks5 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_5_4 : grid d2c3KeysTree c3Blocks_ks5 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_5 : grid d2c3KeysTree c3Blocks_ks5 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_5_0 cover_d2c3_5_1) (gridRight cover_d2c3_5_2 (gridRight cover_d2c3_5_3 cover_d2c3_5_4)))

private theorem cover_d2c3_6_0 : grid d2c3KeysTree c3Blocks_ks6 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_6_1 : grid d2c3KeysTree c3Blocks_ks6 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_6_2 : grid d2c3KeysTree c3Blocks_ks6 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_6_3 : grid d2c3KeysTree c3Blocks_ks6 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_6_4 : grid d2c3KeysTree c3Blocks_ks6 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_6 : grid d2c3KeysTree c3Blocks_ks6 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_6_0 cover_d2c3_6_1) (gridRight cover_d2c3_6_2 (gridRight cover_d2c3_6_3 cover_d2c3_6_4)))

private theorem cover_d2c3_7_0 : grid d2c3KeysTree c3Blocks_ks7 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_7_1 : grid d2c3KeysTree c3Blocks_ks7 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_7_2 : grid d2c3KeysTree c3Blocks_ks7 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_7_3 : grid d2c3KeysTree c3Blocks_ks7 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_7_4 : grid d2c3KeysTree c3Blocks_ks7 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_7 : grid d2c3KeysTree c3Blocks_ks7 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_7_0 cover_d2c3_7_1) (gridRight cover_d2c3_7_2 (gridRight cover_d2c3_7_3 cover_d2c3_7_4)))

private theorem cover_d2c3_8_0 : grid d2c3KeysTree c3Blocks_ks8 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_8_1 : grid d2c3KeysTree c3Blocks_ks8 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_8_2 : grid d2c3KeysTree c3Blocks_ks8 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_8_3 : grid d2c3KeysTree c3Blocks_ks8 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_8_4 : grid d2c3KeysTree c3Blocks_ks8 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_8 : grid d2c3KeysTree c3Blocks_ks8 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_8_0 cover_d2c3_8_1) (gridRight cover_d2c3_8_2 (gridRight cover_d2c3_8_3 cover_d2c3_8_4)))

private theorem cover_d2c3_9_0 : grid d2c3KeysTree c3Blocks_ks9 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_9_1 : grid d2c3KeysTree c3Blocks_ks9 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_9_2 : grid d2c3KeysTree c3Blocks_ks9 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_9_3 : grid d2c3KeysTree c3Blocks_ks9 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_9_4 : grid d2c3KeysTree c3Blocks_ks9 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_9 : grid d2c3KeysTree c3Blocks_ks9 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_9_0 cover_d2c3_9_1) (gridRight cover_d2c3_9_2 (gridRight cover_d2c3_9_3 cover_d2c3_9_4)))

private theorem cover_d2c3_10_0 : grid d2c3KeysTree c3Blocks_ks10 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_10_1 : grid d2c3KeysTree c3Blocks_ks10 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_10_2 : grid d2c3KeysTree c3Blocks_ks10 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_10_3 : grid d2c3KeysTree c3Blocks_ks10 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_10_4 : grid d2c3KeysTree c3Blocks_ks10 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_10 : grid d2c3KeysTree c3Blocks_ks10 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_10_0 cover_d2c3_10_1) (gridRight cover_d2c3_10_2 (gridRight cover_d2c3_10_3 cover_d2c3_10_4)))

private theorem cover_d2c3_11_0 : grid d2c3KeysTree c3Blocks_ks11 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_11_1 : grid d2c3KeysTree c3Blocks_ks11 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_11_2 : grid d2c3KeysTree c3Blocks_ks11 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_11_3 : grid d2c3KeysTree c3Blocks_ks11 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_11_4 : grid d2c3KeysTree c3Blocks_ks11 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_11 : grid d2c3KeysTree c3Blocks_ks11 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_11_0 cover_d2c3_11_1) (gridRight cover_d2c3_11_2 (gridRight cover_d2c3_11_3 cover_d2c3_11_4)))

private theorem cover_d2c3_12_0 : grid d2c3KeysTree c3Blocks_ks12 d2Map_ks0 = true := by decide +kernel

private theorem cover_d2c3_12_1 : grid d2c3KeysTree c3Blocks_ks12 d2Map_ks1 = true := by decide +kernel

private theorem cover_d2c3_12_2 : grid d2c3KeysTree c3Blocks_ks12 d2Map_ks2 = true := by decide +kernel

private theorem cover_d2c3_12_3 : grid d2c3KeysTree c3Blocks_ks12 d2Map_ks3 = true := by decide +kernel

private theorem cover_d2c3_12_4 : grid d2c3KeysTree c3Blocks_ks12 d2Map_ks4 = true := by decide +kernel

private theorem row_d2c3_12 : grid d2c3KeysTree c3Blocks_ks12 d2Map_keys = true :=
  (gridRight (gridRight cover_d2c3_12_0 cover_d2c3_12_1) (gridRight cover_d2c3_12_2 (gridRight cover_d2c3_12_3 cover_d2c3_12_4)))

theorem d2c3_covers : coversMap d2c3KeysTree c3Blocks d2Map.toList = true :=
  coversOfGrid c3Blocks_keys_eq d2Map_keys_eq (gridLeft (gridLeft (gridLeft row_d2c3_0 (gridLeft row_d2c3_1 row_d2c3_2)) (gridLeft row_d2c3_3 (gridLeft row_d2c3_4 row_d2c3_5))) (gridLeft (gridLeft row_d2c3_6 (gridLeft row_d2c3_7 row_d2c3_8)) (gridLeft (gridLeft row_d2c3_9 row_d2c3_10) (gridLeft row_d2c3_11 row_d2c3_12))))

private theorem cover_negD2c2_0_0 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_0_1 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_0_2 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_0_3 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_0_4 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_0 : grid negD2c2KeysTree c2Blocks_ks0 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_0_0 cover_negD2c2_0_1) (gridRight cover_negD2c2_0_2 (gridRight cover_negD2c2_0_3 cover_negD2c2_0_4)))

private theorem cover_negD2c2_1_0 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_1_1 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_1_2 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_1_3 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_1_4 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_1 : grid negD2c2KeysTree c2Blocks_ks1 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_1_0 cover_negD2c2_1_1) (gridRight cover_negD2c2_1_2 (gridRight cover_negD2c2_1_3 cover_negD2c2_1_4)))

private theorem cover_negD2c2_2_0 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_2_1 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_2_2 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_2_3 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_2_4 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_2 : grid negD2c2KeysTree c2Blocks_ks2 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_2_0 cover_negD2c2_2_1) (gridRight cover_negD2c2_2_2 (gridRight cover_negD2c2_2_3 cover_negD2c2_2_4)))

private theorem cover_negD2c2_3_0 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_3_1 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_3_2 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_3_3 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_3_4 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_3 : grid negD2c2KeysTree c2Blocks_ks3 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_3_0 cover_negD2c2_3_1) (gridRight cover_negD2c2_3_2 (gridRight cover_negD2c2_3_3 cover_negD2c2_3_4)))

private theorem cover_negD2c2_4_0 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_4_1 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_4_2 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_4_3 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_4_4 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_4 : grid negD2c2KeysTree c2Blocks_ks4 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_4_0 cover_negD2c2_4_1) (gridRight cover_negD2c2_4_2 (gridRight cover_negD2c2_4_3 cover_negD2c2_4_4)))

private theorem cover_negD2c2_5_0 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_5_1 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_5_2 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_5_3 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_5_4 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_5 : grid negD2c2KeysTree c2Blocks_ks5 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_5_0 cover_negD2c2_5_1) (gridRight cover_negD2c2_5_2 (gridRight cover_negD2c2_5_3 cover_negD2c2_5_4)))

private theorem cover_negD2c2_6_0 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_6_1 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_6_2 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_6_3 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_6_4 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_6 : grid negD2c2KeysTree c2Blocks_ks6 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_6_0 cover_negD2c2_6_1) (gridRight cover_negD2c2_6_2 (gridRight cover_negD2c2_6_3 cover_negD2c2_6_4)))

private theorem cover_negD2c2_7_0 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_ks0 = true := by decide +kernel

private theorem cover_negD2c2_7_1 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_ks1 = true := by decide +kernel

private theorem cover_negD2c2_7_2 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_ks2 = true := by decide +kernel

private theorem cover_negD2c2_7_3 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_ks3 = true := by decide +kernel

private theorem cover_negD2c2_7_4 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_ks4 = true := by decide +kernel

private theorem row_negD2c2_7 : grid negD2c2KeysTree c2Blocks_ks7 negD2Map_keys = true :=
  (gridRight (gridRight cover_negD2c2_7_0 cover_negD2c2_7_1) (gridRight cover_negD2c2_7_2 (gridRight cover_negD2c2_7_3 cover_negD2c2_7_4)))

theorem negD2c2_covers : coversMap negD2c2KeysTree c2Blocks negD2Map.toList = true :=
  coversOfGrid c2Blocks_keys_eq negD2Map_keys_eq (gridLeft (gridLeft (gridLeft row_negD2c2_0 row_negD2c2_1) (gridLeft row_negD2c2_2 row_negD2c2_3)) (gridLeft (gridLeft row_negD2c2_4 row_negD2c2_5) (gridLeft row_negD2c2_6 row_negD2c2_7)))

private theorem cover_c4_0_0 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_0_1 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_0_2 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_0_3 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_0_4 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_0_5 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_0_6 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_0_7 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_0_8 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_0_9 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_0_10 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_0_11 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_0_12 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_0_13 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_0_14 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_0_15 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_0_16 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_0_17 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_0_18 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_0_19 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_0_20 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_0_21 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_0_22 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_0_23 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_0_24 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_0_25 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_0_26 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_0_27 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_0_28 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_0_29 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_0_30 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_0_31 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_0_32 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_0_33 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_0_34 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_0_35 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_0_36 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_0_37 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_0_38 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_0_39 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_0_40 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_0_41 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_0_42 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_0_43 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_0_44 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_0_45 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_0_46 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_0_47 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_0_48 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_0_49 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_0_50 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_0_51 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_0_52 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_0_53 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_0_54 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_0_55 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_0_56 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_0_57 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_0_58 : grid allKeysTree c4Blocks_ks0 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_0 : grid allKeysTree c4Blocks_ks0 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_0_0 (gridRight cover_c4_0_1 cover_c4_0_2)) (gridRight (gridRight cover_c4_0_3 cover_c4_0_4) (gridRight cover_c4_0_5 cover_c4_0_6))) (gridRight (gridRight cover_c4_0_7 (gridRight cover_c4_0_8 cover_c4_0_9)) (gridRight (gridRight cover_c4_0_10 cover_c4_0_11) (gridRight cover_c4_0_12 cover_c4_0_13)))) (gridRight (gridRight (gridRight cover_c4_0_14 (gridRight cover_c4_0_15 cover_c4_0_16)) (gridRight (gridRight cover_c4_0_17 cover_c4_0_18) (gridRight cover_c4_0_19 cover_c4_0_20))) (gridRight (gridRight (gridRight cover_c4_0_21 cover_c4_0_22) (gridRight cover_c4_0_23 cover_c4_0_24)) (gridRight (gridRight cover_c4_0_25 cover_c4_0_26) (gridRight cover_c4_0_27 cover_c4_0_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_0_29 (gridRight cover_c4_0_30 cover_c4_0_31)) (gridRight (gridRight cover_c4_0_32 cover_c4_0_33) (gridRight cover_c4_0_34 cover_c4_0_35))) (gridRight (gridRight (gridRight cover_c4_0_36 cover_c4_0_37) (gridRight cover_c4_0_38 cover_c4_0_39)) (gridRight (gridRight cover_c4_0_40 cover_c4_0_41) (gridRight cover_c4_0_42 cover_c4_0_43)))) (gridRight (gridRight (gridRight cover_c4_0_44 (gridRight cover_c4_0_45 cover_c4_0_46)) (gridRight (gridRight cover_c4_0_47 cover_c4_0_48) (gridRight cover_c4_0_49 cover_c4_0_50))) (gridRight (gridRight (gridRight cover_c4_0_51 cover_c4_0_52) (gridRight cover_c4_0_53 cover_c4_0_54)) (gridRight (gridRight cover_c4_0_55 cover_c4_0_56) (gridRight cover_c4_0_57 cover_c4_0_58))))))

private theorem cover_c4_1_0 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_1_1 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_1_2 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_1_3 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_1_4 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_1_5 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_1_6 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_1_7 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_1_8 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_1_9 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_1_10 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_1_11 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_1_12 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_1_13 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_1_14 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_1_15 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_1_16 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_1_17 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_1_18 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_1_19 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_1_20 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_1_21 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_1_22 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_1_23 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_1_24 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_1_25 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_1_26 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_1_27 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_1_28 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_1_29 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_1_30 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_1_31 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_1_32 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_1_33 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_1_34 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_1_35 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_1_36 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_1_37 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_1_38 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_1_39 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_1_40 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_1_41 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_1_42 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_1_43 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_1_44 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_1_45 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_1_46 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_1_47 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_1_48 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_1_49 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_1_50 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_1_51 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_1_52 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_1_53 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_1_54 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_1_55 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_1_56 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_1_57 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_1_58 : grid allKeysTree c4Blocks_ks1 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_1 : grid allKeysTree c4Blocks_ks1 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_1_0 (gridRight cover_c4_1_1 cover_c4_1_2)) (gridRight (gridRight cover_c4_1_3 cover_c4_1_4) (gridRight cover_c4_1_5 cover_c4_1_6))) (gridRight (gridRight cover_c4_1_7 (gridRight cover_c4_1_8 cover_c4_1_9)) (gridRight (gridRight cover_c4_1_10 cover_c4_1_11) (gridRight cover_c4_1_12 cover_c4_1_13)))) (gridRight (gridRight (gridRight cover_c4_1_14 (gridRight cover_c4_1_15 cover_c4_1_16)) (gridRight (gridRight cover_c4_1_17 cover_c4_1_18) (gridRight cover_c4_1_19 cover_c4_1_20))) (gridRight (gridRight (gridRight cover_c4_1_21 cover_c4_1_22) (gridRight cover_c4_1_23 cover_c4_1_24)) (gridRight (gridRight cover_c4_1_25 cover_c4_1_26) (gridRight cover_c4_1_27 cover_c4_1_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_1_29 (gridRight cover_c4_1_30 cover_c4_1_31)) (gridRight (gridRight cover_c4_1_32 cover_c4_1_33) (gridRight cover_c4_1_34 cover_c4_1_35))) (gridRight (gridRight (gridRight cover_c4_1_36 cover_c4_1_37) (gridRight cover_c4_1_38 cover_c4_1_39)) (gridRight (gridRight cover_c4_1_40 cover_c4_1_41) (gridRight cover_c4_1_42 cover_c4_1_43)))) (gridRight (gridRight (gridRight cover_c4_1_44 (gridRight cover_c4_1_45 cover_c4_1_46)) (gridRight (gridRight cover_c4_1_47 cover_c4_1_48) (gridRight cover_c4_1_49 cover_c4_1_50))) (gridRight (gridRight (gridRight cover_c4_1_51 cover_c4_1_52) (gridRight cover_c4_1_53 cover_c4_1_54)) (gridRight (gridRight cover_c4_1_55 cover_c4_1_56) (gridRight cover_c4_1_57 cover_c4_1_58))))))

private theorem cover_c4_2_0 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_2_1 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_2_2 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_2_3 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_2_4 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_2_5 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_2_6 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_2_7 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_2_8 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_2_9 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_2_10 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_2_11 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_2_12 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_2_13 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_2_14 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_2_15 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_2_16 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_2_17 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_2_18 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_2_19 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_2_20 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_2_21 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_2_22 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_2_23 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_2_24 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_2_25 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_2_26 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_2_27 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_2_28 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_2_29 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_2_30 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_2_31 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_2_32 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_2_33 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_2_34 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_2_35 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_2_36 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_2_37 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_2_38 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_2_39 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_2_40 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_2_41 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_2_42 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_2_43 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_2_44 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_2_45 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_2_46 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_2_47 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_2_48 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_2_49 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_2_50 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_2_51 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_2_52 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_2_53 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_2_54 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_2_55 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_2_56 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_2_57 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_2_58 : grid allKeysTree c4Blocks_ks2 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_2 : grid allKeysTree c4Blocks_ks2 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_2_0 (gridRight cover_c4_2_1 cover_c4_2_2)) (gridRight (gridRight cover_c4_2_3 cover_c4_2_4) (gridRight cover_c4_2_5 cover_c4_2_6))) (gridRight (gridRight cover_c4_2_7 (gridRight cover_c4_2_8 cover_c4_2_9)) (gridRight (gridRight cover_c4_2_10 cover_c4_2_11) (gridRight cover_c4_2_12 cover_c4_2_13)))) (gridRight (gridRight (gridRight cover_c4_2_14 (gridRight cover_c4_2_15 cover_c4_2_16)) (gridRight (gridRight cover_c4_2_17 cover_c4_2_18) (gridRight cover_c4_2_19 cover_c4_2_20))) (gridRight (gridRight (gridRight cover_c4_2_21 cover_c4_2_22) (gridRight cover_c4_2_23 cover_c4_2_24)) (gridRight (gridRight cover_c4_2_25 cover_c4_2_26) (gridRight cover_c4_2_27 cover_c4_2_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_2_29 (gridRight cover_c4_2_30 cover_c4_2_31)) (gridRight (gridRight cover_c4_2_32 cover_c4_2_33) (gridRight cover_c4_2_34 cover_c4_2_35))) (gridRight (gridRight (gridRight cover_c4_2_36 cover_c4_2_37) (gridRight cover_c4_2_38 cover_c4_2_39)) (gridRight (gridRight cover_c4_2_40 cover_c4_2_41) (gridRight cover_c4_2_42 cover_c4_2_43)))) (gridRight (gridRight (gridRight cover_c4_2_44 (gridRight cover_c4_2_45 cover_c4_2_46)) (gridRight (gridRight cover_c4_2_47 cover_c4_2_48) (gridRight cover_c4_2_49 cover_c4_2_50))) (gridRight (gridRight (gridRight cover_c4_2_51 cover_c4_2_52) (gridRight cover_c4_2_53 cover_c4_2_54)) (gridRight (gridRight cover_c4_2_55 cover_c4_2_56) (gridRight cover_c4_2_57 cover_c4_2_58))))))

private theorem cover_c4_3_0 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_3_1 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_3_2 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_3_3 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_3_4 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_3_5 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_3_6 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_3_7 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_3_8 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_3_9 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_3_10 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_3_11 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_3_12 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_3_13 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_3_14 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_3_15 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_3_16 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_3_17 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_3_18 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_3_19 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_3_20 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_3_21 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_3_22 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_3_23 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_3_24 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_3_25 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_3_26 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_3_27 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_3_28 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_3_29 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_3_30 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_3_31 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_3_32 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_3_33 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_3_34 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_3_35 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_3_36 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_3_37 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_3_38 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_3_39 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_3_40 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_3_41 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_3_42 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_3_43 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_3_44 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_3_45 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_3_46 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_3_47 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_3_48 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_3_49 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_3_50 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_3_51 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_3_52 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_3_53 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_3_54 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_3_55 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_3_56 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_3_57 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_3_58 : grid allKeysTree c4Blocks_ks3 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_3 : grid allKeysTree c4Blocks_ks3 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_3_0 (gridRight cover_c4_3_1 cover_c4_3_2)) (gridRight (gridRight cover_c4_3_3 cover_c4_3_4) (gridRight cover_c4_3_5 cover_c4_3_6))) (gridRight (gridRight cover_c4_3_7 (gridRight cover_c4_3_8 cover_c4_3_9)) (gridRight (gridRight cover_c4_3_10 cover_c4_3_11) (gridRight cover_c4_3_12 cover_c4_3_13)))) (gridRight (gridRight (gridRight cover_c4_3_14 (gridRight cover_c4_3_15 cover_c4_3_16)) (gridRight (gridRight cover_c4_3_17 cover_c4_3_18) (gridRight cover_c4_3_19 cover_c4_3_20))) (gridRight (gridRight (gridRight cover_c4_3_21 cover_c4_3_22) (gridRight cover_c4_3_23 cover_c4_3_24)) (gridRight (gridRight cover_c4_3_25 cover_c4_3_26) (gridRight cover_c4_3_27 cover_c4_3_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_3_29 (gridRight cover_c4_3_30 cover_c4_3_31)) (gridRight (gridRight cover_c4_3_32 cover_c4_3_33) (gridRight cover_c4_3_34 cover_c4_3_35))) (gridRight (gridRight (gridRight cover_c4_3_36 cover_c4_3_37) (gridRight cover_c4_3_38 cover_c4_3_39)) (gridRight (gridRight cover_c4_3_40 cover_c4_3_41) (gridRight cover_c4_3_42 cover_c4_3_43)))) (gridRight (gridRight (gridRight cover_c4_3_44 (gridRight cover_c4_3_45 cover_c4_3_46)) (gridRight (gridRight cover_c4_3_47 cover_c4_3_48) (gridRight cover_c4_3_49 cover_c4_3_50))) (gridRight (gridRight (gridRight cover_c4_3_51 cover_c4_3_52) (gridRight cover_c4_3_53 cover_c4_3_54)) (gridRight (gridRight cover_c4_3_55 cover_c4_3_56) (gridRight cover_c4_3_57 cover_c4_3_58))))))

private theorem cover_c4_4_0 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_4_1 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_4_2 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_4_3 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_4_4 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_4_5 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_4_6 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_4_7 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_4_8 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_4_9 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_4_10 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_4_11 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_4_12 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_4_13 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_4_14 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_4_15 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_4_16 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_4_17 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_4_18 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_4_19 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_4_20 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_4_21 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_4_22 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_4_23 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_4_24 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_4_25 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_4_26 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_4_27 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_4_28 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_4_29 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_4_30 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_4_31 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_4_32 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_4_33 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_4_34 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_4_35 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_4_36 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_4_37 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_4_38 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_4_39 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_4_40 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_4_41 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_4_42 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_4_43 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_4_44 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_4_45 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_4_46 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_4_47 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_4_48 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_4_49 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_4_50 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_4_51 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_4_52 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_4_53 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_4_54 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_4_55 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_4_56 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_4_57 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_4_58 : grid allKeysTree c4Blocks_ks4 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_4 : grid allKeysTree c4Blocks_ks4 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_4_0 (gridRight cover_c4_4_1 cover_c4_4_2)) (gridRight (gridRight cover_c4_4_3 cover_c4_4_4) (gridRight cover_c4_4_5 cover_c4_4_6))) (gridRight (gridRight cover_c4_4_7 (gridRight cover_c4_4_8 cover_c4_4_9)) (gridRight (gridRight cover_c4_4_10 cover_c4_4_11) (gridRight cover_c4_4_12 cover_c4_4_13)))) (gridRight (gridRight (gridRight cover_c4_4_14 (gridRight cover_c4_4_15 cover_c4_4_16)) (gridRight (gridRight cover_c4_4_17 cover_c4_4_18) (gridRight cover_c4_4_19 cover_c4_4_20))) (gridRight (gridRight (gridRight cover_c4_4_21 cover_c4_4_22) (gridRight cover_c4_4_23 cover_c4_4_24)) (gridRight (gridRight cover_c4_4_25 cover_c4_4_26) (gridRight cover_c4_4_27 cover_c4_4_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_4_29 (gridRight cover_c4_4_30 cover_c4_4_31)) (gridRight (gridRight cover_c4_4_32 cover_c4_4_33) (gridRight cover_c4_4_34 cover_c4_4_35))) (gridRight (gridRight (gridRight cover_c4_4_36 cover_c4_4_37) (gridRight cover_c4_4_38 cover_c4_4_39)) (gridRight (gridRight cover_c4_4_40 cover_c4_4_41) (gridRight cover_c4_4_42 cover_c4_4_43)))) (gridRight (gridRight (gridRight cover_c4_4_44 (gridRight cover_c4_4_45 cover_c4_4_46)) (gridRight (gridRight cover_c4_4_47 cover_c4_4_48) (gridRight cover_c4_4_49 cover_c4_4_50))) (gridRight (gridRight (gridRight cover_c4_4_51 cover_c4_4_52) (gridRight cover_c4_4_53 cover_c4_4_54)) (gridRight (gridRight cover_c4_4_55 cover_c4_4_56) (gridRight cover_c4_4_57 cover_c4_4_58))))))

private theorem cover_c4_5_0 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_5_1 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_5_2 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_5_3 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_5_4 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_5_5 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_5_6 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_5_7 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_5_8 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_5_9 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_5_10 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_5_11 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_5_12 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_5_13 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_5_14 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_5_15 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_5_16 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_5_17 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_5_18 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_5_19 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_5_20 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_5_21 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_5_22 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_5_23 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_5_24 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_5_25 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_5_26 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_5_27 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_5_28 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_5_29 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_5_30 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_5_31 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_5_32 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_5_33 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_5_34 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_5_35 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_5_36 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_5_37 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_5_38 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_5_39 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_5_40 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_5_41 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_5_42 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_5_43 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_5_44 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_5_45 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_5_46 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_5_47 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_5_48 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_5_49 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_5_50 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_5_51 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_5_52 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_5_53 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_5_54 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_5_55 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_5_56 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_5_57 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_5_58 : grid allKeysTree c4Blocks_ks5 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_5 : grid allKeysTree c4Blocks_ks5 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_5_0 (gridRight cover_c4_5_1 cover_c4_5_2)) (gridRight (gridRight cover_c4_5_3 cover_c4_5_4) (gridRight cover_c4_5_5 cover_c4_5_6))) (gridRight (gridRight cover_c4_5_7 (gridRight cover_c4_5_8 cover_c4_5_9)) (gridRight (gridRight cover_c4_5_10 cover_c4_5_11) (gridRight cover_c4_5_12 cover_c4_5_13)))) (gridRight (gridRight (gridRight cover_c4_5_14 (gridRight cover_c4_5_15 cover_c4_5_16)) (gridRight (gridRight cover_c4_5_17 cover_c4_5_18) (gridRight cover_c4_5_19 cover_c4_5_20))) (gridRight (gridRight (gridRight cover_c4_5_21 cover_c4_5_22) (gridRight cover_c4_5_23 cover_c4_5_24)) (gridRight (gridRight cover_c4_5_25 cover_c4_5_26) (gridRight cover_c4_5_27 cover_c4_5_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_5_29 (gridRight cover_c4_5_30 cover_c4_5_31)) (gridRight (gridRight cover_c4_5_32 cover_c4_5_33) (gridRight cover_c4_5_34 cover_c4_5_35))) (gridRight (gridRight (gridRight cover_c4_5_36 cover_c4_5_37) (gridRight cover_c4_5_38 cover_c4_5_39)) (gridRight (gridRight cover_c4_5_40 cover_c4_5_41) (gridRight cover_c4_5_42 cover_c4_5_43)))) (gridRight (gridRight (gridRight cover_c4_5_44 (gridRight cover_c4_5_45 cover_c4_5_46)) (gridRight (gridRight cover_c4_5_47 cover_c4_5_48) (gridRight cover_c4_5_49 cover_c4_5_50))) (gridRight (gridRight (gridRight cover_c4_5_51 cover_c4_5_52) (gridRight cover_c4_5_53 cover_c4_5_54)) (gridRight (gridRight cover_c4_5_55 cover_c4_5_56) (gridRight cover_c4_5_57 cover_c4_5_58))))))

private theorem cover_c4_6_0 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_6_1 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_6_2 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_6_3 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_6_4 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_6_5 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_6_6 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_6_7 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_6_8 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_6_9 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_6_10 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_6_11 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_6_12 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_6_13 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_6_14 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_6_15 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_6_16 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_6_17 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_6_18 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_6_19 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_6_20 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_6_21 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_6_22 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_6_23 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_6_24 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_6_25 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_6_26 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_6_27 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_6_28 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_6_29 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_6_30 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_6_31 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_6_32 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_6_33 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_6_34 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_6_35 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_6_36 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_6_37 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_6_38 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_6_39 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_6_40 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_6_41 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_6_42 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_6_43 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_6_44 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_6_45 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_6_46 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_6_47 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_6_48 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_6_49 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_6_50 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_6_51 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_6_52 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_6_53 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_6_54 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_6_55 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_6_56 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_6_57 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_6_58 : grid allKeysTree c4Blocks_ks6 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_6 : grid allKeysTree c4Blocks_ks6 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_6_0 (gridRight cover_c4_6_1 cover_c4_6_2)) (gridRight (gridRight cover_c4_6_3 cover_c4_6_4) (gridRight cover_c4_6_5 cover_c4_6_6))) (gridRight (gridRight cover_c4_6_7 (gridRight cover_c4_6_8 cover_c4_6_9)) (gridRight (gridRight cover_c4_6_10 cover_c4_6_11) (gridRight cover_c4_6_12 cover_c4_6_13)))) (gridRight (gridRight (gridRight cover_c4_6_14 (gridRight cover_c4_6_15 cover_c4_6_16)) (gridRight (gridRight cover_c4_6_17 cover_c4_6_18) (gridRight cover_c4_6_19 cover_c4_6_20))) (gridRight (gridRight (gridRight cover_c4_6_21 cover_c4_6_22) (gridRight cover_c4_6_23 cover_c4_6_24)) (gridRight (gridRight cover_c4_6_25 cover_c4_6_26) (gridRight cover_c4_6_27 cover_c4_6_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_6_29 (gridRight cover_c4_6_30 cover_c4_6_31)) (gridRight (gridRight cover_c4_6_32 cover_c4_6_33) (gridRight cover_c4_6_34 cover_c4_6_35))) (gridRight (gridRight (gridRight cover_c4_6_36 cover_c4_6_37) (gridRight cover_c4_6_38 cover_c4_6_39)) (gridRight (gridRight cover_c4_6_40 cover_c4_6_41) (gridRight cover_c4_6_42 cover_c4_6_43)))) (gridRight (gridRight (gridRight cover_c4_6_44 (gridRight cover_c4_6_45 cover_c4_6_46)) (gridRight (gridRight cover_c4_6_47 cover_c4_6_48) (gridRight cover_c4_6_49 cover_c4_6_50))) (gridRight (gridRight (gridRight cover_c4_6_51 cover_c4_6_52) (gridRight cover_c4_6_53 cover_c4_6_54)) (gridRight (gridRight cover_c4_6_55 cover_c4_6_56) (gridRight cover_c4_6_57 cover_c4_6_58))))))

private theorem cover_c4_7_0 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_7_1 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_7_2 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_7_3 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_7_4 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_7_5 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_7_6 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_7_7 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_7_8 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_7_9 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_7_10 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_7_11 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_7_12 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_7_13 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_7_14 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_7_15 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_7_16 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_7_17 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_7_18 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_7_19 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_7_20 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_7_21 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_7_22 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_7_23 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_7_24 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_7_25 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_7_26 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_7_27 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_7_28 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_7_29 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_7_30 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_7_31 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_7_32 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_7_33 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_7_34 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_7_35 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_7_36 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_7_37 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_7_38 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_7_39 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_7_40 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_7_41 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_7_42 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_7_43 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_7_44 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_7_45 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_7_46 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_7_47 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_7_48 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_7_49 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_7_50 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_7_51 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_7_52 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_7_53 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_7_54 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_7_55 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_7_56 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_7_57 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_7_58 : grid allKeysTree c4Blocks_ks7 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_7 : grid allKeysTree c4Blocks_ks7 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_7_0 (gridRight cover_c4_7_1 cover_c4_7_2)) (gridRight (gridRight cover_c4_7_3 cover_c4_7_4) (gridRight cover_c4_7_5 cover_c4_7_6))) (gridRight (gridRight cover_c4_7_7 (gridRight cover_c4_7_8 cover_c4_7_9)) (gridRight (gridRight cover_c4_7_10 cover_c4_7_11) (gridRight cover_c4_7_12 cover_c4_7_13)))) (gridRight (gridRight (gridRight cover_c4_7_14 (gridRight cover_c4_7_15 cover_c4_7_16)) (gridRight (gridRight cover_c4_7_17 cover_c4_7_18) (gridRight cover_c4_7_19 cover_c4_7_20))) (gridRight (gridRight (gridRight cover_c4_7_21 cover_c4_7_22) (gridRight cover_c4_7_23 cover_c4_7_24)) (gridRight (gridRight cover_c4_7_25 cover_c4_7_26) (gridRight cover_c4_7_27 cover_c4_7_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_7_29 (gridRight cover_c4_7_30 cover_c4_7_31)) (gridRight (gridRight cover_c4_7_32 cover_c4_7_33) (gridRight cover_c4_7_34 cover_c4_7_35))) (gridRight (gridRight (gridRight cover_c4_7_36 cover_c4_7_37) (gridRight cover_c4_7_38 cover_c4_7_39)) (gridRight (gridRight cover_c4_7_40 cover_c4_7_41) (gridRight cover_c4_7_42 cover_c4_7_43)))) (gridRight (gridRight (gridRight cover_c4_7_44 (gridRight cover_c4_7_45 cover_c4_7_46)) (gridRight (gridRight cover_c4_7_47 cover_c4_7_48) (gridRight cover_c4_7_49 cover_c4_7_50))) (gridRight (gridRight (gridRight cover_c4_7_51 cover_c4_7_52) (gridRight cover_c4_7_53 cover_c4_7_54)) (gridRight (gridRight cover_c4_7_55 cover_c4_7_56) (gridRight cover_c4_7_57 cover_c4_7_58))))))

private theorem cover_c4_8_0 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_8_1 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_8_2 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_8_3 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_8_4 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_8_5 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_8_6 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_8_7 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_8_8 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_8_9 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_8_10 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_8_11 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_8_12 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_8_13 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_8_14 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_8_15 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_8_16 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_8_17 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_8_18 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_8_19 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_8_20 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_8_21 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_8_22 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_8_23 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_8_24 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_8_25 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_8_26 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_8_27 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_8_28 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_8_29 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_8_30 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_8_31 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_8_32 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_8_33 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_8_34 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_8_35 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_8_36 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_8_37 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_8_38 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_8_39 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_8_40 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_8_41 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_8_42 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_8_43 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_8_44 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_8_45 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_8_46 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_8_47 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_8_48 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_8_49 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_8_50 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_8_51 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_8_52 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_8_53 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_8_54 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_8_55 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_8_56 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_8_57 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_8_58 : grid allKeysTree c4Blocks_ks8 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_8 : grid allKeysTree c4Blocks_ks8 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_8_0 (gridRight cover_c4_8_1 cover_c4_8_2)) (gridRight (gridRight cover_c4_8_3 cover_c4_8_4) (gridRight cover_c4_8_5 cover_c4_8_6))) (gridRight (gridRight cover_c4_8_7 (gridRight cover_c4_8_8 cover_c4_8_9)) (gridRight (gridRight cover_c4_8_10 cover_c4_8_11) (gridRight cover_c4_8_12 cover_c4_8_13)))) (gridRight (gridRight (gridRight cover_c4_8_14 (gridRight cover_c4_8_15 cover_c4_8_16)) (gridRight (gridRight cover_c4_8_17 cover_c4_8_18) (gridRight cover_c4_8_19 cover_c4_8_20))) (gridRight (gridRight (gridRight cover_c4_8_21 cover_c4_8_22) (gridRight cover_c4_8_23 cover_c4_8_24)) (gridRight (gridRight cover_c4_8_25 cover_c4_8_26) (gridRight cover_c4_8_27 cover_c4_8_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_8_29 (gridRight cover_c4_8_30 cover_c4_8_31)) (gridRight (gridRight cover_c4_8_32 cover_c4_8_33) (gridRight cover_c4_8_34 cover_c4_8_35))) (gridRight (gridRight (gridRight cover_c4_8_36 cover_c4_8_37) (gridRight cover_c4_8_38 cover_c4_8_39)) (gridRight (gridRight cover_c4_8_40 cover_c4_8_41) (gridRight cover_c4_8_42 cover_c4_8_43)))) (gridRight (gridRight (gridRight cover_c4_8_44 (gridRight cover_c4_8_45 cover_c4_8_46)) (gridRight (gridRight cover_c4_8_47 cover_c4_8_48) (gridRight cover_c4_8_49 cover_c4_8_50))) (gridRight (gridRight (gridRight cover_c4_8_51 cover_c4_8_52) (gridRight cover_c4_8_53 cover_c4_8_54)) (gridRight (gridRight cover_c4_8_55 cover_c4_8_56) (gridRight cover_c4_8_57 cover_c4_8_58))))))

private theorem cover_c4_9_0 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_9_1 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_9_2 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_9_3 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_9_4 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_9_5 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_9_6 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_9_7 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_9_8 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_9_9 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_9_10 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_9_11 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_9_12 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_9_13 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_9_14 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_9_15 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_9_16 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_9_17 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_9_18 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_9_19 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_9_20 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_9_21 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_9_22 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_9_23 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_9_24 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_9_25 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_9_26 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_9_27 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_9_28 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_9_29 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_9_30 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_9_31 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_9_32 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_9_33 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_9_34 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_9_35 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_9_36 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_9_37 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_9_38 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_9_39 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_9_40 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_9_41 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_9_42 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_9_43 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_9_44 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_9_45 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_9_46 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_9_47 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_9_48 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_9_49 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_9_50 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_9_51 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_9_52 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_9_53 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_9_54 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_9_55 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_9_56 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_9_57 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_9_58 : grid allKeysTree c4Blocks_ks9 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_9 : grid allKeysTree c4Blocks_ks9 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_9_0 (gridRight cover_c4_9_1 cover_c4_9_2)) (gridRight (gridRight cover_c4_9_3 cover_c4_9_4) (gridRight cover_c4_9_5 cover_c4_9_6))) (gridRight (gridRight cover_c4_9_7 (gridRight cover_c4_9_8 cover_c4_9_9)) (gridRight (gridRight cover_c4_9_10 cover_c4_9_11) (gridRight cover_c4_9_12 cover_c4_9_13)))) (gridRight (gridRight (gridRight cover_c4_9_14 (gridRight cover_c4_9_15 cover_c4_9_16)) (gridRight (gridRight cover_c4_9_17 cover_c4_9_18) (gridRight cover_c4_9_19 cover_c4_9_20))) (gridRight (gridRight (gridRight cover_c4_9_21 cover_c4_9_22) (gridRight cover_c4_9_23 cover_c4_9_24)) (gridRight (gridRight cover_c4_9_25 cover_c4_9_26) (gridRight cover_c4_9_27 cover_c4_9_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_9_29 (gridRight cover_c4_9_30 cover_c4_9_31)) (gridRight (gridRight cover_c4_9_32 cover_c4_9_33) (gridRight cover_c4_9_34 cover_c4_9_35))) (gridRight (gridRight (gridRight cover_c4_9_36 cover_c4_9_37) (gridRight cover_c4_9_38 cover_c4_9_39)) (gridRight (gridRight cover_c4_9_40 cover_c4_9_41) (gridRight cover_c4_9_42 cover_c4_9_43)))) (gridRight (gridRight (gridRight cover_c4_9_44 (gridRight cover_c4_9_45 cover_c4_9_46)) (gridRight (gridRight cover_c4_9_47 cover_c4_9_48) (gridRight cover_c4_9_49 cover_c4_9_50))) (gridRight (gridRight (gridRight cover_c4_9_51 cover_c4_9_52) (gridRight cover_c4_9_53 cover_c4_9_54)) (gridRight (gridRight cover_c4_9_55 cover_c4_9_56) (gridRight cover_c4_9_57 cover_c4_9_58))))))

private theorem cover_c4_10_0 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_10_1 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_10_2 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_10_3 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_10_4 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_10_5 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_10_6 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_10_7 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_10_8 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_10_9 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_10_10 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_10_11 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_10_12 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_10_13 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_10_14 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_10_15 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_10_16 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_10_17 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_10_18 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_10_19 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_10_20 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_10_21 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_10_22 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_10_23 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_10_24 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_10_25 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_10_26 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_10_27 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_10_28 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_10_29 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_10_30 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_10_31 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_10_32 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_10_33 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_10_34 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_10_35 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_10_36 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_10_37 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_10_38 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_10_39 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_10_40 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_10_41 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_10_42 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_10_43 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_10_44 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_10_45 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_10_46 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_10_47 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_10_48 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_10_49 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_10_50 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_10_51 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_10_52 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_10_53 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_10_54 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_10_55 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_10_56 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_10_57 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_10_58 : grid allKeysTree c4Blocks_ks10 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_10 : grid allKeysTree c4Blocks_ks10 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_10_0 (gridRight cover_c4_10_1 cover_c4_10_2)) (gridRight (gridRight cover_c4_10_3 cover_c4_10_4) (gridRight cover_c4_10_5 cover_c4_10_6))) (gridRight (gridRight cover_c4_10_7 (gridRight cover_c4_10_8 cover_c4_10_9)) (gridRight (gridRight cover_c4_10_10 cover_c4_10_11) (gridRight cover_c4_10_12 cover_c4_10_13)))) (gridRight (gridRight (gridRight cover_c4_10_14 (gridRight cover_c4_10_15 cover_c4_10_16)) (gridRight (gridRight cover_c4_10_17 cover_c4_10_18) (gridRight cover_c4_10_19 cover_c4_10_20))) (gridRight (gridRight (gridRight cover_c4_10_21 cover_c4_10_22) (gridRight cover_c4_10_23 cover_c4_10_24)) (gridRight (gridRight cover_c4_10_25 cover_c4_10_26) (gridRight cover_c4_10_27 cover_c4_10_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_10_29 (gridRight cover_c4_10_30 cover_c4_10_31)) (gridRight (gridRight cover_c4_10_32 cover_c4_10_33) (gridRight cover_c4_10_34 cover_c4_10_35))) (gridRight (gridRight (gridRight cover_c4_10_36 cover_c4_10_37) (gridRight cover_c4_10_38 cover_c4_10_39)) (gridRight (gridRight cover_c4_10_40 cover_c4_10_41) (gridRight cover_c4_10_42 cover_c4_10_43)))) (gridRight (gridRight (gridRight cover_c4_10_44 (gridRight cover_c4_10_45 cover_c4_10_46)) (gridRight (gridRight cover_c4_10_47 cover_c4_10_48) (gridRight cover_c4_10_49 cover_c4_10_50))) (gridRight (gridRight (gridRight cover_c4_10_51 cover_c4_10_52) (gridRight cover_c4_10_53 cover_c4_10_54)) (gridRight (gridRight cover_c4_10_55 cover_c4_10_56) (gridRight cover_c4_10_57 cover_c4_10_58))))))

private theorem cover_c4_11_0 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_11_1 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_11_2 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_11_3 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_11_4 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_11_5 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_11_6 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_11_7 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_11_8 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_11_9 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_11_10 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_11_11 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_11_12 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_11_13 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_11_14 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_11_15 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_11_16 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_11_17 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_11_18 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_11_19 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_11_20 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_11_21 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_11_22 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_11_23 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_11_24 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_11_25 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_11_26 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_11_27 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_11_28 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_11_29 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_11_30 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_11_31 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_11_32 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_11_33 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_11_34 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_11_35 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_11_36 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_11_37 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_11_38 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_11_39 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_11_40 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_11_41 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_11_42 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_11_43 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_11_44 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_11_45 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_11_46 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_11_47 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_11_48 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_11_49 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_11_50 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_11_51 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_11_52 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_11_53 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_11_54 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_11_55 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_11_56 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_11_57 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_11_58 : grid allKeysTree c4Blocks_ks11 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_11 : grid allKeysTree c4Blocks_ks11 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_11_0 (gridRight cover_c4_11_1 cover_c4_11_2)) (gridRight (gridRight cover_c4_11_3 cover_c4_11_4) (gridRight cover_c4_11_5 cover_c4_11_6))) (gridRight (gridRight cover_c4_11_7 (gridRight cover_c4_11_8 cover_c4_11_9)) (gridRight (gridRight cover_c4_11_10 cover_c4_11_11) (gridRight cover_c4_11_12 cover_c4_11_13)))) (gridRight (gridRight (gridRight cover_c4_11_14 (gridRight cover_c4_11_15 cover_c4_11_16)) (gridRight (gridRight cover_c4_11_17 cover_c4_11_18) (gridRight cover_c4_11_19 cover_c4_11_20))) (gridRight (gridRight (gridRight cover_c4_11_21 cover_c4_11_22) (gridRight cover_c4_11_23 cover_c4_11_24)) (gridRight (gridRight cover_c4_11_25 cover_c4_11_26) (gridRight cover_c4_11_27 cover_c4_11_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_11_29 (gridRight cover_c4_11_30 cover_c4_11_31)) (gridRight (gridRight cover_c4_11_32 cover_c4_11_33) (gridRight cover_c4_11_34 cover_c4_11_35))) (gridRight (gridRight (gridRight cover_c4_11_36 cover_c4_11_37) (gridRight cover_c4_11_38 cover_c4_11_39)) (gridRight (gridRight cover_c4_11_40 cover_c4_11_41) (gridRight cover_c4_11_42 cover_c4_11_43)))) (gridRight (gridRight (gridRight cover_c4_11_44 (gridRight cover_c4_11_45 cover_c4_11_46)) (gridRight (gridRight cover_c4_11_47 cover_c4_11_48) (gridRight cover_c4_11_49 cover_c4_11_50))) (gridRight (gridRight (gridRight cover_c4_11_51 cover_c4_11_52) (gridRight cover_c4_11_53 cover_c4_11_54)) (gridRight (gridRight cover_c4_11_55 cover_c4_11_56) (gridRight cover_c4_11_57 cover_c4_11_58))))))

private theorem cover_c4_12_0 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_12_1 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_12_2 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_12_3 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_12_4 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_12_5 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_12_6 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_12_7 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_12_8 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_12_9 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_12_10 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_12_11 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_12_12 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_12_13 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_12_14 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_12_15 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_12_16 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_12_17 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_12_18 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_12_19 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_12_20 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_12_21 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_12_22 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_12_23 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_12_24 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_12_25 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_12_26 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_12_27 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_12_28 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_12_29 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_12_30 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_12_31 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_12_32 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_12_33 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_12_34 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_12_35 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_12_36 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_12_37 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_12_38 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_12_39 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_12_40 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_12_41 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_12_42 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_12_43 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_12_44 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_12_45 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_12_46 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_12_47 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_12_48 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_12_49 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_12_50 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_12_51 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_12_52 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_12_53 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_12_54 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_12_55 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_12_56 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_12_57 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_12_58 : grid allKeysTree c4Blocks_ks12 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_12 : grid allKeysTree c4Blocks_ks12 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_12_0 (gridRight cover_c4_12_1 cover_c4_12_2)) (gridRight (gridRight cover_c4_12_3 cover_c4_12_4) (gridRight cover_c4_12_5 cover_c4_12_6))) (gridRight (gridRight cover_c4_12_7 (gridRight cover_c4_12_8 cover_c4_12_9)) (gridRight (gridRight cover_c4_12_10 cover_c4_12_11) (gridRight cover_c4_12_12 cover_c4_12_13)))) (gridRight (gridRight (gridRight cover_c4_12_14 (gridRight cover_c4_12_15 cover_c4_12_16)) (gridRight (gridRight cover_c4_12_17 cover_c4_12_18) (gridRight cover_c4_12_19 cover_c4_12_20))) (gridRight (gridRight (gridRight cover_c4_12_21 cover_c4_12_22) (gridRight cover_c4_12_23 cover_c4_12_24)) (gridRight (gridRight cover_c4_12_25 cover_c4_12_26) (gridRight cover_c4_12_27 cover_c4_12_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_12_29 (gridRight cover_c4_12_30 cover_c4_12_31)) (gridRight (gridRight cover_c4_12_32 cover_c4_12_33) (gridRight cover_c4_12_34 cover_c4_12_35))) (gridRight (gridRight (gridRight cover_c4_12_36 cover_c4_12_37) (gridRight cover_c4_12_38 cover_c4_12_39)) (gridRight (gridRight cover_c4_12_40 cover_c4_12_41) (gridRight cover_c4_12_42 cover_c4_12_43)))) (gridRight (gridRight (gridRight cover_c4_12_44 (gridRight cover_c4_12_45 cover_c4_12_46)) (gridRight (gridRight cover_c4_12_47 cover_c4_12_48) (gridRight cover_c4_12_49 cover_c4_12_50))) (gridRight (gridRight (gridRight cover_c4_12_51 cover_c4_12_52) (gridRight cover_c4_12_53 cover_c4_12_54)) (gridRight (gridRight cover_c4_12_55 cover_c4_12_56) (gridRight cover_c4_12_57 cover_c4_12_58))))))

private theorem cover_c4_13_0 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks0 = true := by decide +kernel

private theorem cover_c4_13_1 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks1 = true := by decide +kernel

private theorem cover_c4_13_2 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks2 = true := by decide +kernel

private theorem cover_c4_13_3 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks3 = true := by decide +kernel

private theorem cover_c4_13_4 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks4 = true := by decide +kernel

private theorem cover_c4_13_5 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks5 = true := by decide +kernel

private theorem cover_c4_13_6 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks6 = true := by decide +kernel

private theorem cover_c4_13_7 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks7 = true := by decide +kernel

private theorem cover_c4_13_8 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks8 = true := by decide +kernel

private theorem cover_c4_13_9 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks9 = true := by decide +kernel

private theorem cover_c4_13_10 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks10 = true := by decide +kernel

private theorem cover_c4_13_11 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks11 = true := by decide +kernel

private theorem cover_c4_13_12 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks12 = true := by decide +kernel

private theorem cover_c4_13_13 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks13 = true := by decide +kernel

private theorem cover_c4_13_14 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks14 = true := by decide +kernel

private theorem cover_c4_13_15 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks15 = true := by decide +kernel

private theorem cover_c4_13_16 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks16 = true := by decide +kernel

private theorem cover_c4_13_17 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks17 = true := by decide +kernel

private theorem cover_c4_13_18 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks18 = true := by decide +kernel

private theorem cover_c4_13_19 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks19 = true := by decide +kernel

private theorem cover_c4_13_20 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks20 = true := by decide +kernel

private theorem cover_c4_13_21 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks21 = true := by decide +kernel

private theorem cover_c4_13_22 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks22 = true := by decide +kernel

private theorem cover_c4_13_23 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks23 = true := by decide +kernel

private theorem cover_c4_13_24 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks24 = true := by decide +kernel

private theorem cover_c4_13_25 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks25 = true := by decide +kernel

private theorem cover_c4_13_26 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks26 = true := by decide +kernel

private theorem cover_c4_13_27 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks27 = true := by decide +kernel

private theorem cover_c4_13_28 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks28 = true := by decide +kernel

private theorem cover_c4_13_29 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks29 = true := by decide +kernel

private theorem cover_c4_13_30 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks30 = true := by decide +kernel

private theorem cover_c4_13_31 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks31 = true := by decide +kernel

private theorem cover_c4_13_32 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks32 = true := by decide +kernel

private theorem cover_c4_13_33 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks33 = true := by decide +kernel

private theorem cover_c4_13_34 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks34 = true := by decide +kernel

private theorem cover_c4_13_35 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks35 = true := by decide +kernel

private theorem cover_c4_13_36 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks36 = true := by decide +kernel

private theorem cover_c4_13_37 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks37 = true := by decide +kernel

private theorem cover_c4_13_38 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks38 = true := by decide +kernel

private theorem cover_c4_13_39 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks39 = true := by decide +kernel

private theorem cover_c4_13_40 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks40 = true := by decide +kernel

private theorem cover_c4_13_41 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks41 = true := by decide +kernel

private theorem cover_c4_13_42 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks42 = true := by decide +kernel

private theorem cover_c4_13_43 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks43 = true := by decide +kernel

private theorem cover_c4_13_44 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks44 = true := by decide +kernel

private theorem cover_c4_13_45 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks45 = true := by decide +kernel

private theorem cover_c4_13_46 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks46 = true := by decide +kernel

private theorem cover_c4_13_47 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks47 = true := by decide +kernel

private theorem cover_c4_13_48 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks48 = true := by decide +kernel

private theorem cover_c4_13_49 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks49 = true := by decide +kernel

private theorem cover_c4_13_50 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks50 = true := by decide +kernel

private theorem cover_c4_13_51 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks51 = true := by decide +kernel

private theorem cover_c4_13_52 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks52 = true := by decide +kernel

private theorem cover_c4_13_53 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks53 = true := by decide +kernel

private theorem cover_c4_13_54 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks54 = true := by decide +kernel

private theorem cover_c4_13_55 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks55 = true := by decide +kernel

private theorem cover_c4_13_56 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks56 = true := by decide +kernel

private theorem cover_c4_13_57 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks57 = true := by decide +kernel

private theorem cover_c4_13_58 : grid allKeysTree c4Blocks_ks13 d2c3Map_ks58 = true := by decide +kernel

private theorem row_c4_13 : grid allKeysTree c4Blocks_ks13 d2c3Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_c4_13_0 (gridRight cover_c4_13_1 cover_c4_13_2)) (gridRight (gridRight cover_c4_13_3 cover_c4_13_4) (gridRight cover_c4_13_5 cover_c4_13_6))) (gridRight (gridRight cover_c4_13_7 (gridRight cover_c4_13_8 cover_c4_13_9)) (gridRight (gridRight cover_c4_13_10 cover_c4_13_11) (gridRight cover_c4_13_12 cover_c4_13_13)))) (gridRight (gridRight (gridRight cover_c4_13_14 (gridRight cover_c4_13_15 cover_c4_13_16)) (gridRight (gridRight cover_c4_13_17 cover_c4_13_18) (gridRight cover_c4_13_19 cover_c4_13_20))) (gridRight (gridRight (gridRight cover_c4_13_21 cover_c4_13_22) (gridRight cover_c4_13_23 cover_c4_13_24)) (gridRight (gridRight cover_c4_13_25 cover_c4_13_26) (gridRight cover_c4_13_27 cover_c4_13_28))))) (gridRight (gridRight (gridRight (gridRight cover_c4_13_29 (gridRight cover_c4_13_30 cover_c4_13_31)) (gridRight (gridRight cover_c4_13_32 cover_c4_13_33) (gridRight cover_c4_13_34 cover_c4_13_35))) (gridRight (gridRight (gridRight cover_c4_13_36 cover_c4_13_37) (gridRight cover_c4_13_38 cover_c4_13_39)) (gridRight (gridRight cover_c4_13_40 cover_c4_13_41) (gridRight cover_c4_13_42 cover_c4_13_43)))) (gridRight (gridRight (gridRight cover_c4_13_44 (gridRight cover_c4_13_45 cover_c4_13_46)) (gridRight (gridRight cover_c4_13_47 cover_c4_13_48) (gridRight cover_c4_13_49 cover_c4_13_50))) (gridRight (gridRight (gridRight cover_c4_13_51 cover_c4_13_52) (gridRight cover_c4_13_53 cover_c4_13_54)) (gridRight (gridRight cover_c4_13_55 cover_c4_13_56) (gridRight cover_c4_13_57 cover_c4_13_58))))))

theorem c4_covers : coversMap allKeysTree c4Blocks d2c3Map.toList = true :=
  coversOfGrid c4Blocks_keys_eq d2c3Map_keys_eq (gridLeft (gridLeft (gridLeft row_c4_0 (gridLeft row_c4_1 row_c4_2)) (gridLeft (gridLeft row_c4_3 row_c4_4) (gridLeft row_c4_5 row_c4_6))) (gridLeft (gridLeft row_c4_7 (gridLeft row_c4_8 row_c4_9)) (gridLeft (gridLeft row_c4_10 row_c4_11) (gridLeft row_c4_12 row_c4_13))))

private theorem cover_P5_0_0 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_0_1 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_0_2 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_0_3 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_0_4 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_0_5 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_0_6 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_0_7 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_0_8 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_0_9 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_0_10 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_0_11 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_0_12 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_0_13 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_0_14 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_0_15 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_0_16 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_0_17 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_0_18 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_0_19 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_0_20 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_0_21 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_0_22 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_0_23 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_0_24 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_0_25 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_0_26 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_0_27 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_0_28 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_0_29 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_0_30 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_0_31 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_0_32 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_0_33 : grid allKeysTree P5Blocks_ks0 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_0 : grid allKeysTree P5Blocks_ks0 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_0_0 cover_P5_0_1) (gridRight cover_P5_0_2 cover_P5_0_3)) (gridRight (gridRight cover_P5_0_4 cover_P5_0_5) (gridRight cover_P5_0_6 cover_P5_0_7))) (gridRight (gridRight (gridRight cover_P5_0_8 cover_P5_0_9) (gridRight cover_P5_0_10 cover_P5_0_11)) (gridRight (gridRight cover_P5_0_12 cover_P5_0_13) (gridRight cover_P5_0_14 (gridRight cover_P5_0_15 cover_P5_0_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_0_17 cover_P5_0_18) (gridRight cover_P5_0_19 cover_P5_0_20)) (gridRight (gridRight cover_P5_0_21 cover_P5_0_22) (gridRight cover_P5_0_23 cover_P5_0_24))) (gridRight (gridRight (gridRight cover_P5_0_25 cover_P5_0_26) (gridRight cover_P5_0_27 cover_P5_0_28)) (gridRight (gridRight cover_P5_0_29 cover_P5_0_30) (gridRight cover_P5_0_31 (gridRight cover_P5_0_32 cover_P5_0_33))))))

private theorem cover_P5_1_0 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_1_1 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_1_2 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_1_3 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_1_4 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_1_5 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_1_6 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_1_7 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_1_8 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_1_9 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_1_10 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_1_11 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_1_12 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_1_13 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_1_14 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_1_15 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_1_16 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_1_17 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_1_18 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_1_19 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_1_20 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_1_21 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_1_22 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_1_23 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_1_24 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_1_25 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_1_26 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_1_27 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_1_28 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_1_29 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_1_30 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_1_31 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_1_32 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_1_33 : grid allKeysTree P5Blocks_ks1 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_1 : grid allKeysTree P5Blocks_ks1 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_1_0 cover_P5_1_1) (gridRight cover_P5_1_2 cover_P5_1_3)) (gridRight (gridRight cover_P5_1_4 cover_P5_1_5) (gridRight cover_P5_1_6 cover_P5_1_7))) (gridRight (gridRight (gridRight cover_P5_1_8 cover_P5_1_9) (gridRight cover_P5_1_10 cover_P5_1_11)) (gridRight (gridRight cover_P5_1_12 cover_P5_1_13) (gridRight cover_P5_1_14 (gridRight cover_P5_1_15 cover_P5_1_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_1_17 cover_P5_1_18) (gridRight cover_P5_1_19 cover_P5_1_20)) (gridRight (gridRight cover_P5_1_21 cover_P5_1_22) (gridRight cover_P5_1_23 cover_P5_1_24))) (gridRight (gridRight (gridRight cover_P5_1_25 cover_P5_1_26) (gridRight cover_P5_1_27 cover_P5_1_28)) (gridRight (gridRight cover_P5_1_29 cover_P5_1_30) (gridRight cover_P5_1_31 (gridRight cover_P5_1_32 cover_P5_1_33))))))

private theorem cover_P5_2_0 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_2_1 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_2_2 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_2_3 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_2_4 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_2_5 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_2_6 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_2_7 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_2_8 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_2_9 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_2_10 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_2_11 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_2_12 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_2_13 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_2_14 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_2_15 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_2_16 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_2_17 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_2_18 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_2_19 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_2_20 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_2_21 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_2_22 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_2_23 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_2_24 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_2_25 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_2_26 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_2_27 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_2_28 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_2_29 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_2_30 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_2_31 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_2_32 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_2_33 : grid allKeysTree P5Blocks_ks2 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_2 : grid allKeysTree P5Blocks_ks2 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_2_0 cover_P5_2_1) (gridRight cover_P5_2_2 cover_P5_2_3)) (gridRight (gridRight cover_P5_2_4 cover_P5_2_5) (gridRight cover_P5_2_6 cover_P5_2_7))) (gridRight (gridRight (gridRight cover_P5_2_8 cover_P5_2_9) (gridRight cover_P5_2_10 cover_P5_2_11)) (gridRight (gridRight cover_P5_2_12 cover_P5_2_13) (gridRight cover_P5_2_14 (gridRight cover_P5_2_15 cover_P5_2_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_2_17 cover_P5_2_18) (gridRight cover_P5_2_19 cover_P5_2_20)) (gridRight (gridRight cover_P5_2_21 cover_P5_2_22) (gridRight cover_P5_2_23 cover_P5_2_24))) (gridRight (gridRight (gridRight cover_P5_2_25 cover_P5_2_26) (gridRight cover_P5_2_27 cover_P5_2_28)) (gridRight (gridRight cover_P5_2_29 cover_P5_2_30) (gridRight cover_P5_2_31 (gridRight cover_P5_2_32 cover_P5_2_33))))))

private theorem cover_P5_3_0 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_3_1 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_3_2 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_3_3 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_3_4 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_3_5 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_3_6 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_3_7 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_3_8 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_3_9 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_3_10 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_3_11 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_3_12 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_3_13 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_3_14 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_3_15 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_3_16 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_3_17 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_3_18 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_3_19 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_3_20 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_3_21 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_3_22 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_3_23 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_3_24 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_3_25 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_3_26 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_3_27 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_3_28 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_3_29 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_3_30 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_3_31 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_3_32 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_3_33 : grid allKeysTree P5Blocks_ks3 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_3 : grid allKeysTree P5Blocks_ks3 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_3_0 cover_P5_3_1) (gridRight cover_P5_3_2 cover_P5_3_3)) (gridRight (gridRight cover_P5_3_4 cover_P5_3_5) (gridRight cover_P5_3_6 cover_P5_3_7))) (gridRight (gridRight (gridRight cover_P5_3_8 cover_P5_3_9) (gridRight cover_P5_3_10 cover_P5_3_11)) (gridRight (gridRight cover_P5_3_12 cover_P5_3_13) (gridRight cover_P5_3_14 (gridRight cover_P5_3_15 cover_P5_3_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_3_17 cover_P5_3_18) (gridRight cover_P5_3_19 cover_P5_3_20)) (gridRight (gridRight cover_P5_3_21 cover_P5_3_22) (gridRight cover_P5_3_23 cover_P5_3_24))) (gridRight (gridRight (gridRight cover_P5_3_25 cover_P5_3_26) (gridRight cover_P5_3_27 cover_P5_3_28)) (gridRight (gridRight cover_P5_3_29 cover_P5_3_30) (gridRight cover_P5_3_31 (gridRight cover_P5_3_32 cover_P5_3_33))))))

private theorem cover_P5_4_0 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_4_1 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_4_2 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_4_3 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_4_4 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_4_5 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_4_6 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_4_7 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_4_8 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_4_9 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_4_10 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_4_11 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_4_12 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_4_13 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_4_14 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_4_15 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_4_16 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_4_17 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_4_18 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_4_19 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_4_20 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_4_21 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_4_22 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_4_23 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_4_24 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_4_25 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_4_26 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_4_27 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_4_28 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_4_29 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_4_30 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_4_31 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_4_32 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_4_33 : grid allKeysTree P5Blocks_ks4 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_4 : grid allKeysTree P5Blocks_ks4 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_4_0 cover_P5_4_1) (gridRight cover_P5_4_2 cover_P5_4_3)) (gridRight (gridRight cover_P5_4_4 cover_P5_4_5) (gridRight cover_P5_4_6 cover_P5_4_7))) (gridRight (gridRight (gridRight cover_P5_4_8 cover_P5_4_9) (gridRight cover_P5_4_10 cover_P5_4_11)) (gridRight (gridRight cover_P5_4_12 cover_P5_4_13) (gridRight cover_P5_4_14 (gridRight cover_P5_4_15 cover_P5_4_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_4_17 cover_P5_4_18) (gridRight cover_P5_4_19 cover_P5_4_20)) (gridRight (gridRight cover_P5_4_21 cover_P5_4_22) (gridRight cover_P5_4_23 cover_P5_4_24))) (gridRight (gridRight (gridRight cover_P5_4_25 cover_P5_4_26) (gridRight cover_P5_4_27 cover_P5_4_28)) (gridRight (gridRight cover_P5_4_29 cover_P5_4_30) (gridRight cover_P5_4_31 (gridRight cover_P5_4_32 cover_P5_4_33))))))

private theorem cover_P5_5_0 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_5_1 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_5_2 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_5_3 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_5_4 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_5_5 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_5_6 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_5_7 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_5_8 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_5_9 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_5_10 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_5_11 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_5_12 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_5_13 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_5_14 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_5_15 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_5_16 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_5_17 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_5_18 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_5_19 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_5_20 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_5_21 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_5_22 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_5_23 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_5_24 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_5_25 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_5_26 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_5_27 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_5_28 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_5_29 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_5_30 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_5_31 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_5_32 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_5_33 : grid allKeysTree P5Blocks_ks5 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_5 : grid allKeysTree P5Blocks_ks5 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_5_0 cover_P5_5_1) (gridRight cover_P5_5_2 cover_P5_5_3)) (gridRight (gridRight cover_P5_5_4 cover_P5_5_5) (gridRight cover_P5_5_6 cover_P5_5_7))) (gridRight (gridRight (gridRight cover_P5_5_8 cover_P5_5_9) (gridRight cover_P5_5_10 cover_P5_5_11)) (gridRight (gridRight cover_P5_5_12 cover_P5_5_13) (gridRight cover_P5_5_14 (gridRight cover_P5_5_15 cover_P5_5_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_5_17 cover_P5_5_18) (gridRight cover_P5_5_19 cover_P5_5_20)) (gridRight (gridRight cover_P5_5_21 cover_P5_5_22) (gridRight cover_P5_5_23 cover_P5_5_24))) (gridRight (gridRight (gridRight cover_P5_5_25 cover_P5_5_26) (gridRight cover_P5_5_27 cover_P5_5_28)) (gridRight (gridRight cover_P5_5_29 cover_P5_5_30) (gridRight cover_P5_5_31 (gridRight cover_P5_5_32 cover_P5_5_33))))))

private theorem cover_P5_6_0 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_6_1 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_6_2 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_6_3 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_6_4 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_6_5 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_6_6 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_6_7 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_6_8 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_6_9 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_6_10 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_6_11 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_6_12 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_6_13 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_6_14 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_6_15 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_6_16 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_6_17 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_6_18 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_6_19 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_6_20 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_6_21 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_6_22 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_6_23 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_6_24 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_6_25 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_6_26 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_6_27 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_6_28 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_6_29 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_6_30 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_6_31 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_6_32 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_6_33 : grid allKeysTree P5Blocks_ks6 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_6 : grid allKeysTree P5Blocks_ks6 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_6_0 cover_P5_6_1) (gridRight cover_P5_6_2 cover_P5_6_3)) (gridRight (gridRight cover_P5_6_4 cover_P5_6_5) (gridRight cover_P5_6_6 cover_P5_6_7))) (gridRight (gridRight (gridRight cover_P5_6_8 cover_P5_6_9) (gridRight cover_P5_6_10 cover_P5_6_11)) (gridRight (gridRight cover_P5_6_12 cover_P5_6_13) (gridRight cover_P5_6_14 (gridRight cover_P5_6_15 cover_P5_6_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_6_17 cover_P5_6_18) (gridRight cover_P5_6_19 cover_P5_6_20)) (gridRight (gridRight cover_P5_6_21 cover_P5_6_22) (gridRight cover_P5_6_23 cover_P5_6_24))) (gridRight (gridRight (gridRight cover_P5_6_25 cover_P5_6_26) (gridRight cover_P5_6_27 cover_P5_6_28)) (gridRight (gridRight cover_P5_6_29 cover_P5_6_30) (gridRight cover_P5_6_31 (gridRight cover_P5_6_32 cover_P5_6_33))))))

private theorem cover_P5_7_0 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_7_1 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_7_2 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_7_3 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_7_4 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_7_5 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_7_6 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_7_7 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_7_8 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_7_9 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_7_10 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_7_11 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_7_12 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_7_13 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_7_14 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_7_15 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_7_16 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_7_17 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_7_18 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_7_19 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_7_20 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_7_21 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_7_22 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_7_23 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_7_24 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_7_25 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_7_26 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_7_27 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_7_28 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_7_29 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_7_30 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_7_31 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_7_32 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_7_33 : grid allKeysTree P5Blocks_ks7 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_7 : grid allKeysTree P5Blocks_ks7 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_7_0 cover_P5_7_1) (gridRight cover_P5_7_2 cover_P5_7_3)) (gridRight (gridRight cover_P5_7_4 cover_P5_7_5) (gridRight cover_P5_7_6 cover_P5_7_7))) (gridRight (gridRight (gridRight cover_P5_7_8 cover_P5_7_9) (gridRight cover_P5_7_10 cover_P5_7_11)) (gridRight (gridRight cover_P5_7_12 cover_P5_7_13) (gridRight cover_P5_7_14 (gridRight cover_P5_7_15 cover_P5_7_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_7_17 cover_P5_7_18) (gridRight cover_P5_7_19 cover_P5_7_20)) (gridRight (gridRight cover_P5_7_21 cover_P5_7_22) (gridRight cover_P5_7_23 cover_P5_7_24))) (gridRight (gridRight (gridRight cover_P5_7_25 cover_P5_7_26) (gridRight cover_P5_7_27 cover_P5_7_28)) (gridRight (gridRight cover_P5_7_29 cover_P5_7_30) (gridRight cover_P5_7_31 (gridRight cover_P5_7_32 cover_P5_7_33))))))

private theorem cover_P5_8_0 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_8_1 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_8_2 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_8_3 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_8_4 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_8_5 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_8_6 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_8_7 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_8_8 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_8_9 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_8_10 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_8_11 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_8_12 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_8_13 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_8_14 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_8_15 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_8_16 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_8_17 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_8_18 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_8_19 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_8_20 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_8_21 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_8_22 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_8_23 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_8_24 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_8_25 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_8_26 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_8_27 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_8_28 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_8_29 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_8_30 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_8_31 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_8_32 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_8_33 : grid allKeysTree P5Blocks_ks8 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_8 : grid allKeysTree P5Blocks_ks8 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_8_0 cover_P5_8_1) (gridRight cover_P5_8_2 cover_P5_8_3)) (gridRight (gridRight cover_P5_8_4 cover_P5_8_5) (gridRight cover_P5_8_6 cover_P5_8_7))) (gridRight (gridRight (gridRight cover_P5_8_8 cover_P5_8_9) (gridRight cover_P5_8_10 cover_P5_8_11)) (gridRight (gridRight cover_P5_8_12 cover_P5_8_13) (gridRight cover_P5_8_14 (gridRight cover_P5_8_15 cover_P5_8_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_8_17 cover_P5_8_18) (gridRight cover_P5_8_19 cover_P5_8_20)) (gridRight (gridRight cover_P5_8_21 cover_P5_8_22) (gridRight cover_P5_8_23 cover_P5_8_24))) (gridRight (gridRight (gridRight cover_P5_8_25 cover_P5_8_26) (gridRight cover_P5_8_27 cover_P5_8_28)) (gridRight (gridRight cover_P5_8_29 cover_P5_8_30) (gridRight cover_P5_8_31 (gridRight cover_P5_8_32 cover_P5_8_33))))))

private theorem cover_P5_9_0 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_9_1 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_9_2 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_9_3 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_9_4 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_9_5 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_9_6 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_9_7 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_9_8 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_9_9 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_9_10 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_9_11 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_9_12 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_9_13 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_9_14 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_9_15 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_9_16 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_9_17 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_9_18 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_9_19 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_9_20 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_9_21 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_9_22 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_9_23 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_9_24 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_9_25 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_9_26 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_9_27 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_9_28 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_9_29 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_9_30 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_9_31 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_9_32 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_9_33 : grid allKeysTree P5Blocks_ks9 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_9 : grid allKeysTree P5Blocks_ks9 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_9_0 cover_P5_9_1) (gridRight cover_P5_9_2 cover_P5_9_3)) (gridRight (gridRight cover_P5_9_4 cover_P5_9_5) (gridRight cover_P5_9_6 cover_P5_9_7))) (gridRight (gridRight (gridRight cover_P5_9_8 cover_P5_9_9) (gridRight cover_P5_9_10 cover_P5_9_11)) (gridRight (gridRight cover_P5_9_12 cover_P5_9_13) (gridRight cover_P5_9_14 (gridRight cover_P5_9_15 cover_P5_9_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_9_17 cover_P5_9_18) (gridRight cover_P5_9_19 cover_P5_9_20)) (gridRight (gridRight cover_P5_9_21 cover_P5_9_22) (gridRight cover_P5_9_23 cover_P5_9_24))) (gridRight (gridRight (gridRight cover_P5_9_25 cover_P5_9_26) (gridRight cover_P5_9_27 cover_P5_9_28)) (gridRight (gridRight cover_P5_9_29 cover_P5_9_30) (gridRight cover_P5_9_31 (gridRight cover_P5_9_32 cover_P5_9_33))))))

private theorem cover_P5_10_0 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_10_1 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_10_2 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_10_3 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_10_4 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_10_5 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_10_6 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_10_7 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_10_8 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_10_9 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_10_10 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_10_11 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_10_12 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_10_13 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_10_14 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_10_15 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_10_16 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_10_17 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_10_18 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_10_19 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_10_20 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_10_21 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_10_22 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_10_23 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_10_24 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_10_25 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_10_26 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_10_27 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_10_28 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_10_29 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_10_30 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_10_31 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_10_32 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_10_33 : grid allKeysTree P5Blocks_ks10 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_10 : grid allKeysTree P5Blocks_ks10 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_10_0 cover_P5_10_1) (gridRight cover_P5_10_2 cover_P5_10_3)) (gridRight (gridRight cover_P5_10_4 cover_P5_10_5) (gridRight cover_P5_10_6 cover_P5_10_7))) (gridRight (gridRight (gridRight cover_P5_10_8 cover_P5_10_9) (gridRight cover_P5_10_10 cover_P5_10_11)) (gridRight (gridRight cover_P5_10_12 cover_P5_10_13) (gridRight cover_P5_10_14 (gridRight cover_P5_10_15 cover_P5_10_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_10_17 cover_P5_10_18) (gridRight cover_P5_10_19 cover_P5_10_20)) (gridRight (gridRight cover_P5_10_21 cover_P5_10_22) (gridRight cover_P5_10_23 cover_P5_10_24))) (gridRight (gridRight (gridRight cover_P5_10_25 cover_P5_10_26) (gridRight cover_P5_10_27 cover_P5_10_28)) (gridRight (gridRight cover_P5_10_29 cover_P5_10_30) (gridRight cover_P5_10_31 (gridRight cover_P5_10_32 cover_P5_10_33))))))

private theorem cover_P5_11_0 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks0 = true := by decide +kernel

private theorem cover_P5_11_1 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks1 = true := by decide +kernel

private theorem cover_P5_11_2 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks2 = true := by decide +kernel

private theorem cover_P5_11_3 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks3 = true := by decide +kernel

private theorem cover_P5_11_4 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks4 = true := by decide +kernel

private theorem cover_P5_11_5 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks5 = true := by decide +kernel

private theorem cover_P5_11_6 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks6 = true := by decide +kernel

private theorem cover_P5_11_7 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks7 = true := by decide +kernel

private theorem cover_P5_11_8 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks8 = true := by decide +kernel

private theorem cover_P5_11_9 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks9 = true := by decide +kernel

private theorem cover_P5_11_10 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks10 = true := by decide +kernel

private theorem cover_P5_11_11 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks11 = true := by decide +kernel

private theorem cover_P5_11_12 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks12 = true := by decide +kernel

private theorem cover_P5_11_13 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks13 = true := by decide +kernel

private theorem cover_P5_11_14 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks14 = true := by decide +kernel

private theorem cover_P5_11_15 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks15 = true := by decide +kernel

private theorem cover_P5_11_16 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks16 = true := by decide +kernel

private theorem cover_P5_11_17 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks17 = true := by decide +kernel

private theorem cover_P5_11_18 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks18 = true := by decide +kernel

private theorem cover_P5_11_19 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks19 = true := by decide +kernel

private theorem cover_P5_11_20 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks20 = true := by decide +kernel

private theorem cover_P5_11_21 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks21 = true := by decide +kernel

private theorem cover_P5_11_22 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks22 = true := by decide +kernel

private theorem cover_P5_11_23 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks23 = true := by decide +kernel

private theorem cover_P5_11_24 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks24 = true := by decide +kernel

private theorem cover_P5_11_25 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks25 = true := by decide +kernel

private theorem cover_P5_11_26 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks26 = true := by decide +kernel

private theorem cover_P5_11_27 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks27 = true := by decide +kernel

private theorem cover_P5_11_28 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks28 = true := by decide +kernel

private theorem cover_P5_11_29 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks29 = true := by decide +kernel

private theorem cover_P5_11_30 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks30 = true := by decide +kernel

private theorem cover_P5_11_31 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks31 = true := by decide +kernel

private theorem cover_P5_11_32 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks32 = true := by decide +kernel

private theorem cover_P5_11_33 : grid allKeysTree P5Blocks_ks11 negD2c2Map_ks33 = true := by decide +kernel

private theorem row_P5_11 : grid allKeysTree P5Blocks_ks11 negD2c2Map_keys = true :=
  (gridRight (gridRight (gridRight (gridRight (gridRight cover_P5_11_0 cover_P5_11_1) (gridRight cover_P5_11_2 cover_P5_11_3)) (gridRight (gridRight cover_P5_11_4 cover_P5_11_5) (gridRight cover_P5_11_6 cover_P5_11_7))) (gridRight (gridRight (gridRight cover_P5_11_8 cover_P5_11_9) (gridRight cover_P5_11_10 cover_P5_11_11)) (gridRight (gridRight cover_P5_11_12 cover_P5_11_13) (gridRight cover_P5_11_14 (gridRight cover_P5_11_15 cover_P5_11_16))))) (gridRight (gridRight (gridRight (gridRight cover_P5_11_17 cover_P5_11_18) (gridRight cover_P5_11_19 cover_P5_11_20)) (gridRight (gridRight cover_P5_11_21 cover_P5_11_22) (gridRight cover_P5_11_23 cover_P5_11_24))) (gridRight (gridRight (gridRight cover_P5_11_25 cover_P5_11_26) (gridRight cover_P5_11_27 cover_P5_11_28)) (gridRight (gridRight cover_P5_11_29 cover_P5_11_30) (gridRight cover_P5_11_31 (gridRight cover_P5_11_32 cover_P5_11_33))))))

theorem P5_covers : coversMap allKeysTree P5Blocks negD2c2Map.toList = true :=
  coversOfGrid P5Blocks_keys_eq negD2c2Map_keys_eq (gridLeft (gridLeft (gridLeft row_P5_0 (gridLeft row_P5_1 row_P5_2)) (gridLeft row_P5_3 (gridLeft row_P5_4 row_P5_5))) (gridLeft (gridLeft row_P5_6 (gridLeft row_P5_7 row_P5_8)) (gridLeft row_P5_9 (gridLeft row_P5_10 row_P5_11))))

private theorem cover_l5_0_0 : grid allKeysTree l5Blocks_ks0 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_0_1 : grid allKeysTree l5Blocks_ks0 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_0_2 : grid allKeysTree l5Blocks_ks0 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_0_3 : grid allKeysTree l5Blocks_ks0 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_0_4 : grid allKeysTree l5Blocks_ks0 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_0_5 : grid allKeysTree l5Blocks_ks0 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_0_6 : grid allKeysTree l5Blocks_ks0 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_0_7 : grid allKeysTree l5Blocks_ks0 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_0_8 : grid allKeysTree l5Blocks_ks0 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_0_9 : grid allKeysTree l5Blocks_ks0 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_0 : grid allKeysTree l5Blocks_ks0 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_0_0 cover_l5_0_1) (gridRight cover_l5_0_2 (gridRight cover_l5_0_3 cover_l5_0_4))) (gridRight (gridRight cover_l5_0_5 cover_l5_0_6) (gridRight cover_l5_0_7 (gridRight cover_l5_0_8 cover_l5_0_9))))

private theorem cover_l5_1_0 : grid allKeysTree l5Blocks_ks1 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_1_1 : grid allKeysTree l5Blocks_ks1 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_1_2 : grid allKeysTree l5Blocks_ks1 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_1_3 : grid allKeysTree l5Blocks_ks1 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_1_4 : grid allKeysTree l5Blocks_ks1 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_1_5 : grid allKeysTree l5Blocks_ks1 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_1_6 : grid allKeysTree l5Blocks_ks1 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_1_7 : grid allKeysTree l5Blocks_ks1 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_1_8 : grid allKeysTree l5Blocks_ks1 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_1_9 : grid allKeysTree l5Blocks_ks1 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_1 : grid allKeysTree l5Blocks_ks1 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_1_0 cover_l5_1_1) (gridRight cover_l5_1_2 (gridRight cover_l5_1_3 cover_l5_1_4))) (gridRight (gridRight cover_l5_1_5 cover_l5_1_6) (gridRight cover_l5_1_7 (gridRight cover_l5_1_8 cover_l5_1_9))))

private theorem cover_l5_2_0 : grid allKeysTree l5Blocks_ks2 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_2_1 : grid allKeysTree l5Blocks_ks2 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_2_2 : grid allKeysTree l5Blocks_ks2 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_2_3 : grid allKeysTree l5Blocks_ks2 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_2_4 : grid allKeysTree l5Blocks_ks2 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_2_5 : grid allKeysTree l5Blocks_ks2 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_2_6 : grid allKeysTree l5Blocks_ks2 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_2_7 : grid allKeysTree l5Blocks_ks2 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_2_8 : grid allKeysTree l5Blocks_ks2 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_2_9 : grid allKeysTree l5Blocks_ks2 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_2 : grid allKeysTree l5Blocks_ks2 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_2_0 cover_l5_2_1) (gridRight cover_l5_2_2 (gridRight cover_l5_2_3 cover_l5_2_4))) (gridRight (gridRight cover_l5_2_5 cover_l5_2_6) (gridRight cover_l5_2_7 (gridRight cover_l5_2_8 cover_l5_2_9))))

private theorem cover_l5_3_0 : grid allKeysTree l5Blocks_ks3 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_3_1 : grid allKeysTree l5Blocks_ks3 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_3_2 : grid allKeysTree l5Blocks_ks3 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_3_3 : grid allKeysTree l5Blocks_ks3 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_3_4 : grid allKeysTree l5Blocks_ks3 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_3_5 : grid allKeysTree l5Blocks_ks3 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_3_6 : grid allKeysTree l5Blocks_ks3 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_3_7 : grid allKeysTree l5Blocks_ks3 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_3_8 : grid allKeysTree l5Blocks_ks3 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_3_9 : grid allKeysTree l5Blocks_ks3 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_3 : grid allKeysTree l5Blocks_ks3 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_3_0 cover_l5_3_1) (gridRight cover_l5_3_2 (gridRight cover_l5_3_3 cover_l5_3_4))) (gridRight (gridRight cover_l5_3_5 cover_l5_3_6) (gridRight cover_l5_3_7 (gridRight cover_l5_3_8 cover_l5_3_9))))

private theorem cover_l5_4_0 : grid allKeysTree l5Blocks_ks4 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_4_1 : grid allKeysTree l5Blocks_ks4 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_4_2 : grid allKeysTree l5Blocks_ks4 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_4_3 : grid allKeysTree l5Blocks_ks4 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_4_4 : grid allKeysTree l5Blocks_ks4 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_4_5 : grid allKeysTree l5Blocks_ks4 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_4_6 : grid allKeysTree l5Blocks_ks4 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_4_7 : grid allKeysTree l5Blocks_ks4 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_4_8 : grid allKeysTree l5Blocks_ks4 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_4_9 : grid allKeysTree l5Blocks_ks4 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_4 : grid allKeysTree l5Blocks_ks4 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_4_0 cover_l5_4_1) (gridRight cover_l5_4_2 (gridRight cover_l5_4_3 cover_l5_4_4))) (gridRight (gridRight cover_l5_4_5 cover_l5_4_6) (gridRight cover_l5_4_7 (gridRight cover_l5_4_8 cover_l5_4_9))))

private theorem cover_l5_5_0 : grid allKeysTree l5Blocks_ks5 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_5_1 : grid allKeysTree l5Blocks_ks5 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_5_2 : grid allKeysTree l5Blocks_ks5 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_5_3 : grid allKeysTree l5Blocks_ks5 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_5_4 : grid allKeysTree l5Blocks_ks5 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_5_5 : grid allKeysTree l5Blocks_ks5 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_5_6 : grid allKeysTree l5Blocks_ks5 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_5_7 : grid allKeysTree l5Blocks_ks5 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_5_8 : grid allKeysTree l5Blocks_ks5 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_5_9 : grid allKeysTree l5Blocks_ks5 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_5 : grid allKeysTree l5Blocks_ks5 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_5_0 cover_l5_5_1) (gridRight cover_l5_5_2 (gridRight cover_l5_5_3 cover_l5_5_4))) (gridRight (gridRight cover_l5_5_5 cover_l5_5_6) (gridRight cover_l5_5_7 (gridRight cover_l5_5_8 cover_l5_5_9))))

private theorem cover_l5_6_0 : grid allKeysTree l5Blocks_ks6 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_6_1 : grid allKeysTree l5Blocks_ks6 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_6_2 : grid allKeysTree l5Blocks_ks6 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_6_3 : grid allKeysTree l5Blocks_ks6 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_6_4 : grid allKeysTree l5Blocks_ks6 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_6_5 : grid allKeysTree l5Blocks_ks6 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_6_6 : grid allKeysTree l5Blocks_ks6 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_6_7 : grid allKeysTree l5Blocks_ks6 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_6_8 : grid allKeysTree l5Blocks_ks6 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_6_9 : grid allKeysTree l5Blocks_ks6 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_6 : grid allKeysTree l5Blocks_ks6 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_6_0 cover_l5_6_1) (gridRight cover_l5_6_2 (gridRight cover_l5_6_3 cover_l5_6_4))) (gridRight (gridRight cover_l5_6_5 cover_l5_6_6) (gridRight cover_l5_6_7 (gridRight cover_l5_6_8 cover_l5_6_9))))

private theorem cover_l5_7_0 : grid allKeysTree l5Blocks_ks7 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_7_1 : grid allKeysTree l5Blocks_ks7 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_7_2 : grid allKeysTree l5Blocks_ks7 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_7_3 : grid allKeysTree l5Blocks_ks7 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_7_4 : grid allKeysTree l5Blocks_ks7 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_7_5 : grid allKeysTree l5Blocks_ks7 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_7_6 : grid allKeysTree l5Blocks_ks7 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_7_7 : grid allKeysTree l5Blocks_ks7 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_7_8 : grid allKeysTree l5Blocks_ks7 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_7_9 : grid allKeysTree l5Blocks_ks7 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_7 : grid allKeysTree l5Blocks_ks7 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_7_0 cover_l5_7_1) (gridRight cover_l5_7_2 (gridRight cover_l5_7_3 cover_l5_7_4))) (gridRight (gridRight cover_l5_7_5 cover_l5_7_6) (gridRight cover_l5_7_7 (gridRight cover_l5_7_8 cover_l5_7_9))))

private theorem cover_l5_8_0 : grid allKeysTree l5Blocks_ks8 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_8_1 : grid allKeysTree l5Blocks_ks8 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_8_2 : grid allKeysTree l5Blocks_ks8 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_8_3 : grid allKeysTree l5Blocks_ks8 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_8_4 : grid allKeysTree l5Blocks_ks8 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_8_5 : grid allKeysTree l5Blocks_ks8 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_8_6 : grid allKeysTree l5Blocks_ks8 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_8_7 : grid allKeysTree l5Blocks_ks8 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_8_8 : grid allKeysTree l5Blocks_ks8 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_8_9 : grid allKeysTree l5Blocks_ks8 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_8 : grid allKeysTree l5Blocks_ks8 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_8_0 cover_l5_8_1) (gridRight cover_l5_8_2 (gridRight cover_l5_8_3 cover_l5_8_4))) (gridRight (gridRight cover_l5_8_5 cover_l5_8_6) (gridRight cover_l5_8_7 (gridRight cover_l5_8_8 cover_l5_8_9))))

private theorem cover_l5_9_0 : grid allKeysTree l5Blocks_ks9 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_9_1 : grid allKeysTree l5Blocks_ks9 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_9_2 : grid allKeysTree l5Blocks_ks9 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_9_3 : grid allKeysTree l5Blocks_ks9 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_9_4 : grid allKeysTree l5Blocks_ks9 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_9_5 : grid allKeysTree l5Blocks_ks9 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_9_6 : grid allKeysTree l5Blocks_ks9 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_9_7 : grid allKeysTree l5Blocks_ks9 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_9_8 : grid allKeysTree l5Blocks_ks9 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_9_9 : grid allKeysTree l5Blocks_ks9 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_9 : grid allKeysTree l5Blocks_ks9 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_9_0 cover_l5_9_1) (gridRight cover_l5_9_2 (gridRight cover_l5_9_3 cover_l5_9_4))) (gridRight (gridRight cover_l5_9_5 cover_l5_9_6) (gridRight cover_l5_9_7 (gridRight cover_l5_9_8 cover_l5_9_9))))

private theorem cover_l5_10_0 : grid allKeysTree l5Blocks_ks10 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_10_1 : grid allKeysTree l5Blocks_ks10 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_10_2 : grid allKeysTree l5Blocks_ks10 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_10_3 : grid allKeysTree l5Blocks_ks10 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_10_4 : grid allKeysTree l5Blocks_ks10 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_10_5 : grid allKeysTree l5Blocks_ks10 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_10_6 : grid allKeysTree l5Blocks_ks10 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_10_7 : grid allKeysTree l5Blocks_ks10 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_10_8 : grid allKeysTree l5Blocks_ks10 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_10_9 : grid allKeysTree l5Blocks_ks10 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_10 : grid allKeysTree l5Blocks_ks10 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_10_0 cover_l5_10_1) (gridRight cover_l5_10_2 (gridRight cover_l5_10_3 cover_l5_10_4))) (gridRight (gridRight cover_l5_10_5 cover_l5_10_6) (gridRight cover_l5_10_7 (gridRight cover_l5_10_8 cover_l5_10_9))))

private theorem cover_l5_11_0 : grid allKeysTree l5Blocks_ks11 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_11_1 : grid allKeysTree l5Blocks_ks11 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_11_2 : grid allKeysTree l5Blocks_ks11 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_11_3 : grid allKeysTree l5Blocks_ks11 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_11_4 : grid allKeysTree l5Blocks_ks11 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_11_5 : grid allKeysTree l5Blocks_ks11 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_11_6 : grid allKeysTree l5Blocks_ks11 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_11_7 : grid allKeysTree l5Blocks_ks11 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_11_8 : grid allKeysTree l5Blocks_ks11 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_11_9 : grid allKeysTree l5Blocks_ks11 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_11 : grid allKeysTree l5Blocks_ks11 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_11_0 cover_l5_11_1) (gridRight cover_l5_11_2 (gridRight cover_l5_11_3 cover_l5_11_4))) (gridRight (gridRight cover_l5_11_5 cover_l5_11_6) (gridRight cover_l5_11_7 (gridRight cover_l5_11_8 cover_l5_11_9))))

private theorem cover_l5_12_0 : grid allKeysTree l5Blocks_ks12 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_12_1 : grid allKeysTree l5Blocks_ks12 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_12_2 : grid allKeysTree l5Blocks_ks12 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_12_3 : grid allKeysTree l5Blocks_ks12 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_12_4 : grid allKeysTree l5Blocks_ks12 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_12_5 : grid allKeysTree l5Blocks_ks12 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_12_6 : grid allKeysTree l5Blocks_ks12 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_12_7 : grid allKeysTree l5Blocks_ks12 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_12_8 : grid allKeysTree l5Blocks_ks12 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_12_9 : grid allKeysTree l5Blocks_ks12 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_12 : grid allKeysTree l5Blocks_ks12 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_12_0 cover_l5_12_1) (gridRight cover_l5_12_2 (gridRight cover_l5_12_3 cover_l5_12_4))) (gridRight (gridRight cover_l5_12_5 cover_l5_12_6) (gridRight cover_l5_12_7 (gridRight cover_l5_12_8 cover_l5_12_9))))

private theorem cover_l5_13_0 : grid allKeysTree l5Blocks_ks13 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_13_1 : grid allKeysTree l5Blocks_ks13 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_13_2 : grid allKeysTree l5Blocks_ks13 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_13_3 : grid allKeysTree l5Blocks_ks13 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_13_4 : grid allKeysTree l5Blocks_ks13 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_13_5 : grid allKeysTree l5Blocks_ks13 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_13_6 : grid allKeysTree l5Blocks_ks13 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_13_7 : grid allKeysTree l5Blocks_ks13 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_13_8 : grid allKeysTree l5Blocks_ks13 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_13_9 : grid allKeysTree l5Blocks_ks13 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_13 : grid allKeysTree l5Blocks_ks13 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_13_0 cover_l5_13_1) (gridRight cover_l5_13_2 (gridRight cover_l5_13_3 cover_l5_13_4))) (gridRight (gridRight cover_l5_13_5 cover_l5_13_6) (gridRight cover_l5_13_7 (gridRight cover_l5_13_8 cover_l5_13_9))))

private theorem cover_l5_14_0 : grid allKeysTree l5Blocks_ks14 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_14_1 : grid allKeysTree l5Blocks_ks14 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_14_2 : grid allKeysTree l5Blocks_ks14 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_14_3 : grid allKeysTree l5Blocks_ks14 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_14_4 : grid allKeysTree l5Blocks_ks14 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_14_5 : grid allKeysTree l5Blocks_ks14 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_14_6 : grid allKeysTree l5Blocks_ks14 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_14_7 : grid allKeysTree l5Blocks_ks14 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_14_8 : grid allKeysTree l5Blocks_ks14 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_14_9 : grid allKeysTree l5Blocks_ks14 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_14 : grid allKeysTree l5Blocks_ks14 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_14_0 cover_l5_14_1) (gridRight cover_l5_14_2 (gridRight cover_l5_14_3 cover_l5_14_4))) (gridRight (gridRight cover_l5_14_5 cover_l5_14_6) (gridRight cover_l5_14_7 (gridRight cover_l5_14_8 cover_l5_14_9))))

private theorem cover_l5_15_0 : grid allKeysTree l5Blocks_ks15 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_15_1 : grid allKeysTree l5Blocks_ks15 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_15_2 : grid allKeysTree l5Blocks_ks15 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_15_3 : grid allKeysTree l5Blocks_ks15 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_15_4 : grid allKeysTree l5Blocks_ks15 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_15_5 : grid allKeysTree l5Blocks_ks15 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_15_6 : grid allKeysTree l5Blocks_ks15 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_15_7 : grid allKeysTree l5Blocks_ks15 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_15_8 : grid allKeysTree l5Blocks_ks15 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_15_9 : grid allKeysTree l5Blocks_ks15 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_15 : grid allKeysTree l5Blocks_ks15 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_15_0 cover_l5_15_1) (gridRight cover_l5_15_2 (gridRight cover_l5_15_3 cover_l5_15_4))) (gridRight (gridRight cover_l5_15_5 cover_l5_15_6) (gridRight cover_l5_15_7 (gridRight cover_l5_15_8 cover_l5_15_9))))

private theorem cover_l5_16_0 : grid allKeysTree l5Blocks_ks16 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_16_1 : grid allKeysTree l5Blocks_ks16 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_16_2 : grid allKeysTree l5Blocks_ks16 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_16_3 : grid allKeysTree l5Blocks_ks16 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_16_4 : grid allKeysTree l5Blocks_ks16 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_16_5 : grid allKeysTree l5Blocks_ks16 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_16_6 : grid allKeysTree l5Blocks_ks16 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_16_7 : grid allKeysTree l5Blocks_ks16 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_16_8 : grid allKeysTree l5Blocks_ks16 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_16_9 : grid allKeysTree l5Blocks_ks16 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_16 : grid allKeysTree l5Blocks_ks16 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_16_0 cover_l5_16_1) (gridRight cover_l5_16_2 (gridRight cover_l5_16_3 cover_l5_16_4))) (gridRight (gridRight cover_l5_16_5 cover_l5_16_6) (gridRight cover_l5_16_7 (gridRight cover_l5_16_8 cover_l5_16_9))))

private theorem cover_l5_17_0 : grid allKeysTree l5Blocks_ks17 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_17_1 : grid allKeysTree l5Blocks_ks17 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_17_2 : grid allKeysTree l5Blocks_ks17 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_17_3 : grid allKeysTree l5Blocks_ks17 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_17_4 : grid allKeysTree l5Blocks_ks17 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_17_5 : grid allKeysTree l5Blocks_ks17 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_17_6 : grid allKeysTree l5Blocks_ks17 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_17_7 : grid allKeysTree l5Blocks_ks17 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_17_8 : grid allKeysTree l5Blocks_ks17 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_17_9 : grid allKeysTree l5Blocks_ks17 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_17 : grid allKeysTree l5Blocks_ks17 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_17_0 cover_l5_17_1) (gridRight cover_l5_17_2 (gridRight cover_l5_17_3 cover_l5_17_4))) (gridRight (gridRight cover_l5_17_5 cover_l5_17_6) (gridRight cover_l5_17_7 (gridRight cover_l5_17_8 cover_l5_17_9))))

private theorem cover_l5_18_0 : grid allKeysTree l5Blocks_ks18 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_18_1 : grid allKeysTree l5Blocks_ks18 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_18_2 : grid allKeysTree l5Blocks_ks18 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_18_3 : grid allKeysTree l5Blocks_ks18 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_18_4 : grid allKeysTree l5Blocks_ks18 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_18_5 : grid allKeysTree l5Blocks_ks18 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_18_6 : grid allKeysTree l5Blocks_ks18 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_18_7 : grid allKeysTree l5Blocks_ks18 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_18_8 : grid allKeysTree l5Blocks_ks18 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_18_9 : grid allKeysTree l5Blocks_ks18 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_18 : grid allKeysTree l5Blocks_ks18 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_18_0 cover_l5_18_1) (gridRight cover_l5_18_2 (gridRight cover_l5_18_3 cover_l5_18_4))) (gridRight (gridRight cover_l5_18_5 cover_l5_18_6) (gridRight cover_l5_18_7 (gridRight cover_l5_18_8 cover_l5_18_9))))

private theorem cover_l5_19_0 : grid allKeysTree l5Blocks_ks19 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_19_1 : grid allKeysTree l5Blocks_ks19 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_19_2 : grid allKeysTree l5Blocks_ks19 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_19_3 : grid allKeysTree l5Blocks_ks19 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_19_4 : grid allKeysTree l5Blocks_ks19 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_19_5 : grid allKeysTree l5Blocks_ks19 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_19_6 : grid allKeysTree l5Blocks_ks19 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_19_7 : grid allKeysTree l5Blocks_ks19 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_19_8 : grid allKeysTree l5Blocks_ks19 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_19_9 : grid allKeysTree l5Blocks_ks19 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_19 : grid allKeysTree l5Blocks_ks19 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_19_0 cover_l5_19_1) (gridRight cover_l5_19_2 (gridRight cover_l5_19_3 cover_l5_19_4))) (gridRight (gridRight cover_l5_19_5 cover_l5_19_6) (gridRight cover_l5_19_7 (gridRight cover_l5_19_8 cover_l5_19_9))))

private theorem cover_l5_20_0 : grid allKeysTree l5Blocks_ks20 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_20_1 : grid allKeysTree l5Blocks_ks20 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_20_2 : grid allKeysTree l5Blocks_ks20 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_20_3 : grid allKeysTree l5Blocks_ks20 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_20_4 : grid allKeysTree l5Blocks_ks20 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_20_5 : grid allKeysTree l5Blocks_ks20 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_20_6 : grid allKeysTree l5Blocks_ks20 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_20_7 : grid allKeysTree l5Blocks_ks20 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_20_8 : grid allKeysTree l5Blocks_ks20 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_20_9 : grid allKeysTree l5Blocks_ks20 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_20 : grid allKeysTree l5Blocks_ks20 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_20_0 cover_l5_20_1) (gridRight cover_l5_20_2 (gridRight cover_l5_20_3 cover_l5_20_4))) (gridRight (gridRight cover_l5_20_5 cover_l5_20_6) (gridRight cover_l5_20_7 (gridRight cover_l5_20_8 cover_l5_20_9))))

private theorem cover_l5_21_0 : grid allKeysTree l5Blocks_ks21 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_21_1 : grid allKeysTree l5Blocks_ks21 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_21_2 : grid allKeysTree l5Blocks_ks21 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_21_3 : grid allKeysTree l5Blocks_ks21 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_21_4 : grid allKeysTree l5Blocks_ks21 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_21_5 : grid allKeysTree l5Blocks_ks21 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_21_6 : grid allKeysTree l5Blocks_ks21 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_21_7 : grid allKeysTree l5Blocks_ks21 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_21_8 : grid allKeysTree l5Blocks_ks21 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_21_9 : grid allKeysTree l5Blocks_ks21 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_21 : grid allKeysTree l5Blocks_ks21 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_21_0 cover_l5_21_1) (gridRight cover_l5_21_2 (gridRight cover_l5_21_3 cover_l5_21_4))) (gridRight (gridRight cover_l5_21_5 cover_l5_21_6) (gridRight cover_l5_21_7 (gridRight cover_l5_21_8 cover_l5_21_9))))

private theorem cover_l5_22_0 : grid allKeysTree l5Blocks_ks22 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_22_1 : grid allKeysTree l5Blocks_ks22 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_22_2 : grid allKeysTree l5Blocks_ks22 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_22_3 : grid allKeysTree l5Blocks_ks22 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_22_4 : grid allKeysTree l5Blocks_ks22 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_22_5 : grid allKeysTree l5Blocks_ks22 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_22_6 : grid allKeysTree l5Blocks_ks22 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_22_7 : grid allKeysTree l5Blocks_ks22 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_22_8 : grid allKeysTree l5Blocks_ks22 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_22_9 : grid allKeysTree l5Blocks_ks22 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_22 : grid allKeysTree l5Blocks_ks22 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_22_0 cover_l5_22_1) (gridRight cover_l5_22_2 (gridRight cover_l5_22_3 cover_l5_22_4))) (gridRight (gridRight cover_l5_22_5 cover_l5_22_6) (gridRight cover_l5_22_7 (gridRight cover_l5_22_8 cover_l5_22_9))))

private theorem cover_l5_23_0 : grid allKeysTree l5Blocks_ks23 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_23_1 : grid allKeysTree l5Blocks_ks23 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_23_2 : grid allKeysTree l5Blocks_ks23 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_23_3 : grid allKeysTree l5Blocks_ks23 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_23_4 : grid allKeysTree l5Blocks_ks23 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_23_5 : grid allKeysTree l5Blocks_ks23 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_23_6 : grid allKeysTree l5Blocks_ks23 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_23_7 : grid allKeysTree l5Blocks_ks23 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_23_8 : grid allKeysTree l5Blocks_ks23 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_23_9 : grid allKeysTree l5Blocks_ks23 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_23 : grid allKeysTree l5Blocks_ks23 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_23_0 cover_l5_23_1) (gridRight cover_l5_23_2 (gridRight cover_l5_23_3 cover_l5_23_4))) (gridRight (gridRight cover_l5_23_5 cover_l5_23_6) (gridRight cover_l5_23_7 (gridRight cover_l5_23_8 cover_l5_23_9))))

private theorem cover_l5_24_0 : grid allKeysTree l5Blocks_ks24 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_24_1 : grid allKeysTree l5Blocks_ks24 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_24_2 : grid allKeysTree l5Blocks_ks24 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_24_3 : grid allKeysTree l5Blocks_ks24 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_24_4 : grid allKeysTree l5Blocks_ks24 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_24_5 : grid allKeysTree l5Blocks_ks24 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_24_6 : grid allKeysTree l5Blocks_ks24 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_24_7 : grid allKeysTree l5Blocks_ks24 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_24_8 : grid allKeysTree l5Blocks_ks24 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_24_9 : grid allKeysTree l5Blocks_ks24 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_24 : grid allKeysTree l5Blocks_ks24 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_24_0 cover_l5_24_1) (gridRight cover_l5_24_2 (gridRight cover_l5_24_3 cover_l5_24_4))) (gridRight (gridRight cover_l5_24_5 cover_l5_24_6) (gridRight cover_l5_24_7 (gridRight cover_l5_24_8 cover_l5_24_9))))

private theorem cover_l5_25_0 : grid allKeysTree l5Blocks_ks25 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_25_1 : grid allKeysTree l5Blocks_ks25 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_25_2 : grid allKeysTree l5Blocks_ks25 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_25_3 : grid allKeysTree l5Blocks_ks25 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_25_4 : grid allKeysTree l5Blocks_ks25 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_25_5 : grid allKeysTree l5Blocks_ks25 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_25_6 : grid allKeysTree l5Blocks_ks25 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_25_7 : grid allKeysTree l5Blocks_ks25 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_25_8 : grid allKeysTree l5Blocks_ks25 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_25_9 : grid allKeysTree l5Blocks_ks25 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_25 : grid allKeysTree l5Blocks_ks25 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_25_0 cover_l5_25_1) (gridRight cover_l5_25_2 (gridRight cover_l5_25_3 cover_l5_25_4))) (gridRight (gridRight cover_l5_25_5 cover_l5_25_6) (gridRight cover_l5_25_7 (gridRight cover_l5_25_8 cover_l5_25_9))))

private theorem cover_l5_26_0 : grid allKeysTree l5Blocks_ks26 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_26_1 : grid allKeysTree l5Blocks_ks26 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_26_2 : grid allKeysTree l5Blocks_ks26 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_26_3 : grid allKeysTree l5Blocks_ks26 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_26_4 : grid allKeysTree l5Blocks_ks26 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_26_5 : grid allKeysTree l5Blocks_ks26 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_26_6 : grid allKeysTree l5Blocks_ks26 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_26_7 : grid allKeysTree l5Blocks_ks26 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_26_8 : grid allKeysTree l5Blocks_ks26 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_26_9 : grid allKeysTree l5Blocks_ks26 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_26 : grid allKeysTree l5Blocks_ks26 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_26_0 cover_l5_26_1) (gridRight cover_l5_26_2 (gridRight cover_l5_26_3 cover_l5_26_4))) (gridRight (gridRight cover_l5_26_5 cover_l5_26_6) (gridRight cover_l5_26_7 (gridRight cover_l5_26_8 cover_l5_26_9))))

private theorem cover_l5_27_0 : grid allKeysTree l5Blocks_ks27 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_27_1 : grid allKeysTree l5Blocks_ks27 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_27_2 : grid allKeysTree l5Blocks_ks27 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_27_3 : grid allKeysTree l5Blocks_ks27 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_27_4 : grid allKeysTree l5Blocks_ks27 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_27_5 : grid allKeysTree l5Blocks_ks27 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_27_6 : grid allKeysTree l5Blocks_ks27 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_27_7 : grid allKeysTree l5Blocks_ks27 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_27_8 : grid allKeysTree l5Blocks_ks27 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_27_9 : grid allKeysTree l5Blocks_ks27 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_27 : grid allKeysTree l5Blocks_ks27 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_27_0 cover_l5_27_1) (gridRight cover_l5_27_2 (gridRight cover_l5_27_3 cover_l5_27_4))) (gridRight (gridRight cover_l5_27_5 cover_l5_27_6) (gridRight cover_l5_27_7 (gridRight cover_l5_27_8 cover_l5_27_9))))

private theorem cover_l5_28_0 : grid allKeysTree l5Blocks_ks28 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_28_1 : grid allKeysTree l5Blocks_ks28 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_28_2 : grid allKeysTree l5Blocks_ks28 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_28_3 : grid allKeysTree l5Blocks_ks28 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_28_4 : grid allKeysTree l5Blocks_ks28 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_28_5 : grid allKeysTree l5Blocks_ks28 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_28_6 : grid allKeysTree l5Blocks_ks28 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_28_7 : grid allKeysTree l5Blocks_ks28 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_28_8 : grid allKeysTree l5Blocks_ks28 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_28_9 : grid allKeysTree l5Blocks_ks28 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_28 : grid allKeysTree l5Blocks_ks28 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_28_0 cover_l5_28_1) (gridRight cover_l5_28_2 (gridRight cover_l5_28_3 cover_l5_28_4))) (gridRight (gridRight cover_l5_28_5 cover_l5_28_6) (gridRight cover_l5_28_7 (gridRight cover_l5_28_8 cover_l5_28_9))))

private theorem cover_l5_29_0 : grid allKeysTree l5Blocks_ks29 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_29_1 : grid allKeysTree l5Blocks_ks29 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_29_2 : grid allKeysTree l5Blocks_ks29 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_29_3 : grid allKeysTree l5Blocks_ks29 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_29_4 : grid allKeysTree l5Blocks_ks29 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_29_5 : grid allKeysTree l5Blocks_ks29 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_29_6 : grid allKeysTree l5Blocks_ks29 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_29_7 : grid allKeysTree l5Blocks_ks29 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_29_8 : grid allKeysTree l5Blocks_ks29 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_29_9 : grid allKeysTree l5Blocks_ks29 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_29 : grid allKeysTree l5Blocks_ks29 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_29_0 cover_l5_29_1) (gridRight cover_l5_29_2 (gridRight cover_l5_29_3 cover_l5_29_4))) (gridRight (gridRight cover_l5_29_5 cover_l5_29_6) (gridRight cover_l5_29_7 (gridRight cover_l5_29_8 cover_l5_29_9))))

private theorem cover_l5_30_0 : grid allKeysTree l5Blocks_ks30 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_30_1 : grid allKeysTree l5Blocks_ks30 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_30_2 : grid allKeysTree l5Blocks_ks30 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_30_3 : grid allKeysTree l5Blocks_ks30 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_30_4 : grid allKeysTree l5Blocks_ks30 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_30_5 : grid allKeysTree l5Blocks_ks30 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_30_6 : grid allKeysTree l5Blocks_ks30 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_30_7 : grid allKeysTree l5Blocks_ks30 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_30_8 : grid allKeysTree l5Blocks_ks30 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_30_9 : grid allKeysTree l5Blocks_ks30 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_30 : grid allKeysTree l5Blocks_ks30 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_30_0 cover_l5_30_1) (gridRight cover_l5_30_2 (gridRight cover_l5_30_3 cover_l5_30_4))) (gridRight (gridRight cover_l5_30_5 cover_l5_30_6) (gridRight cover_l5_30_7 (gridRight cover_l5_30_8 cover_l5_30_9))))

private theorem cover_l5_31_0 : grid allKeysTree l5Blocks_ks31 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_31_1 : grid allKeysTree l5Blocks_ks31 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_31_2 : grid allKeysTree l5Blocks_ks31 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_31_3 : grid allKeysTree l5Blocks_ks31 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_31_4 : grid allKeysTree l5Blocks_ks31 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_31_5 : grid allKeysTree l5Blocks_ks31 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_31_6 : grid allKeysTree l5Blocks_ks31 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_31_7 : grid allKeysTree l5Blocks_ks31 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_31_8 : grid allKeysTree l5Blocks_ks31 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_31_9 : grid allKeysTree l5Blocks_ks31 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_31 : grid allKeysTree l5Blocks_ks31 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_31_0 cover_l5_31_1) (gridRight cover_l5_31_2 (gridRight cover_l5_31_3 cover_l5_31_4))) (gridRight (gridRight cover_l5_31_5 cover_l5_31_6) (gridRight cover_l5_31_7 (gridRight cover_l5_31_8 cover_l5_31_9))))

private theorem cover_l5_32_0 : grid allKeysTree l5Blocks_ks32 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_32_1 : grid allKeysTree l5Blocks_ks32 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_32_2 : grid allKeysTree l5Blocks_ks32 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_32_3 : grid allKeysTree l5Blocks_ks32 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_32_4 : grid allKeysTree l5Blocks_ks32 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_32_5 : grid allKeysTree l5Blocks_ks32 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_32_6 : grid allKeysTree l5Blocks_ks32 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_32_7 : grid allKeysTree l5Blocks_ks32 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_32_8 : grid allKeysTree l5Blocks_ks32 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_32_9 : grid allKeysTree l5Blocks_ks32 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_32 : grid allKeysTree l5Blocks_ks32 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_32_0 cover_l5_32_1) (gridRight cover_l5_32_2 (gridRight cover_l5_32_3 cover_l5_32_4))) (gridRight (gridRight cover_l5_32_5 cover_l5_32_6) (gridRight cover_l5_32_7 (gridRight cover_l5_32_8 cover_l5_32_9))))

private theorem cover_l5_33_0 : grid allKeysTree l5Blocks_ks33 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_33_1 : grid allKeysTree l5Blocks_ks33 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_33_2 : grid allKeysTree l5Blocks_ks33 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_33_3 : grid allKeysTree l5Blocks_ks33 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_33_4 : grid allKeysTree l5Blocks_ks33 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_33_5 : grid allKeysTree l5Blocks_ks33 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_33_6 : grid allKeysTree l5Blocks_ks33 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_33_7 : grid allKeysTree l5Blocks_ks33 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_33_8 : grid allKeysTree l5Blocks_ks33 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_33_9 : grid allKeysTree l5Blocks_ks33 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_33 : grid allKeysTree l5Blocks_ks33 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_33_0 cover_l5_33_1) (gridRight cover_l5_33_2 (gridRight cover_l5_33_3 cover_l5_33_4))) (gridRight (gridRight cover_l5_33_5 cover_l5_33_6) (gridRight cover_l5_33_7 (gridRight cover_l5_33_8 cover_l5_33_9))))

private theorem cover_l5_34_0 : grid allKeysTree l5Blocks_ks34 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_34_1 : grid allKeysTree l5Blocks_ks34 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_34_2 : grid allKeysTree l5Blocks_ks34 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_34_3 : grid allKeysTree l5Blocks_ks34 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_34_4 : grid allKeysTree l5Blocks_ks34 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_34_5 : grid allKeysTree l5Blocks_ks34 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_34_6 : grid allKeysTree l5Blocks_ks34 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_34_7 : grid allKeysTree l5Blocks_ks34 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_34_8 : grid allKeysTree l5Blocks_ks34 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_34_9 : grid allKeysTree l5Blocks_ks34 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_34 : grid allKeysTree l5Blocks_ks34 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_34_0 cover_l5_34_1) (gridRight cover_l5_34_2 (gridRight cover_l5_34_3 cover_l5_34_4))) (gridRight (gridRight cover_l5_34_5 cover_l5_34_6) (gridRight cover_l5_34_7 (gridRight cover_l5_34_8 cover_l5_34_9))))

private theorem cover_l5_35_0 : grid allKeysTree l5Blocks_ks35 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_35_1 : grid allKeysTree l5Blocks_ks35 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_35_2 : grid allKeysTree l5Blocks_ks35 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_35_3 : grid allKeysTree l5Blocks_ks35 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_35_4 : grid allKeysTree l5Blocks_ks35 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_35_5 : grid allKeysTree l5Blocks_ks35 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_35_6 : grid allKeysTree l5Blocks_ks35 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_35_7 : grid allKeysTree l5Blocks_ks35 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_35_8 : grid allKeysTree l5Blocks_ks35 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_35_9 : grid allKeysTree l5Blocks_ks35 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_35 : grid allKeysTree l5Blocks_ks35 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_35_0 cover_l5_35_1) (gridRight cover_l5_35_2 (gridRight cover_l5_35_3 cover_l5_35_4))) (gridRight (gridRight cover_l5_35_5 cover_l5_35_6) (gridRight cover_l5_35_7 (gridRight cover_l5_35_8 cover_l5_35_9))))

private theorem cover_l5_36_0 : grid allKeysTree l5Blocks_ks36 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_36_1 : grid allKeysTree l5Blocks_ks36 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_36_2 : grid allKeysTree l5Blocks_ks36 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_36_3 : grid allKeysTree l5Blocks_ks36 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_36_4 : grid allKeysTree l5Blocks_ks36 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_36_5 : grid allKeysTree l5Blocks_ks36 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_36_6 : grid allKeysTree l5Blocks_ks36 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_36_7 : grid allKeysTree l5Blocks_ks36 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_36_8 : grid allKeysTree l5Blocks_ks36 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_36_9 : grid allKeysTree l5Blocks_ks36 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_36 : grid allKeysTree l5Blocks_ks36 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_36_0 cover_l5_36_1) (gridRight cover_l5_36_2 (gridRight cover_l5_36_3 cover_l5_36_4))) (gridRight (gridRight cover_l5_36_5 cover_l5_36_6) (gridRight cover_l5_36_7 (gridRight cover_l5_36_8 cover_l5_36_9))))

private theorem cover_l5_37_0 : grid allKeysTree l5Blocks_ks37 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_37_1 : grid allKeysTree l5Blocks_ks37 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_37_2 : grid allKeysTree l5Blocks_ks37 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_37_3 : grid allKeysTree l5Blocks_ks37 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_37_4 : grid allKeysTree l5Blocks_ks37 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_37_5 : grid allKeysTree l5Blocks_ks37 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_37_6 : grid allKeysTree l5Blocks_ks37 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_37_7 : grid allKeysTree l5Blocks_ks37 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_37_8 : grid allKeysTree l5Blocks_ks37 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_37_9 : grid allKeysTree l5Blocks_ks37 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_37 : grid allKeysTree l5Blocks_ks37 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_37_0 cover_l5_37_1) (gridRight cover_l5_37_2 (gridRight cover_l5_37_3 cover_l5_37_4))) (gridRight (gridRight cover_l5_37_5 cover_l5_37_6) (gridRight cover_l5_37_7 (gridRight cover_l5_37_8 cover_l5_37_9))))

private theorem cover_l5_38_0 : grid allKeysTree l5Blocks_ks38 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_38_1 : grid allKeysTree l5Blocks_ks38 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_38_2 : grid allKeysTree l5Blocks_ks38 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_38_3 : grid allKeysTree l5Blocks_ks38 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_38_4 : grid allKeysTree l5Blocks_ks38 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_38_5 : grid allKeysTree l5Blocks_ks38 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_38_6 : grid allKeysTree l5Blocks_ks38 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_38_7 : grid allKeysTree l5Blocks_ks38 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_38_8 : grid allKeysTree l5Blocks_ks38 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_38_9 : grid allKeysTree l5Blocks_ks38 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_38 : grid allKeysTree l5Blocks_ks38 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_38_0 cover_l5_38_1) (gridRight cover_l5_38_2 (gridRight cover_l5_38_3 cover_l5_38_4))) (gridRight (gridRight cover_l5_38_5 cover_l5_38_6) (gridRight cover_l5_38_7 (gridRight cover_l5_38_8 cover_l5_38_9))))

private theorem cover_l5_39_0 : grid allKeysTree l5Blocks_ks39 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_39_1 : grid allKeysTree l5Blocks_ks39 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_39_2 : grid allKeysTree l5Blocks_ks39 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_39_3 : grid allKeysTree l5Blocks_ks39 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_39_4 : grid allKeysTree l5Blocks_ks39 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_39_5 : grid allKeysTree l5Blocks_ks39 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_39_6 : grid allKeysTree l5Blocks_ks39 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_39_7 : grid allKeysTree l5Blocks_ks39 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_39_8 : grid allKeysTree l5Blocks_ks39 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_39_9 : grid allKeysTree l5Blocks_ks39 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_39 : grid allKeysTree l5Blocks_ks39 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_39_0 cover_l5_39_1) (gridRight cover_l5_39_2 (gridRight cover_l5_39_3 cover_l5_39_4))) (gridRight (gridRight cover_l5_39_5 cover_l5_39_6) (gridRight cover_l5_39_7 (gridRight cover_l5_39_8 cover_l5_39_9))))

private theorem cover_l5_40_0 : grid allKeysTree l5Blocks_ks40 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_40_1 : grid allKeysTree l5Blocks_ks40 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_40_2 : grid allKeysTree l5Blocks_ks40 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_40_3 : grid allKeysTree l5Blocks_ks40 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_40_4 : grid allKeysTree l5Blocks_ks40 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_40_5 : grid allKeysTree l5Blocks_ks40 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_40_6 : grid allKeysTree l5Blocks_ks40 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_40_7 : grid allKeysTree l5Blocks_ks40 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_40_8 : grid allKeysTree l5Blocks_ks40 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_40_9 : grid allKeysTree l5Blocks_ks40 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_40 : grid allKeysTree l5Blocks_ks40 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_40_0 cover_l5_40_1) (gridRight cover_l5_40_2 (gridRight cover_l5_40_3 cover_l5_40_4))) (gridRight (gridRight cover_l5_40_5 cover_l5_40_6) (gridRight cover_l5_40_7 (gridRight cover_l5_40_8 cover_l5_40_9))))

private theorem cover_l5_41_0 : grid allKeysTree l5Blocks_ks41 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_41_1 : grid allKeysTree l5Blocks_ks41 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_41_2 : grid allKeysTree l5Blocks_ks41 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_41_3 : grid allKeysTree l5Blocks_ks41 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_41_4 : grid allKeysTree l5Blocks_ks41 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_41_5 : grid allKeysTree l5Blocks_ks41 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_41_6 : grid allKeysTree l5Blocks_ks41 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_41_7 : grid allKeysTree l5Blocks_ks41 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_41_8 : grid allKeysTree l5Blocks_ks41 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_41_9 : grid allKeysTree l5Blocks_ks41 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_41 : grid allKeysTree l5Blocks_ks41 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_41_0 cover_l5_41_1) (gridRight cover_l5_41_2 (gridRight cover_l5_41_3 cover_l5_41_4))) (gridRight (gridRight cover_l5_41_5 cover_l5_41_6) (gridRight cover_l5_41_7 (gridRight cover_l5_41_8 cover_l5_41_9))))

private theorem cover_l5_42_0 : grid allKeysTree l5Blocks_ks42 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_42_1 : grid allKeysTree l5Blocks_ks42 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_42_2 : grid allKeysTree l5Blocks_ks42 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_42_3 : grid allKeysTree l5Blocks_ks42 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_42_4 : grid allKeysTree l5Blocks_ks42 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_42_5 : grid allKeysTree l5Blocks_ks42 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_42_6 : grid allKeysTree l5Blocks_ks42 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_42_7 : grid allKeysTree l5Blocks_ks42 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_42_8 : grid allKeysTree l5Blocks_ks42 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_42_9 : grid allKeysTree l5Blocks_ks42 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_42 : grid allKeysTree l5Blocks_ks42 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_42_0 cover_l5_42_1) (gridRight cover_l5_42_2 (gridRight cover_l5_42_3 cover_l5_42_4))) (gridRight (gridRight cover_l5_42_5 cover_l5_42_6) (gridRight cover_l5_42_7 (gridRight cover_l5_42_8 cover_l5_42_9))))

private theorem cover_l5_43_0 : grid allKeysTree l5Blocks_ks43 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_43_1 : grid allKeysTree l5Blocks_ks43 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_43_2 : grid allKeysTree l5Blocks_ks43 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_43_3 : grid allKeysTree l5Blocks_ks43 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_43_4 : grid allKeysTree l5Blocks_ks43 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_43_5 : grid allKeysTree l5Blocks_ks43 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_43_6 : grid allKeysTree l5Blocks_ks43 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_43_7 : grid allKeysTree l5Blocks_ks43 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_43_8 : grid allKeysTree l5Blocks_ks43 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_43_9 : grid allKeysTree l5Blocks_ks43 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_43 : grid allKeysTree l5Blocks_ks43 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_43_0 cover_l5_43_1) (gridRight cover_l5_43_2 (gridRight cover_l5_43_3 cover_l5_43_4))) (gridRight (gridRight cover_l5_43_5 cover_l5_43_6) (gridRight cover_l5_43_7 (gridRight cover_l5_43_8 cover_l5_43_9))))

private theorem cover_l5_44_0 : grid allKeysTree l5Blocks_ks44 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_44_1 : grid allKeysTree l5Blocks_ks44 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_44_2 : grid allKeysTree l5Blocks_ks44 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_44_3 : grid allKeysTree l5Blocks_ks44 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_44_4 : grid allKeysTree l5Blocks_ks44 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_44_5 : grid allKeysTree l5Blocks_ks44 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_44_6 : grid allKeysTree l5Blocks_ks44 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_44_7 : grid allKeysTree l5Blocks_ks44 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_44_8 : grid allKeysTree l5Blocks_ks44 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_44_9 : grid allKeysTree l5Blocks_ks44 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_44 : grid allKeysTree l5Blocks_ks44 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_44_0 cover_l5_44_1) (gridRight cover_l5_44_2 (gridRight cover_l5_44_3 cover_l5_44_4))) (gridRight (gridRight cover_l5_44_5 cover_l5_44_6) (gridRight cover_l5_44_7 (gridRight cover_l5_44_8 cover_l5_44_9))))

private theorem cover_l5_45_0 : grid allKeysTree l5Blocks_ks45 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_45_1 : grid allKeysTree l5Blocks_ks45 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_45_2 : grid allKeysTree l5Blocks_ks45 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_45_3 : grid allKeysTree l5Blocks_ks45 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_45_4 : grid allKeysTree l5Blocks_ks45 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_45_5 : grid allKeysTree l5Blocks_ks45 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_45_6 : grid allKeysTree l5Blocks_ks45 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_45_7 : grid allKeysTree l5Blocks_ks45 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_45_8 : grid allKeysTree l5Blocks_ks45 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_45_9 : grid allKeysTree l5Blocks_ks45 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_45 : grid allKeysTree l5Blocks_ks45 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_45_0 cover_l5_45_1) (gridRight cover_l5_45_2 (gridRight cover_l5_45_3 cover_l5_45_4))) (gridRight (gridRight cover_l5_45_5 cover_l5_45_6) (gridRight cover_l5_45_7 (gridRight cover_l5_45_8 cover_l5_45_9))))

private theorem cover_l5_46_0 : grid allKeysTree l5Blocks_ks46 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_46_1 : grid allKeysTree l5Blocks_ks46 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_46_2 : grid allKeysTree l5Blocks_ks46 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_46_3 : grid allKeysTree l5Blocks_ks46 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_46_4 : grid allKeysTree l5Blocks_ks46 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_46_5 : grid allKeysTree l5Blocks_ks46 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_46_6 : grid allKeysTree l5Blocks_ks46 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_46_7 : grid allKeysTree l5Blocks_ks46 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_46_8 : grid allKeysTree l5Blocks_ks46 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_46_9 : grid allKeysTree l5Blocks_ks46 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_46 : grid allKeysTree l5Blocks_ks46 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_46_0 cover_l5_46_1) (gridRight cover_l5_46_2 (gridRight cover_l5_46_3 cover_l5_46_4))) (gridRight (gridRight cover_l5_46_5 cover_l5_46_6) (gridRight cover_l5_46_7 (gridRight cover_l5_46_8 cover_l5_46_9))))

private theorem cover_l5_47_0 : grid allKeysTree l5Blocks_ks47 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_47_1 : grid allKeysTree l5Blocks_ks47 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_47_2 : grid allKeysTree l5Blocks_ks47 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_47_3 : grid allKeysTree l5Blocks_ks47 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_47_4 : grid allKeysTree l5Blocks_ks47 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_47_5 : grid allKeysTree l5Blocks_ks47 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_47_6 : grid allKeysTree l5Blocks_ks47 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_47_7 : grid allKeysTree l5Blocks_ks47 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_47_8 : grid allKeysTree l5Blocks_ks47 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_47_9 : grid allKeysTree l5Blocks_ks47 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_47 : grid allKeysTree l5Blocks_ks47 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_47_0 cover_l5_47_1) (gridRight cover_l5_47_2 (gridRight cover_l5_47_3 cover_l5_47_4))) (gridRight (gridRight cover_l5_47_5 cover_l5_47_6) (gridRight cover_l5_47_7 (gridRight cover_l5_47_8 cover_l5_47_9))))

private theorem cover_l5_48_0 : grid allKeysTree l5Blocks_ks48 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_48_1 : grid allKeysTree l5Blocks_ks48 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_48_2 : grid allKeysTree l5Blocks_ks48 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_48_3 : grid allKeysTree l5Blocks_ks48 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_48_4 : grid allKeysTree l5Blocks_ks48 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_48_5 : grid allKeysTree l5Blocks_ks48 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_48_6 : grid allKeysTree l5Blocks_ks48 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_48_7 : grid allKeysTree l5Blocks_ks48 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_48_8 : grid allKeysTree l5Blocks_ks48 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_48_9 : grid allKeysTree l5Blocks_ks48 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_48 : grid allKeysTree l5Blocks_ks48 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_48_0 cover_l5_48_1) (gridRight cover_l5_48_2 (gridRight cover_l5_48_3 cover_l5_48_4))) (gridRight (gridRight cover_l5_48_5 cover_l5_48_6) (gridRight cover_l5_48_7 (gridRight cover_l5_48_8 cover_l5_48_9))))

private theorem cover_l5_49_0 : grid allKeysTree l5Blocks_ks49 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_49_1 : grid allKeysTree l5Blocks_ks49 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_49_2 : grid allKeysTree l5Blocks_ks49 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_49_3 : grid allKeysTree l5Blocks_ks49 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_49_4 : grid allKeysTree l5Blocks_ks49 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_49_5 : grid allKeysTree l5Blocks_ks49 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_49_6 : grid allKeysTree l5Blocks_ks49 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_49_7 : grid allKeysTree l5Blocks_ks49 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_49_8 : grid allKeysTree l5Blocks_ks49 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_49_9 : grid allKeysTree l5Blocks_ks49 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_49 : grid allKeysTree l5Blocks_ks49 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_49_0 cover_l5_49_1) (gridRight cover_l5_49_2 (gridRight cover_l5_49_3 cover_l5_49_4))) (gridRight (gridRight cover_l5_49_5 cover_l5_49_6) (gridRight cover_l5_49_7 (gridRight cover_l5_49_8 cover_l5_49_9))))

private theorem cover_l5_50_0 : grid allKeysTree l5Blocks_ks50 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_50_1 : grid allKeysTree l5Blocks_ks50 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_50_2 : grid allKeysTree l5Blocks_ks50 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_50_3 : grid allKeysTree l5Blocks_ks50 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_50_4 : grid allKeysTree l5Blocks_ks50 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_50_5 : grid allKeysTree l5Blocks_ks50 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_50_6 : grid allKeysTree l5Blocks_ks50 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_50_7 : grid allKeysTree l5Blocks_ks50 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_50_8 : grid allKeysTree l5Blocks_ks50 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_50_9 : grid allKeysTree l5Blocks_ks50 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_50 : grid allKeysTree l5Blocks_ks50 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_50_0 cover_l5_50_1) (gridRight cover_l5_50_2 (gridRight cover_l5_50_3 cover_l5_50_4))) (gridRight (gridRight cover_l5_50_5 cover_l5_50_6) (gridRight cover_l5_50_7 (gridRight cover_l5_50_8 cover_l5_50_9))))

private theorem cover_l5_51_0 : grid allKeysTree l5Blocks_ks51 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_51_1 : grid allKeysTree l5Blocks_ks51 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_51_2 : grid allKeysTree l5Blocks_ks51 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_51_3 : grid allKeysTree l5Blocks_ks51 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_51_4 : grid allKeysTree l5Blocks_ks51 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_51_5 : grid allKeysTree l5Blocks_ks51 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_51_6 : grid allKeysTree l5Blocks_ks51 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_51_7 : grid allKeysTree l5Blocks_ks51 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_51_8 : grid allKeysTree l5Blocks_ks51 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_51_9 : grid allKeysTree l5Blocks_ks51 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_51 : grid allKeysTree l5Blocks_ks51 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_51_0 cover_l5_51_1) (gridRight cover_l5_51_2 (gridRight cover_l5_51_3 cover_l5_51_4))) (gridRight (gridRight cover_l5_51_5 cover_l5_51_6) (gridRight cover_l5_51_7 (gridRight cover_l5_51_8 cover_l5_51_9))))

private theorem cover_l5_52_0 : grid allKeysTree l5Blocks_ks52 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_52_1 : grid allKeysTree l5Blocks_ks52 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_52_2 : grid allKeysTree l5Blocks_ks52 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_52_3 : grid allKeysTree l5Blocks_ks52 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_52_4 : grid allKeysTree l5Blocks_ks52 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_52_5 : grid allKeysTree l5Blocks_ks52 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_52_6 : grid allKeysTree l5Blocks_ks52 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_52_7 : grid allKeysTree l5Blocks_ks52 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_52_8 : grid allKeysTree l5Blocks_ks52 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_52_9 : grid allKeysTree l5Blocks_ks52 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_52 : grid allKeysTree l5Blocks_ks52 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_52_0 cover_l5_52_1) (gridRight cover_l5_52_2 (gridRight cover_l5_52_3 cover_l5_52_4))) (gridRight (gridRight cover_l5_52_5 cover_l5_52_6) (gridRight cover_l5_52_7 (gridRight cover_l5_52_8 cover_l5_52_9))))

private theorem cover_l5_53_0 : grid allKeysTree l5Blocks_ks53 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_53_1 : grid allKeysTree l5Blocks_ks53 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_53_2 : grid allKeysTree l5Blocks_ks53 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_53_3 : grid allKeysTree l5Blocks_ks53 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_53_4 : grid allKeysTree l5Blocks_ks53 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_53_5 : grid allKeysTree l5Blocks_ks53 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_53_6 : grid allKeysTree l5Blocks_ks53 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_53_7 : grid allKeysTree l5Blocks_ks53 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_53_8 : grid allKeysTree l5Blocks_ks53 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_53_9 : grid allKeysTree l5Blocks_ks53 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_53 : grid allKeysTree l5Blocks_ks53 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_53_0 cover_l5_53_1) (gridRight cover_l5_53_2 (gridRight cover_l5_53_3 cover_l5_53_4))) (gridRight (gridRight cover_l5_53_5 cover_l5_53_6) (gridRight cover_l5_53_7 (gridRight cover_l5_53_8 cover_l5_53_9))))

private theorem cover_l5_54_0 : grid allKeysTree l5Blocks_ks54 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_54_1 : grid allKeysTree l5Blocks_ks54 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_54_2 : grid allKeysTree l5Blocks_ks54 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_54_3 : grid allKeysTree l5Blocks_ks54 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_54_4 : grid allKeysTree l5Blocks_ks54 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_54_5 : grid allKeysTree l5Blocks_ks54 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_54_6 : grid allKeysTree l5Blocks_ks54 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_54_7 : grid allKeysTree l5Blocks_ks54 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_54_8 : grid allKeysTree l5Blocks_ks54 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_54_9 : grid allKeysTree l5Blocks_ks54 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_54 : grid allKeysTree l5Blocks_ks54 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_54_0 cover_l5_54_1) (gridRight cover_l5_54_2 (gridRight cover_l5_54_3 cover_l5_54_4))) (gridRight (gridRight cover_l5_54_5 cover_l5_54_6) (gridRight cover_l5_54_7 (gridRight cover_l5_54_8 cover_l5_54_9))))

private theorem cover_l5_55_0 : grid allKeysTree l5Blocks_ks55 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_55_1 : grid allKeysTree l5Blocks_ks55 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_55_2 : grid allKeysTree l5Blocks_ks55 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_55_3 : grid allKeysTree l5Blocks_ks55 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_55_4 : grid allKeysTree l5Blocks_ks55 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_55_5 : grid allKeysTree l5Blocks_ks55 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_55_6 : grid allKeysTree l5Blocks_ks55 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_55_7 : grid allKeysTree l5Blocks_ks55 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_55_8 : grid allKeysTree l5Blocks_ks55 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_55_9 : grid allKeysTree l5Blocks_ks55 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_55 : grid allKeysTree l5Blocks_ks55 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_55_0 cover_l5_55_1) (gridRight cover_l5_55_2 (gridRight cover_l5_55_3 cover_l5_55_4))) (gridRight (gridRight cover_l5_55_5 cover_l5_55_6) (gridRight cover_l5_55_7 (gridRight cover_l5_55_8 cover_l5_55_9))))

private theorem cover_l5_56_0 : grid allKeysTree l5Blocks_ks56 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_56_1 : grid allKeysTree l5Blocks_ks56 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_56_2 : grid allKeysTree l5Blocks_ks56 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_56_3 : grid allKeysTree l5Blocks_ks56 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_56_4 : grid allKeysTree l5Blocks_ks56 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_56_5 : grid allKeysTree l5Blocks_ks56 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_56_6 : grid allKeysTree l5Blocks_ks56 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_56_7 : grid allKeysTree l5Blocks_ks56 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_56_8 : grid allKeysTree l5Blocks_ks56 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_56_9 : grid allKeysTree l5Blocks_ks56 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_56 : grid allKeysTree l5Blocks_ks56 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_56_0 cover_l5_56_1) (gridRight cover_l5_56_2 (gridRight cover_l5_56_3 cover_l5_56_4))) (gridRight (gridRight cover_l5_56_5 cover_l5_56_6) (gridRight cover_l5_56_7 (gridRight cover_l5_56_8 cover_l5_56_9))))

private theorem cover_l5_57_0 : grid allKeysTree l5Blocks_ks57 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_57_1 : grid allKeysTree l5Blocks_ks57 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_57_2 : grid allKeysTree l5Blocks_ks57 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_57_3 : grid allKeysTree l5Blocks_ks57 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_57_4 : grid allKeysTree l5Blocks_ks57 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_57_5 : grid allKeysTree l5Blocks_ks57 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_57_6 : grid allKeysTree l5Blocks_ks57 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_57_7 : grid allKeysTree l5Blocks_ks57 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_57_8 : grid allKeysTree l5Blocks_ks57 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_57_9 : grid allKeysTree l5Blocks_ks57 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_57 : grid allKeysTree l5Blocks_ks57 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_57_0 cover_l5_57_1) (gridRight cover_l5_57_2 (gridRight cover_l5_57_3 cover_l5_57_4))) (gridRight (gridRight cover_l5_57_5 cover_l5_57_6) (gridRight cover_l5_57_7 (gridRight cover_l5_57_8 cover_l5_57_9))))

private theorem cover_l5_58_0 : grid allKeysTree l5Blocks_ks58 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_58_1 : grid allKeysTree l5Blocks_ks58 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_58_2 : grid allKeysTree l5Blocks_ks58 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_58_3 : grid allKeysTree l5Blocks_ks58 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_58_4 : grid allKeysTree l5Blocks_ks58 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_58_5 : grid allKeysTree l5Blocks_ks58 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_58_6 : grid allKeysTree l5Blocks_ks58 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_58_7 : grid allKeysTree l5Blocks_ks58 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_58_8 : grid allKeysTree l5Blocks_ks58 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_58_9 : grid allKeysTree l5Blocks_ks58 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_58 : grid allKeysTree l5Blocks_ks58 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_58_0 cover_l5_58_1) (gridRight cover_l5_58_2 (gridRight cover_l5_58_3 cover_l5_58_4))) (gridRight (gridRight cover_l5_58_5 cover_l5_58_6) (gridRight cover_l5_58_7 (gridRight cover_l5_58_8 cover_l5_58_9))))

private theorem cover_l5_59_0 : grid allKeysTree l5Blocks_ks59 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_59_1 : grid allKeysTree l5Blocks_ks59 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_59_2 : grid allKeysTree l5Blocks_ks59 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_59_3 : grid allKeysTree l5Blocks_ks59 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_59_4 : grid allKeysTree l5Blocks_ks59 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_59_5 : grid allKeysTree l5Blocks_ks59 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_59_6 : grid allKeysTree l5Blocks_ks59 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_59_7 : grid allKeysTree l5Blocks_ks59 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_59_8 : grid allKeysTree l5Blocks_ks59 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_59_9 : grid allKeysTree l5Blocks_ks59 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_59 : grid allKeysTree l5Blocks_ks59 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_59_0 cover_l5_59_1) (gridRight cover_l5_59_2 (gridRight cover_l5_59_3 cover_l5_59_4))) (gridRight (gridRight cover_l5_59_5 cover_l5_59_6) (gridRight cover_l5_59_7 (gridRight cover_l5_59_8 cover_l5_59_9))))

private theorem cover_l5_60_0 : grid allKeysTree l5Blocks_ks60 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_60_1 : grid allKeysTree l5Blocks_ks60 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_60_2 : grid allKeysTree l5Blocks_ks60 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_60_3 : grid allKeysTree l5Blocks_ks60 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_60_4 : grid allKeysTree l5Blocks_ks60 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_60_5 : grid allKeysTree l5Blocks_ks60 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_60_6 : grid allKeysTree l5Blocks_ks60 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_60_7 : grid allKeysTree l5Blocks_ks60 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_60_8 : grid allKeysTree l5Blocks_ks60 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_60_9 : grid allKeysTree l5Blocks_ks60 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_60 : grid allKeysTree l5Blocks_ks60 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_60_0 cover_l5_60_1) (gridRight cover_l5_60_2 (gridRight cover_l5_60_3 cover_l5_60_4))) (gridRight (gridRight cover_l5_60_5 cover_l5_60_6) (gridRight cover_l5_60_7 (gridRight cover_l5_60_8 cover_l5_60_9))))

private theorem cover_l5_61_0 : grid allKeysTree l5Blocks_ks61 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_61_1 : grid allKeysTree l5Blocks_ks61 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_61_2 : grid allKeysTree l5Blocks_ks61 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_61_3 : grid allKeysTree l5Blocks_ks61 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_61_4 : grid allKeysTree l5Blocks_ks61 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_61_5 : grid allKeysTree l5Blocks_ks61 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_61_6 : grid allKeysTree l5Blocks_ks61 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_61_7 : grid allKeysTree l5Blocks_ks61 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_61_8 : grid allKeysTree l5Blocks_ks61 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_61_9 : grid allKeysTree l5Blocks_ks61 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_61 : grid allKeysTree l5Blocks_ks61 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_61_0 cover_l5_61_1) (gridRight cover_l5_61_2 (gridRight cover_l5_61_3 cover_l5_61_4))) (gridRight (gridRight cover_l5_61_5 cover_l5_61_6) (gridRight cover_l5_61_7 (gridRight cover_l5_61_8 cover_l5_61_9))))

private theorem cover_l5_62_0 : grid allKeysTree l5Blocks_ks62 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_62_1 : grid allKeysTree l5Blocks_ks62 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_62_2 : grid allKeysTree l5Blocks_ks62 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_62_3 : grid allKeysTree l5Blocks_ks62 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_62_4 : grid allKeysTree l5Blocks_ks62 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_62_5 : grid allKeysTree l5Blocks_ks62 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_62_6 : grid allKeysTree l5Blocks_ks62 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_62_7 : grid allKeysTree l5Blocks_ks62 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_62_8 : grid allKeysTree l5Blocks_ks62 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_62_9 : grid allKeysTree l5Blocks_ks62 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_62 : grid allKeysTree l5Blocks_ks62 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_62_0 cover_l5_62_1) (gridRight cover_l5_62_2 (gridRight cover_l5_62_3 cover_l5_62_4))) (gridRight (gridRight cover_l5_62_5 cover_l5_62_6) (gridRight cover_l5_62_7 (gridRight cover_l5_62_8 cover_l5_62_9))))

private theorem cover_l5_63_0 : grid allKeysTree l5Blocks_ks63 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_63_1 : grid allKeysTree l5Blocks_ks63 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_63_2 : grid allKeysTree l5Blocks_ks63 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_63_3 : grid allKeysTree l5Blocks_ks63 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_63_4 : grid allKeysTree l5Blocks_ks63 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_63_5 : grid allKeysTree l5Blocks_ks63 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_63_6 : grid allKeysTree l5Blocks_ks63 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_63_7 : grid allKeysTree l5Blocks_ks63 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_63_8 : grid allKeysTree l5Blocks_ks63 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_63_9 : grid allKeysTree l5Blocks_ks63 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_63 : grid allKeysTree l5Blocks_ks63 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_63_0 cover_l5_63_1) (gridRight cover_l5_63_2 (gridRight cover_l5_63_3 cover_l5_63_4))) (gridRight (gridRight cover_l5_63_5 cover_l5_63_6) (gridRight cover_l5_63_7 (gridRight cover_l5_63_8 cover_l5_63_9))))

private theorem cover_l5_64_0 : grid allKeysTree l5Blocks_ks64 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_64_1 : grid allKeysTree l5Blocks_ks64 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_64_2 : grid allKeysTree l5Blocks_ks64 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_64_3 : grid allKeysTree l5Blocks_ks64 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_64_4 : grid allKeysTree l5Blocks_ks64 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_64_5 : grid allKeysTree l5Blocks_ks64 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_64_6 : grid allKeysTree l5Blocks_ks64 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_64_7 : grid allKeysTree l5Blocks_ks64 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_64_8 : grid allKeysTree l5Blocks_ks64 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_64_9 : grid allKeysTree l5Blocks_ks64 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_64 : grid allKeysTree l5Blocks_ks64 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_64_0 cover_l5_64_1) (gridRight cover_l5_64_2 (gridRight cover_l5_64_3 cover_l5_64_4))) (gridRight (gridRight cover_l5_64_5 cover_l5_64_6) (gridRight cover_l5_64_7 (gridRight cover_l5_64_8 cover_l5_64_9))))

private theorem cover_l5_65_0 : grid allKeysTree l5Blocks_ks65 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_65_1 : grid allKeysTree l5Blocks_ks65 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_65_2 : grid allKeysTree l5Blocks_ks65 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_65_3 : grid allKeysTree l5Blocks_ks65 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_65_4 : grid allKeysTree l5Blocks_ks65 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_65_5 : grid allKeysTree l5Blocks_ks65 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_65_6 : grid allKeysTree l5Blocks_ks65 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_65_7 : grid allKeysTree l5Blocks_ks65 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_65_8 : grid allKeysTree l5Blocks_ks65 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_65_9 : grid allKeysTree l5Blocks_ks65 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_65 : grid allKeysTree l5Blocks_ks65 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_65_0 cover_l5_65_1) (gridRight cover_l5_65_2 (gridRight cover_l5_65_3 cover_l5_65_4))) (gridRight (gridRight cover_l5_65_5 cover_l5_65_6) (gridRight cover_l5_65_7 (gridRight cover_l5_65_8 cover_l5_65_9))))

private theorem cover_l5_66_0 : grid allKeysTree l5Blocks_ks66 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_66_1 : grid allKeysTree l5Blocks_ks66 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_66_2 : grid allKeysTree l5Blocks_ks66 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_66_3 : grid allKeysTree l5Blocks_ks66 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_66_4 : grid allKeysTree l5Blocks_ks66 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_66_5 : grid allKeysTree l5Blocks_ks66 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_66_6 : grid allKeysTree l5Blocks_ks66 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_66_7 : grid allKeysTree l5Blocks_ks66 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_66_8 : grid allKeysTree l5Blocks_ks66 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_66_9 : grid allKeysTree l5Blocks_ks66 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_66 : grid allKeysTree l5Blocks_ks66 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_66_0 cover_l5_66_1) (gridRight cover_l5_66_2 (gridRight cover_l5_66_3 cover_l5_66_4))) (gridRight (gridRight cover_l5_66_5 cover_l5_66_6) (gridRight cover_l5_66_7 (gridRight cover_l5_66_8 cover_l5_66_9))))

private theorem cover_l5_67_0 : grid allKeysTree l5Blocks_ks67 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_67_1 : grid allKeysTree l5Blocks_ks67 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_67_2 : grid allKeysTree l5Blocks_ks67 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_67_3 : grid allKeysTree l5Blocks_ks67 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_67_4 : grid allKeysTree l5Blocks_ks67 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_67_5 : grid allKeysTree l5Blocks_ks67 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_67_6 : grid allKeysTree l5Blocks_ks67 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_67_7 : grid allKeysTree l5Blocks_ks67 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_67_8 : grid allKeysTree l5Blocks_ks67 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_67_9 : grid allKeysTree l5Blocks_ks67 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_67 : grid allKeysTree l5Blocks_ks67 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_67_0 cover_l5_67_1) (gridRight cover_l5_67_2 (gridRight cover_l5_67_3 cover_l5_67_4))) (gridRight (gridRight cover_l5_67_5 cover_l5_67_6) (gridRight cover_l5_67_7 (gridRight cover_l5_67_8 cover_l5_67_9))))

private theorem cover_l5_68_0 : grid allKeysTree l5Blocks_ks68 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_68_1 : grid allKeysTree l5Blocks_ks68 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_68_2 : grid allKeysTree l5Blocks_ks68 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_68_3 : grid allKeysTree l5Blocks_ks68 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_68_4 : grid allKeysTree l5Blocks_ks68 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_68_5 : grid allKeysTree l5Blocks_ks68 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_68_6 : grid allKeysTree l5Blocks_ks68 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_68_7 : grid allKeysTree l5Blocks_ks68 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_68_8 : grid allKeysTree l5Blocks_ks68 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_68_9 : grid allKeysTree l5Blocks_ks68 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_68 : grid allKeysTree l5Blocks_ks68 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_68_0 cover_l5_68_1) (gridRight cover_l5_68_2 (gridRight cover_l5_68_3 cover_l5_68_4))) (gridRight (gridRight cover_l5_68_5 cover_l5_68_6) (gridRight cover_l5_68_7 (gridRight cover_l5_68_8 cover_l5_68_9))))

private theorem cover_l5_69_0 : grid allKeysTree l5Blocks_ks69 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_69_1 : grid allKeysTree l5Blocks_ks69 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_69_2 : grid allKeysTree l5Blocks_ks69 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_69_3 : grid allKeysTree l5Blocks_ks69 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_69_4 : grid allKeysTree l5Blocks_ks69 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_69_5 : grid allKeysTree l5Blocks_ks69 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_69_6 : grid allKeysTree l5Blocks_ks69 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_69_7 : grid allKeysTree l5Blocks_ks69 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_69_8 : grid allKeysTree l5Blocks_ks69 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_69_9 : grid allKeysTree l5Blocks_ks69 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_69 : grid allKeysTree l5Blocks_ks69 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_69_0 cover_l5_69_1) (gridRight cover_l5_69_2 (gridRight cover_l5_69_3 cover_l5_69_4))) (gridRight (gridRight cover_l5_69_5 cover_l5_69_6) (gridRight cover_l5_69_7 (gridRight cover_l5_69_8 cover_l5_69_9))))

private theorem cover_l5_70_0 : grid allKeysTree l5Blocks_ks70 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_70_1 : grid allKeysTree l5Blocks_ks70 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_70_2 : grid allKeysTree l5Blocks_ks70 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_70_3 : grid allKeysTree l5Blocks_ks70 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_70_4 : grid allKeysTree l5Blocks_ks70 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_70_5 : grid allKeysTree l5Blocks_ks70 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_70_6 : grid allKeysTree l5Blocks_ks70 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_70_7 : grid allKeysTree l5Blocks_ks70 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_70_8 : grid allKeysTree l5Blocks_ks70 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_70_9 : grid allKeysTree l5Blocks_ks70 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_70 : grid allKeysTree l5Blocks_ks70 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_70_0 cover_l5_70_1) (gridRight cover_l5_70_2 (gridRight cover_l5_70_3 cover_l5_70_4))) (gridRight (gridRight cover_l5_70_5 cover_l5_70_6) (gridRight cover_l5_70_7 (gridRight cover_l5_70_8 cover_l5_70_9))))

private theorem cover_l5_71_0 : grid allKeysTree l5Blocks_ks71 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_71_1 : grid allKeysTree l5Blocks_ks71 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_71_2 : grid allKeysTree l5Blocks_ks71 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_71_3 : grid allKeysTree l5Blocks_ks71 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_71_4 : grid allKeysTree l5Blocks_ks71 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_71_5 : grid allKeysTree l5Blocks_ks71 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_71_6 : grid allKeysTree l5Blocks_ks71 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_71_7 : grid allKeysTree l5Blocks_ks71 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_71_8 : grid allKeysTree l5Blocks_ks71 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_71_9 : grid allKeysTree l5Blocks_ks71 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_71 : grid allKeysTree l5Blocks_ks71 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_71_0 cover_l5_71_1) (gridRight cover_l5_71_2 (gridRight cover_l5_71_3 cover_l5_71_4))) (gridRight (gridRight cover_l5_71_5 cover_l5_71_6) (gridRight cover_l5_71_7 (gridRight cover_l5_71_8 cover_l5_71_9))))

private theorem cover_l5_72_0 : grid allKeysTree l5Blocks_ks72 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_72_1 : grid allKeysTree l5Blocks_ks72 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_72_2 : grid allKeysTree l5Blocks_ks72 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_72_3 : grid allKeysTree l5Blocks_ks72 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_72_4 : grid allKeysTree l5Blocks_ks72 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_72_5 : grid allKeysTree l5Blocks_ks72 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_72_6 : grid allKeysTree l5Blocks_ks72 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_72_7 : grid allKeysTree l5Blocks_ks72 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_72_8 : grid allKeysTree l5Blocks_ks72 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_72_9 : grid allKeysTree l5Blocks_ks72 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_72 : grid allKeysTree l5Blocks_ks72 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_72_0 cover_l5_72_1) (gridRight cover_l5_72_2 (gridRight cover_l5_72_3 cover_l5_72_4))) (gridRight (gridRight cover_l5_72_5 cover_l5_72_6) (gridRight cover_l5_72_7 (gridRight cover_l5_72_8 cover_l5_72_9))))

private theorem cover_l5_73_0 : grid allKeysTree l5Blocks_ks73 negL5Map_ks0 = true := by decide +kernel

private theorem cover_l5_73_1 : grid allKeysTree l5Blocks_ks73 negL5Map_ks1 = true := by decide +kernel

private theorem cover_l5_73_2 : grid allKeysTree l5Blocks_ks73 negL5Map_ks2 = true := by decide +kernel

private theorem cover_l5_73_3 : grid allKeysTree l5Blocks_ks73 negL5Map_ks3 = true := by decide +kernel

private theorem cover_l5_73_4 : grid allKeysTree l5Blocks_ks73 negL5Map_ks4 = true := by decide +kernel

private theorem cover_l5_73_5 : grid allKeysTree l5Blocks_ks73 negL5Map_ks5 = true := by decide +kernel

private theorem cover_l5_73_6 : grid allKeysTree l5Blocks_ks73 negL5Map_ks6 = true := by decide +kernel

private theorem cover_l5_73_7 : grid allKeysTree l5Blocks_ks73 negL5Map_ks7 = true := by decide +kernel

private theorem cover_l5_73_8 : grid allKeysTree l5Blocks_ks73 negL5Map_ks8 = true := by decide +kernel

private theorem cover_l5_73_9 : grid allKeysTree l5Blocks_ks73 negL5Map_ks9 = true := by decide +kernel

private theorem row_l5_73 : grid allKeysTree l5Blocks_ks73 negL5Map_keys = true :=
  (gridRight (gridRight (gridRight cover_l5_73_0 cover_l5_73_1) (gridRight cover_l5_73_2 (gridRight cover_l5_73_3 cover_l5_73_4))) (gridRight (gridRight cover_l5_73_5 cover_l5_73_6) (gridRight cover_l5_73_7 (gridRight cover_l5_73_8 cover_l5_73_9))))

theorem l5_covers : coversMap allKeysTree l5Blocks negL5Map.toList = true :=
  coversOfGrid l5Blocks_keys_eq negL5Map_keys_eq (gridLeft (gridLeft (gridLeft (gridLeft (gridLeft (gridLeft row_l5_0 row_l5_1) (gridLeft row_l5_2 row_l5_3)) (gridLeft (gridLeft row_l5_4 row_l5_5) (gridLeft row_l5_6 (gridLeft row_l5_7 row_l5_8)))) (gridLeft (gridLeft (gridLeft row_l5_9 row_l5_10) (gridLeft row_l5_11 row_l5_12)) (gridLeft (gridLeft row_l5_13 row_l5_14) (gridLeft row_l5_15 (gridLeft row_l5_16 row_l5_17))))) (gridLeft (gridLeft (gridLeft (gridLeft row_l5_18 row_l5_19) (gridLeft row_l5_20 row_l5_21)) (gridLeft (gridLeft row_l5_22 row_l5_23) (gridLeft row_l5_24 (gridLeft row_l5_25 row_l5_26)))) (gridLeft (gridLeft (gridLeft row_l5_27 row_l5_28) (gridLeft row_l5_29 (gridLeft row_l5_30 row_l5_31))) (gridLeft (gridLeft row_l5_32 row_l5_33) (gridLeft row_l5_34 (gridLeft row_l5_35 row_l5_36)))))) (gridLeft (gridLeft (gridLeft (gridLeft (gridLeft row_l5_37 row_l5_38) (gridLeft row_l5_39 row_l5_40)) (gridLeft (gridLeft row_l5_41 row_l5_42) (gridLeft row_l5_43 (gridLeft row_l5_44 row_l5_45)))) (gridLeft (gridLeft (gridLeft row_l5_46 row_l5_47) (gridLeft row_l5_48 row_l5_49)) (gridLeft (gridLeft row_l5_50 row_l5_51) (gridLeft row_l5_52 (gridLeft row_l5_53 row_l5_54))))) (gridLeft (gridLeft (gridLeft (gridLeft row_l5_55 row_l5_56) (gridLeft row_l5_57 row_l5_58)) (gridLeft (gridLeft row_l5_59 row_l5_60) (gridLeft row_l5_61 (gridLeft row_l5_62 row_l5_63)))) (gridLeft (gridLeft (gridLeft row_l5_64 row_l5_65) (gridLeft row_l5_66 (gridLeft row_l5_67 row_l5_68))) (gridLeft (gridLeft row_l5_69 row_l5_70) (gridLeft row_l5_71 (gridLeft row_l5_72 row_l5_73)))))))

private theorem cover_remainder_0_0 : grid allKeysTree P6m6N6Blocks_ks0 W0Map_ks0 = true := by decide +kernel

private theorem row_remainder_0 : grid allKeysTree P6m6N6Blocks_ks0 W0Map_keys = true :=
  cover_remainder_0_0

private theorem cover_remainder_1_0 : grid allKeysTree P6m6N6Blocks_ks1 W0Map_ks0 = true := by decide +kernel

private theorem row_remainder_1 : grid allKeysTree P6m6N6Blocks_ks1 W0Map_keys = true :=
  cover_remainder_1_0

private theorem cover_remainder_2_0 : grid allKeysTree P6m6N6Blocks_ks2 W0Map_ks0 = true := by decide +kernel

private theorem row_remainder_2 : grid allKeysTree P6m6N6Blocks_ks2 W0Map_keys = true :=
  cover_remainder_2_0

private theorem cover_remainder_3_0 : grid allKeysTree P6m6N6Blocks_ks3 W0Map_ks0 = true := by decide +kernel

private theorem row_remainder_3 : grid allKeysTree P6m6N6Blocks_ks3 W0Map_keys = true :=
  cover_remainder_3_0

private theorem cover_remainder_4_0 : grid allKeysTree P6m6N6Blocks_ks4 W0Map_ks0 = true := by decide +kernel

private theorem row_remainder_4 : grid allKeysTree P6m6N6Blocks_ks4 W0Map_keys = true :=
  cover_remainder_4_0

theorem remainder_covers : coversMap allKeysTree P6m6N6Blocks W0Map.toList = true :=
  coversOfGrid P6m6N6Blocks_keys_eq W0Map_keys_eq (gridLeft (gridLeft row_remainder_0 row_remainder_1) (gridLeft row_remainder_2 (gridLeft row_remainder_3 row_remainder_4)))

private theorem slice_d2c3_0_0 : (([0, 1] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_1 : (([2, 3] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_2 : (([16, 17] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_3 : (([18, 19] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_4 : (([32, 33] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_5 : (([34, 35] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_6 : (([48, 49] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_7 : (([50, 256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_8 : (([257, 258] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_9 : (([259, 272] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_10 : (([273, 274] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_11 : (([275, 288] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_12 : (([289, 290] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_13 : (([512, 513] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_14 : (([514, 515] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0_15 : (([528, 529] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_0 : d2c3Map_ks0.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_0_0 slice_d2c3_0_1) (allJoin slice_d2c3_0_2 slice_d2c3_0_3)) (allJoin (allJoin slice_d2c3_0_4 slice_d2c3_0_5) (allJoin slice_d2c3_0_6 slice_d2c3_0_7))) (allJoin (allJoin (allJoin slice_d2c3_0_8 slice_d2c3_0_9) (allJoin slice_d2c3_0_10 slice_d2c3_0_11)) (allJoin (allJoin slice_d2c3_0_12 slice_d2c3_0_13) (allJoin slice_d2c3_0_14 slice_d2c3_0_15))))

private theorem slice_d2c3_1_0 : (([530, 768] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_1 : (([769, 770] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_2 : (([4096, 4097] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_3 : (([4098, 4099] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_4 : (([4112, 4113] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_5 : (([4114, 4115] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_6 : (([4128, 4129] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_7 : (([4130, 4131] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_8 : (([4144, 4145] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_9 : (([4146, 4352] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_10 : (([4353, 4354] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_11 : (([4355, 4368] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_12 : (([4369, 4370] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_13 : (([4371, 4384] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_14 : (([4385, 4386] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1_15 : (([4608, 4609] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_1 : d2c3Map_ks1.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_1_0 slice_d2c3_1_1) (allJoin slice_d2c3_1_2 slice_d2c3_1_3)) (allJoin (allJoin slice_d2c3_1_4 slice_d2c3_1_5) (allJoin slice_d2c3_1_6 slice_d2c3_1_7))) (allJoin (allJoin (allJoin slice_d2c3_1_8 slice_d2c3_1_9) (allJoin slice_d2c3_1_10 slice_d2c3_1_11)) (allJoin (allJoin slice_d2c3_1_12 slice_d2c3_1_13) (allJoin slice_d2c3_1_14 slice_d2c3_1_15))))

private theorem slice_d2c3_2_0 : (([4610, 4611] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_1 : (([4624, 4625] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_2 : (([4626, 4864] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_3 : (([4865, 4866] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_4 : (([8192, 8193] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_5 : (([8194, 8195] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_6 : (([8208, 8209] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_7 : (([8210, 8211] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_8 : (([8224, 8225] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_9 : (([8226, 8240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_10 : (([8241, 8448] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_11 : (([8449, 8450] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_12 : (([8451, 8464] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_13 : (([8465, 8466] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_14 : (([8480, 8481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2_15 : (([8704, 8705] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_2 : d2c3Map_ks2.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_2_0 slice_d2c3_2_1) (allJoin slice_d2c3_2_2 slice_d2c3_2_3)) (allJoin (allJoin slice_d2c3_2_4 slice_d2c3_2_5) (allJoin slice_d2c3_2_6 slice_d2c3_2_7))) (allJoin (allJoin (allJoin slice_d2c3_2_8 slice_d2c3_2_9) (allJoin slice_d2c3_2_10 slice_d2c3_2_11)) (allJoin (allJoin slice_d2c3_2_12 slice_d2c3_2_13) (allJoin slice_d2c3_2_14 slice_d2c3_2_15))))

private theorem slice_d2c3_3_0 : (([8706, 8720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_1 : (([8721, 8960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_2 : (([8961, 12288] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_3 : (([12289, 12290] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_4 : (([12304, 12305] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_5 : (([12306, 12320] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_6 : (([12321, 12544] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_7 : (([12545, 12546] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_8 : (([12560, 12561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_9 : (([12800, 12801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_10 : (([65536, 65537] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_11 : (([65538, 65539] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_12 : (([65552, 65553] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_13 : (([65554, 65555] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_14 : (([65568, 65569] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3_15 : (([65570, 65792] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_3 : d2c3Map_ks3.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_3_0 slice_d2c3_3_1) (allJoin slice_d2c3_3_2 slice_d2c3_3_3)) (allJoin (allJoin slice_d2c3_3_4 slice_d2c3_3_5) (allJoin slice_d2c3_3_6 slice_d2c3_3_7))) (allJoin (allJoin (allJoin slice_d2c3_3_8 slice_d2c3_3_9) (allJoin slice_d2c3_3_10 slice_d2c3_3_11)) (allJoin (allJoin slice_d2c3_3_12 slice_d2c3_3_13) (allJoin slice_d2c3_3_14 slice_d2c3_3_15))))

private theorem slice_d2c3_4_0 : (([65793, 65794] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_1 : (([65795, 65808] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_2 : (([65809, 65810] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_3 : (([65811, 65824] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_4 : (([65825, 65826] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_5 : (([66048, 66049] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_6 : (([66050, 66051] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_7 : (([66064, 66065] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_8 : (([66066, 66304] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_9 : (([66305, 66306] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_10 : (([69632, 69633] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_11 : (([69634, 69635] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_12 : (([69648, 69649] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_13 : (([69650, 69651] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_14 : (([69664, 69665] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4_15 : (([69666, 69888] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_4 : d2c3Map_ks4.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_4_0 slice_d2c3_4_1) (allJoin slice_d2c3_4_2 slice_d2c3_4_3)) (allJoin (allJoin slice_d2c3_4_4 slice_d2c3_4_5) (allJoin slice_d2c3_4_6 slice_d2c3_4_7))) (allJoin (allJoin (allJoin slice_d2c3_4_8 slice_d2c3_4_9) (allJoin slice_d2c3_4_10 slice_d2c3_4_11)) (allJoin (allJoin slice_d2c3_4_12 slice_d2c3_4_13) (allJoin slice_d2c3_4_14 slice_d2c3_4_15))))

private theorem slice_d2c3_5_0 : (([69889, 69890] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_1 : (([69891, 69904] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_2 : (([69905, 69906] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_3 : (([69920, 69921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_4 : (([70144, 70145] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_5 : (([70146, 70160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_6 : (([70161, 70400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_7 : (([70401, 73728] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_8 : (([73729, 73730] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_9 : (([73731, 73744] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_10 : (([73745, 73746] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_11 : (([73760, 73761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_12 : (([73984, 73985] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_13 : (([73986, 74000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_14 : (([74001, 74016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5_15 : (([74240, 74241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_5 : d2c3Map_ks5.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_5_0 slice_d2c3_5_1) (allJoin slice_d2c3_5_2 slice_d2c3_5_3)) (allJoin (allJoin slice_d2c3_5_4 slice_d2c3_5_5) (allJoin slice_d2c3_5_6 slice_d2c3_5_7))) (allJoin (allJoin (allJoin slice_d2c3_5_8 slice_d2c3_5_9) (allJoin slice_d2c3_5_10 slice_d2c3_5_11)) (allJoin (allJoin slice_d2c3_5_12 slice_d2c3_5_13) (allJoin slice_d2c3_5_14 slice_d2c3_5_15))))

private theorem slice_d2c3_6_0 : (([74256, 74496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_1 : (([77824, 77825] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_2 : (([77826, 77840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_3 : (([77841, 78080] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_4 : (([78081, 78096] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_5 : (([78336, 131072] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_6 : (([131073, 131074] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_7 : (([131075, 131088] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_8 : (([131089, 131090] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_9 : (([131328, 131329] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_10 : (([131330, 131331] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_11 : (([131344, 131345] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_12 : (([131346, 131584] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_13 : (([131585, 131586] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_14 : (([131600, 131601] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6_15 : (([131840, 131841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_6 : d2c3Map_ks6.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_6_0 slice_d2c3_6_1) (allJoin slice_d2c3_6_2 slice_d2c3_6_3)) (allJoin (allJoin slice_d2c3_6_4 slice_d2c3_6_5) (allJoin slice_d2c3_6_6 slice_d2c3_6_7))) (allJoin (allJoin (allJoin slice_d2c3_6_8 slice_d2c3_6_9) (allJoin slice_d2c3_6_10 slice_d2c3_6_11)) (allJoin (allJoin slice_d2c3_6_12 slice_d2c3_6_13) (allJoin slice_d2c3_6_14 slice_d2c3_6_15))))

private theorem slice_d2c3_7_0 : (([135168, 135169] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_1 : (([135170, 135171] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_2 : (([135184, 135185] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_3 : (([135186, 135424] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_4 : (([135425, 135426] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_5 : (([135440, 135441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_6 : (([135680, 135681] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_7 : (([135696, 135936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_8 : (([139264, 139265] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_9 : (([139266, 139280] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_10 : (([139281, 139520] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_11 : (([139521, 139536] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_12 : (([139776, 143360] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_13 : (([143361, 143616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_14 : (([196608, 196609] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7_15 : (([196610, 196864] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_7 : d2c3Map_ks7.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_7_0 slice_d2c3_7_1) (allJoin slice_d2c3_7_2 slice_d2c3_7_3)) (allJoin (allJoin slice_d2c3_7_4 slice_d2c3_7_5) (allJoin slice_d2c3_7_6 slice_d2c3_7_7))) (allJoin (allJoin (allJoin slice_d2c3_7_8 slice_d2c3_7_9) (allJoin slice_d2c3_7_10 slice_d2c3_7_11)) (allJoin (allJoin slice_d2c3_7_12 slice_d2c3_7_13) (allJoin slice_d2c3_7_14 slice_d2c3_7_15))))

private theorem slice_d2c3_8_0 : (([196865, 196866] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_1 : (([197120, 197121] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_2 : (([200704, 200705] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_3 : (([200706, 200960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_4 : (([200961, 201216] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_5 : (([204800, 204801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_6 : (([205056, 1048576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_7 : (([1048577, 1048578] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_8 : (([1048579, 1048592] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_9 : (([1048593, 1048594] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_10 : (([1048595, 1048608] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_11 : (([1048609, 1048610] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_12 : (([1048611, 1048624] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_13 : (([1048625, 1048626] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_14 : (([1048832, 1048833] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8_15 : (([1048834, 1048835] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_8 : d2c3Map_ks8.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_8_0 slice_d2c3_8_1) (allJoin slice_d2c3_8_2 slice_d2c3_8_3)) (allJoin (allJoin slice_d2c3_8_4 slice_d2c3_8_5) (allJoin slice_d2c3_8_6 slice_d2c3_8_7))) (allJoin (allJoin (allJoin slice_d2c3_8_8 slice_d2c3_8_9) (allJoin slice_d2c3_8_10 slice_d2c3_8_11)) (allJoin (allJoin slice_d2c3_8_12 slice_d2c3_8_13) (allJoin slice_d2c3_8_14 slice_d2c3_8_15))))

private theorem slice_d2c3_9_0 : (([1048848, 1048849] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_1 : (([1048850, 1048851] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_2 : (([1048864, 1048865] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_3 : (([1048866, 1049088] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_4 : (([1049089, 1049090] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_5 : (([1049104, 1049105] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_6 : (([1049106, 1052672] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_7 : (([1052673, 1052674] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_8 : (([1052675, 1052688] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_9 : (([1052689, 1052690] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_10 : (([1052691, 1052704] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_11 : (([1052705, 1052706] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_12 : (([1052720, 1052721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_13 : (([1052928, 1052929] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_14 : (([1052930, 1052931] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9_15 : (([1052944, 1052945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_9 : d2c3Map_ks9.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_9_0 slice_d2c3_9_1) (allJoin slice_d2c3_9_2 slice_d2c3_9_3)) (allJoin (allJoin slice_d2c3_9_4 slice_d2c3_9_5) (allJoin slice_d2c3_9_6 slice_d2c3_9_7))) (allJoin (allJoin (allJoin slice_d2c3_9_8 slice_d2c3_9_9) (allJoin slice_d2c3_9_10 slice_d2c3_9_11)) (allJoin (allJoin slice_d2c3_9_12 slice_d2c3_9_13) (allJoin slice_d2c3_9_14 slice_d2c3_9_15))))

private theorem slice_d2c3_10_0 : (([1052946, 1052960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_1 : (([1052961, 1053184] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_2 : (([1053185, 1053186] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_3 : (([1053200, 1053201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_4 : (([1056768, 1056769] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_5 : (([1056770, 1056771] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_6 : (([1056784, 1056785] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_7 : (([1056786, 1056800] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_8 : (([1056801, 1056816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_9 : (([1057024, 1057025] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_10 : (([1057026, 1057040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_11 : (([1057041, 1057056] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_12 : (([1057280, 1057281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_13 : (([1057296, 1060864] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_14 : (([1060865, 1060866] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10_15 : (([1060880, 1060881] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_10 : d2c3Map_ks10.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_10_0 slice_d2c3_10_1) (allJoin slice_d2c3_10_2 slice_d2c3_10_3)) (allJoin (allJoin slice_d2c3_10_4 slice_d2c3_10_5) (allJoin slice_d2c3_10_6 slice_d2c3_10_7))) (allJoin (allJoin (allJoin slice_d2c3_10_8 slice_d2c3_10_9) (allJoin slice_d2c3_10_10 slice_d2c3_10_11)) (allJoin (allJoin slice_d2c3_10_12 slice_d2c3_10_13) (allJoin slice_d2c3_10_14 slice_d2c3_10_15))))

private theorem slice_d2c3_11_0 : (([1060896, 1061120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_1 : (([1061121, 1061136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_2 : (([1114112, 1114113] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_3 : (([1114114, 1114115] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_4 : (([1114128, 1114129] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_5 : (([1114130, 1114131] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_6 : (([1114144, 1114145] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_7 : (([1114146, 1114368] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_8 : (([1114369, 1114370] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_9 : (([1114371, 1114384] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_10 : (([1114385, 1114386] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_11 : (([1114400, 1114401] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_12 : (([1114624, 1114625] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_13 : (([1114626, 1114640] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_14 : (([1114641, 1118208] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11_15 : (([1118209, 1118210] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_11 : d2c3Map_ks11.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_11_0 slice_d2c3_11_1) (allJoin slice_d2c3_11_2 slice_d2c3_11_3)) (allJoin (allJoin slice_d2c3_11_4 slice_d2c3_11_5) (allJoin slice_d2c3_11_6 slice_d2c3_11_7))) (allJoin (allJoin (allJoin slice_d2c3_11_8 slice_d2c3_11_9) (allJoin slice_d2c3_11_10 slice_d2c3_11_11)) (allJoin (allJoin slice_d2c3_11_12 slice_d2c3_11_13) (allJoin slice_d2c3_11_14 slice_d2c3_11_15))))

private theorem slice_d2c3_12_0 : (([1118211, 1118224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_1 : (([1118225, 1118226] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_2 : (([1118240, 1118241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_3 : (([1118464, 1118465] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_4 : (([1118466, 1118480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_5 : (([1118481, 1118496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_6 : (([1118720, 1118721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_7 : (([1118736, 1122304] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_8 : (([1122305, 1122306] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_9 : (([1122320, 1122321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_10 : (([1122336, 1122560] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_11 : (([1122561, 1122576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_12 : (([1122816, 1126400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_13 : (([1126401, 1126416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_14 : (([1126656, 1179648] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12_15 : (([1179649, 1179650] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_12 : d2c3Map_ks12.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_12_0 slice_d2c3_12_1) (allJoin slice_d2c3_12_2 slice_d2c3_12_3)) (allJoin (allJoin slice_d2c3_12_4 slice_d2c3_12_5) (allJoin slice_d2c3_12_6 slice_d2c3_12_7))) (allJoin (allJoin (allJoin slice_d2c3_12_8 slice_d2c3_12_9) (allJoin slice_d2c3_12_10 slice_d2c3_12_11)) (allJoin (allJoin slice_d2c3_12_12 slice_d2c3_12_13) (allJoin slice_d2c3_12_14 slice_d2c3_12_15))))

private theorem slice_d2c3_13_0 : (([1179651, 1179664] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_1 : (([1179665, 1179666] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_2 : (([1179904, 1179905] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_3 : (([1179906, 1179920] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_4 : (([1179921, 1180160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_5 : (([1180161, 1183744] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_6 : (([1183745, 1183746] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_7 : (([1183760, 1183761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_8 : (([1184000, 1184001] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_9 : (([1184016, 1184256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_10 : (([1187840, 1187841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_11 : (([1187856, 1188096] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_12 : (([1191936, 1245184] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_13 : (([1245185, 1245186] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_14 : (([1245440, 1245441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13_15 : (([1249280, 1249281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_13 : d2c3Map_ks13.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_13_0 slice_d2c3_13_1) (allJoin slice_d2c3_13_2 slice_d2c3_13_3)) (allJoin (allJoin slice_d2c3_13_4 slice_d2c3_13_5) (allJoin slice_d2c3_13_6 slice_d2c3_13_7))) (allJoin (allJoin (allJoin slice_d2c3_13_8 slice_d2c3_13_9) (allJoin slice_d2c3_13_10 slice_d2c3_13_11)) (allJoin (allJoin slice_d2c3_13_12 slice_d2c3_13_13) (allJoin slice_d2c3_13_14 slice_d2c3_13_15))))

private theorem slice_d2c3_14_0 : (([1249536, 1253376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_1 : (([2097152, 2097153] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_2 : (([2097154, 2097155] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_3 : (([2097168, 2097169] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_4 : (([2097170, 2097171] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_5 : (([2097184, 2097185] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_6 : (([2097186, 2097200] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_7 : (([2097201, 2097408] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_8 : (([2097409, 2097410] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_9 : (([2097424, 2097425] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_10 : (([2097426, 2097440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_11 : (([2097441, 2101248] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_12 : (([2101249, 2101250] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_13 : (([2101251, 2101264] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_14 : (([2101265, 2101266] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14_15 : (([2101280, 2101281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_14 : d2c3Map_ks14.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_14_0 slice_d2c3_14_1) (allJoin slice_d2c3_14_2 slice_d2c3_14_3)) (allJoin (allJoin slice_d2c3_14_4 slice_d2c3_14_5) (allJoin slice_d2c3_14_6 slice_d2c3_14_7))) (allJoin (allJoin (allJoin slice_d2c3_14_8 slice_d2c3_14_9) (allJoin slice_d2c3_14_10 slice_d2c3_14_11)) (allJoin (allJoin slice_d2c3_14_12 slice_d2c3_14_13) (allJoin slice_d2c3_14_14 slice_d2c3_14_15))))

private theorem slice_d2c3_15_0 : (([2101296, 2101504] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_1 : (([2101505, 2101506] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_2 : (([2101520, 2101521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_3 : (([2101536, 2105344] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_4 : (([2105345, 2105346] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_5 : (([2105360, 2105361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_6 : (([2105376, 2105600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_7 : (([2105601, 2105616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_8 : (([2109440, 2109441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_9 : (([2109456, 2162688] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_10 : (([2162689, 2162690] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_11 : (([2162691, 2162704] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_12 : (([2162705, 2162706] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_13 : (([2162720, 2162721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_14 : (([2162944, 2162945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15_15 : (([2162946, 2162960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_15 : d2c3Map_ks15.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_15_0 slice_d2c3_15_1) (allJoin slice_d2c3_15_2 slice_d2c3_15_3)) (allJoin (allJoin slice_d2c3_15_4 slice_d2c3_15_5) (allJoin slice_d2c3_15_6 slice_d2c3_15_7))) (allJoin (allJoin (allJoin slice_d2c3_15_8 slice_d2c3_15_9) (allJoin slice_d2c3_15_10 slice_d2c3_15_11)) (allJoin (allJoin slice_d2c3_15_12 slice_d2c3_15_13) (allJoin slice_d2c3_15_14 slice_d2c3_15_15))))

private theorem slice_d2c3_16_0 : (([2162961, 2166784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_1 : (([2166785, 2166786] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_2 : (([2166800, 2166801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_3 : (([2166816, 2167040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_4 : (([2167041, 2167056] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_5 : (([2170880, 2170881] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_6 : (([2170896, 2171136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_7 : (([2174976, 2228224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_8 : (([2228225, 2228226] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_9 : (([2228240, 2228241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_10 : (([2228480, 2228481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_11 : (([2232320, 2232321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_12 : (([2232336, 2232576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_13 : (([2236416, 2293760] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_14 : (([2293761, 2297856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16_15 : (([3145728, 3145729] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_16 : d2c3Map_ks16.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_16_0 slice_d2c3_16_1) (allJoin slice_d2c3_16_2 slice_d2c3_16_3)) (allJoin (allJoin slice_d2c3_16_4 slice_d2c3_16_5) (allJoin slice_d2c3_16_6 slice_d2c3_16_7))) (allJoin (allJoin (allJoin slice_d2c3_16_8 slice_d2c3_16_9) (allJoin slice_d2c3_16_10 slice_d2c3_16_11)) (allJoin (allJoin slice_d2c3_16_12 slice_d2c3_16_13) (allJoin slice_d2c3_16_14 slice_d2c3_16_15))))

private theorem slice_d2c3_17_0 : (([3145730, 3145744] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_1 : (([3145745, 3145746] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_2 : (([3145760, 3145761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_3 : (([3149824, 3149825] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_4 : (([3149826, 3149840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_5 : (([3149841, 3149856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_6 : (([3153920, 3153921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_7 : (([3153936, 3211264] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_8 : (([3211265, 3211266] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_9 : (([3211280, 3211281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_10 : (([3215360, 3215361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_11 : (([3215376, 3219456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_12 : (([3276800, 3276801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_13 : (([3280896, 16777216] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_14 : (([16777217, 16777218] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17_15 : (([16777232, 16777233] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_17 : d2c3Map_ks17.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_17_0 slice_d2c3_17_1) (allJoin slice_d2c3_17_2 slice_d2c3_17_3)) (allJoin (allJoin slice_d2c3_17_4 slice_d2c3_17_5) (allJoin slice_d2c3_17_6 slice_d2c3_17_7))) (allJoin (allJoin (allJoin slice_d2c3_17_8 slice_d2c3_17_9) (allJoin slice_d2c3_17_10 slice_d2c3_17_11)) (allJoin (allJoin slice_d2c3_17_12 slice_d2c3_17_13) (allJoin slice_d2c3_17_14 slice_d2c3_17_15))))

private theorem slice_d2c3_18_0 : (([16777234, 16777248] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_1 : (([16777249, 16777250] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_2 : (([16777264, 16777265] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_3 : (([16777472, 16777473] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_4 : (([16777474, 16777488] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_5 : (([16777489, 16777490] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_6 : (([16777504, 16777505] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_7 : (([16777728, 16777729] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_8 : (([16777730, 16777744] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_9 : (([16777745, 16777984] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_10 : (([16777985, 16781312] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_11 : (([16781313, 16781314] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_12 : (([16781328, 16781329] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_13 : (([16781330, 16781344] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_14 : (([16781345, 16781346] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18_15 : (([16781360, 16781361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_18 : d2c3Map_ks18.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_18_0 slice_d2c3_18_1) (allJoin slice_d2c3_18_2 slice_d2c3_18_3)) (allJoin (allJoin slice_d2c3_18_4 slice_d2c3_18_5) (allJoin slice_d2c3_18_6 slice_d2c3_18_7))) (allJoin (allJoin (allJoin slice_d2c3_18_8 slice_d2c3_18_9) (allJoin slice_d2c3_18_10 slice_d2c3_18_11)) (allJoin (allJoin slice_d2c3_18_12 slice_d2c3_18_13) (allJoin slice_d2c3_18_14 slice_d2c3_18_15))))

private theorem slice_d2c3_19_0 : (([16781568, 16781569] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_1 : (([16781570, 16781584] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_2 : (([16781585, 16781586] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_3 : (([16781600, 16781601] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_4 : (([16781824, 16781825] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_5 : (([16781826, 16781840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_6 : (([16781841, 16782080] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_7 : (([16782081, 16785408] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_8 : (([16785409, 16785410] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_9 : (([16785424, 16785425] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_10 : (([16785426, 16785440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_11 : (([16785441, 16785456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_12 : (([16785664, 16785665] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_13 : (([16785666, 16785680] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_14 : (([16785681, 16785696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19_15 : (([16785920, 16785921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_19 : d2c3Map_ks19.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_19_0 slice_d2c3_19_1) (allJoin slice_d2c3_19_2 slice_d2c3_19_3)) (allJoin (allJoin slice_d2c3_19_4 slice_d2c3_19_5) (allJoin slice_d2c3_19_6 slice_d2c3_19_7))) (allJoin (allJoin (allJoin slice_d2c3_19_8 slice_d2c3_19_9) (allJoin slice_d2c3_19_10 slice_d2c3_19_11)) (allJoin (allJoin slice_d2c3_19_12 slice_d2c3_19_13) (allJoin slice_d2c3_19_14 slice_d2c3_19_15))))

private theorem slice_d2c3_20_0 : (([16785936, 16786176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_1 : (([16789504, 16789505] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_2 : (([16789520, 16789521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_3 : (([16789536, 16789760] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_4 : (([16789761, 16789776] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_5 : (([16790016, 16842752] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_6 : (([16842753, 16842754] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_7 : (([16842768, 16842769] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_8 : (([16842770, 16842784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_9 : (([16842785, 16843008] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_10 : (([16843009, 16843010] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_11 : (([16843024, 16843025] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_12 : (([16843026, 16843040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_13 : (([16843041, 16843264] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_14 : (([16843265, 16843266] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20_15 : (([16843280, 16843281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_20 : d2c3Map_ks20.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_20_0 slice_d2c3_20_1) (allJoin slice_d2c3_20_2 slice_d2c3_20_3)) (allJoin (allJoin slice_d2c3_20_4 slice_d2c3_20_5) (allJoin slice_d2c3_20_6 slice_d2c3_20_7))) (allJoin (allJoin (allJoin slice_d2c3_20_8 slice_d2c3_20_9) (allJoin slice_d2c3_20_10 slice_d2c3_20_11)) (allJoin (allJoin slice_d2c3_20_12 slice_d2c3_20_13) (allJoin slice_d2c3_20_14 slice_d2c3_20_15))))

private theorem slice_d2c3_21_0 : (([16843520, 16843521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_1 : (([16846848, 16846849] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_2 : (([16846850, 16846864] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_3 : (([16846865, 16846866] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_4 : (([16846880, 16846881] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_5 : (([16847104, 16847105] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_6 : (([16847106, 16847120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_7 : (([16847121, 16847136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_8 : (([16847360, 16847361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_9 : (([16847376, 16847616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_10 : (([16850944, 16850945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_11 : (([16850946, 16850960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_12 : (([16850961, 16850976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_13 : (([16851200, 16851201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_14 : (([16851216, 16851456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21_15 : (([16855040, 16855041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_21 : d2c3Map_ks21.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_21_0 slice_d2c3_21_1) (allJoin slice_d2c3_21_2 slice_d2c3_21_3)) (allJoin (allJoin slice_d2c3_21_4 slice_d2c3_21_5) (allJoin slice_d2c3_21_6 slice_d2c3_21_7))) (allJoin (allJoin (allJoin slice_d2c3_21_8 slice_d2c3_21_9) (allJoin slice_d2c3_21_10 slice_d2c3_21_11)) (allJoin (allJoin slice_d2c3_21_12 slice_d2c3_21_13) (allJoin slice_d2c3_21_14 slice_d2c3_21_15))))

private theorem slice_d2c3_22_0 : (([16855056, 16855296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_1 : (([16908288, 16908289] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_2 : (([16908290, 16908304] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_3 : (([16908305, 16908544] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_4 : (([16908545, 16908546] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_5 : (([16908560, 16908561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_6 : (([16908800, 16908801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_7 : (([16912384, 16912385] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_8 : (([16912386, 16912400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_9 : (([16912401, 16912640] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_10 : (([16912641, 16912656] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_11 : (([16912896, 16916480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_12 : (([16916481, 16916496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_13 : (([16916736, 17825792] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_14 : (([17825793, 17825794] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22_15 : (([17825808, 17825809] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_22 : d2c3Map_ks22.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_22_0 slice_d2c3_22_1) (allJoin slice_d2c3_22_2 slice_d2c3_22_3)) (allJoin (allJoin slice_d2c3_22_4 slice_d2c3_22_5) (allJoin slice_d2c3_22_6 slice_d2c3_22_7))) (allJoin (allJoin (allJoin slice_d2c3_22_8 slice_d2c3_22_9) (allJoin slice_d2c3_22_10 slice_d2c3_22_11)) (allJoin (allJoin slice_d2c3_22_12 slice_d2c3_22_13) (allJoin slice_d2c3_22_14 slice_d2c3_22_15))))

private theorem slice_d2c3_23_0 : (([17825810, 17825824] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_1 : (([17825825, 17825826] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_2 : (([17825840, 17825841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_3 : (([17826048, 17826049] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_4 : (([17826050, 17826064] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_5 : (([17826065, 17826066] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_6 : (([17826080, 17826081] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_7 : (([17826304, 17826305] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_8 : (([17826320, 17826321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_9 : (([17829888, 17829889] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_10 : (([17829890, 17829904] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_11 : (([17829905, 17829906] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_12 : (([17829920, 17829921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_13 : (([17829936, 17830144] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_14 : (([17830145, 17830146] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23_15 : (([17830160, 17830161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_23 : d2c3Map_ks23.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_23_0 slice_d2c3_23_1) (allJoin slice_d2c3_23_2 slice_d2c3_23_3)) (allJoin (allJoin slice_d2c3_23_4 slice_d2c3_23_5) (allJoin slice_d2c3_23_6 slice_d2c3_23_7))) (allJoin (allJoin (allJoin slice_d2c3_23_8 slice_d2c3_23_9) (allJoin slice_d2c3_23_10 slice_d2c3_23_11)) (allJoin (allJoin slice_d2c3_23_12 slice_d2c3_23_13) (allJoin slice_d2c3_23_14 slice_d2c3_23_15))))

private theorem slice_d2c3_24_0 : (([17830176, 17830400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_1 : (([17830401, 17830416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_2 : (([17833984, 17833985] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_3 : (([17833986, 17834000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_4 : (([17834001, 17834016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_5 : (([17834240, 17834241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_6 : (([17834256, 17834496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_7 : (([17838080, 17838081] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_8 : (([17838096, 17838336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_9 : (([17891328, 17891329] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_10 : (([17891330, 17891344] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_11 : (([17891345, 17891346] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_12 : (([17891360, 17891361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_13 : (([17891584, 17891585] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_14 : (([17891586, 17891600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24_15 : (([17891601, 17891616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_24 : d2c3Map_ks24.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_24_0 slice_d2c3_24_1) (allJoin slice_d2c3_24_2 slice_d2c3_24_3)) (allJoin (allJoin slice_d2c3_24_4 slice_d2c3_24_5) (allJoin slice_d2c3_24_6 slice_d2c3_24_7))) (allJoin (allJoin (allJoin slice_d2c3_24_8 slice_d2c3_24_9) (allJoin slice_d2c3_24_10 slice_d2c3_24_11)) (allJoin (allJoin slice_d2c3_24_12 slice_d2c3_24_13) (allJoin slice_d2c3_24_14 slice_d2c3_24_15))))

private theorem slice_d2c3_25_0 : (([17891840, 17891841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_1 : (([17891856, 17895424] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_2 : (([17895425, 17895426] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_3 : (([17895440, 17895441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_4 : (([17895456, 17895680] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_5 : (([17895681, 17895696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_6 : (([17895936, 17899520] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_7 : (([17899521, 17899536] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_8 : (([17899776, 17903616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_9 : (([17956864, 17956865] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_10 : (([17956866, 17956880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_11 : (([17956881, 17957120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_12 : (([17957121, 17957136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_13 : (([17960960, 17960961] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_14 : (([17960976, 17961216] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25_15 : (([17965056, 18874368] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_25 : d2c3Map_ks25.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_25_0 slice_d2c3_25_1) (allJoin slice_d2c3_25_2 slice_d2c3_25_3)) (allJoin (allJoin slice_d2c3_25_4 slice_d2c3_25_5) (allJoin slice_d2c3_25_6 slice_d2c3_25_7))) (allJoin (allJoin (allJoin slice_d2c3_25_8 slice_d2c3_25_9) (allJoin slice_d2c3_25_10 slice_d2c3_25_11)) (allJoin (allJoin slice_d2c3_25_12 slice_d2c3_25_13) (allJoin slice_d2c3_25_14 slice_d2c3_25_15))))

private theorem slice_d2c3_26_0 : (([18874369, 18874370] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_1 : (([18874384, 18874385] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_2 : (([18874386, 18874400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_3 : (([18874401, 18874416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_4 : (([18874624, 18874625] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_5 : (([18874640, 18874641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_6 : (([18874656, 18878464] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_7 : (([18878465, 18878466] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_8 : (([18878480, 18878481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_9 : (([18878496, 18878720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_10 : (([18878721, 18878736] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_11 : (([18882560, 18882561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_12 : (([18882576, 18882816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_13 : (([18886656, 18939904] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_14 : (([18939905, 18939906] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26_15 : (([18939920, 18939921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_26 : d2c3Map_ks26.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_26_0 slice_d2c3_26_1) (allJoin slice_d2c3_26_2 slice_d2c3_26_3)) (allJoin (allJoin slice_d2c3_26_4 slice_d2c3_26_5) (allJoin slice_d2c3_26_6 slice_d2c3_26_7))) (allJoin (allJoin (allJoin slice_d2c3_26_8 slice_d2c3_26_9) (allJoin slice_d2c3_26_10 slice_d2c3_26_11)) (allJoin (allJoin slice_d2c3_26_12 slice_d2c3_26_13) (allJoin slice_d2c3_26_14 slice_d2c3_26_15))))

private theorem slice_d2c3_27_0 : (([18939936, 18940160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_1 : (([18940161, 18940176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_2 : (([18944000, 18944001] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_3 : (([18944016, 18944256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_4 : (([18948096, 19005440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_5 : (([19005441, 19005456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_6 : (([19009536, 19922944] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_7 : (([19922945, 19922960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_8 : (([19922961, 19922976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_9 : (([19927040, 19927041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_10 : (([19927056, 19931136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_11 : (([19988480, 19988481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_12 : (([19988496, 19992576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_13 : (([33554432, 33554433] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_14 : (([33554448, 33554449] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27_15 : (([33554464, 33554465] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_27 : d2c3Map_ks27.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_27_0 slice_d2c3_27_1) (allJoin slice_d2c3_27_2 slice_d2c3_27_3)) (allJoin (allJoin slice_d2c3_27_4 slice_d2c3_27_5) (allJoin slice_d2c3_27_6 slice_d2c3_27_7))) (allJoin (allJoin (allJoin slice_d2c3_27_8 slice_d2c3_27_9) (allJoin slice_d2c3_27_10 slice_d2c3_27_11)) (allJoin (allJoin slice_d2c3_27_12 slice_d2c3_27_13) (allJoin slice_d2c3_27_14 slice_d2c3_27_15))))

private theorem slice_d2c3_28_0 : (([33554480, 33554688] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_1 : (([33554689, 33554704] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_2 : (([33554705, 33554720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_3 : (([33554944, 33554945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_4 : (([33554960, 33555200] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_5 : (([33558528, 33558529] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_6 : (([33558544, 33558545] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_7 : (([33558560, 33558561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_8 : (([33558576, 33558784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_9 : (([33558785, 33558800] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_10 : (([33558801, 33558816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_11 : (([33559040, 33559041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_12 : (([33559056, 33559296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_13 : (([33562624, 33562625] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_14 : (([33562640, 33562641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28_15 : (([33562656, 33562880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_28 : d2c3Map_ks28.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_28_0 slice_d2c3_28_1) (allJoin slice_d2c3_28_2 slice_d2c3_28_3)) (allJoin (allJoin slice_d2c3_28_4 slice_d2c3_28_5) (allJoin slice_d2c3_28_6 slice_d2c3_28_7))) (allJoin (allJoin (allJoin slice_d2c3_28_8 slice_d2c3_28_9) (allJoin slice_d2c3_28_10 slice_d2c3_28_11)) (allJoin (allJoin slice_d2c3_28_12 slice_d2c3_28_13) (allJoin slice_d2c3_28_14 slice_d2c3_28_15))))

private theorem slice_d2c3_29_0 : (([33562881, 33562896] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_1 : (([33563136, 33566720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_2 : (([33566736, 33566976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_3 : (([33619968, 33619969] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_4 : (([33619984, 33619985] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_5 : (([33620000, 33620224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_6 : (([33620225, 33620240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_7 : (([33620241, 33620480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_8 : (([33620481, 33624064] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_9 : (([33624065, 33624080] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_10 : (([33624081, 33624096] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_11 : (([33624320, 33624321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_12 : (([33624336, 33624576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_13 : (([33628160, 33628161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_14 : (([33628176, 33628416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29_15 : (([34603008, 34603009] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_29 : d2c3Map_ks29.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_29_0 slice_d2c3_29_1) (allJoin slice_d2c3_29_2 slice_d2c3_29_3)) (allJoin (allJoin slice_d2c3_29_4 slice_d2c3_29_5) (allJoin slice_d2c3_29_6 slice_d2c3_29_7))) (allJoin (allJoin (allJoin slice_d2c3_29_8 slice_d2c3_29_9) (allJoin slice_d2c3_29_10 slice_d2c3_29_11)) (allJoin (allJoin slice_d2c3_29_12 slice_d2c3_29_13) (allJoin slice_d2c3_29_14 slice_d2c3_29_15))))

private theorem slice_d2c3_30_0 : (([34603024, 34603025] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_1 : (([34603040, 34603041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_2 : (([34603056, 34603264] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_3 : (([34603265, 34603280] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_4 : (([34603281, 34603296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_5 : (([34603520, 34603536] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_6 : (([34607104, 34607105] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_7 : (([34607120, 34607121] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_8 : (([34607136, 34607360] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_9 : (([34607361, 34607376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_10 : (([34607616, 34611200] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_11 : (([34611201, 34611216] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_12 : (([34611456, 34615296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_13 : (([34668544, 34668545] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_14 : (([34668560, 34668561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30_15 : (([34668576, 34668800] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_30 : d2c3Map_ks30.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_30_0 slice_d2c3_30_1) (allJoin slice_d2c3_30_2 slice_d2c3_30_3)) (allJoin (allJoin slice_d2c3_30_4 slice_d2c3_30_5) (allJoin slice_d2c3_30_6 slice_d2c3_30_7))) (allJoin (allJoin (allJoin slice_d2c3_30_8 slice_d2c3_30_9) (allJoin slice_d2c3_30_10 slice_d2c3_30_11)) (allJoin (allJoin slice_d2c3_30_12 slice_d2c3_30_13) (allJoin slice_d2c3_30_14 slice_d2c3_30_15))))

private theorem slice_d2c3_31_0 : (([34668801, 34668816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_1 : (([34672640, 34672641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_2 : (([34672656, 34672896] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_3 : (([34676736, 35651584] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_4 : (([35651585, 35651600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_5 : (([35651601, 35651616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_6 : (([35651840, 35651856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_7 : (([35655680, 35655681] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_8 : (([35655696, 35655936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_9 : (([35659776, 35717120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_10 : (([35717121, 35717136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_11 : (([35721216, 36700160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_12 : (([36700176, 36704256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_13 : (([50331648, 50331664] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_14 : (([50331680, 50331904] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31_15 : (([50331920, 50332160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_31 : d2c3Map_ks31.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_31_0 slice_d2c3_31_1) (allJoin slice_d2c3_31_2 slice_d2c3_31_3)) (allJoin (allJoin slice_d2c3_31_4 slice_d2c3_31_5) (allJoin slice_d2c3_31_6 slice_d2c3_31_7))) (allJoin (allJoin (allJoin slice_d2c3_31_8 slice_d2c3_31_9) (allJoin slice_d2c3_31_10 slice_d2c3_31_11)) (allJoin (allJoin slice_d2c3_31_12 slice_d2c3_31_13) (allJoin slice_d2c3_31_14 slice_d2c3_31_15))))

private theorem slice_d2c3_32_0 : (([50335744, 50335760] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_1 : (([50335776, 50336000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_2 : (([50336016, 50336256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_3 : (([50339840, 50339856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_4 : (([50340096, 51380224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_5 : (([51380240, 51380256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_6 : (([51380480, 51380496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_7 : (([51384320, 51384336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_8 : (([51384576, 51388416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_9 : (([52428800, 52428816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_10 : (([52432896, 268435456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_11 : (([268435457, 268435458] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_12 : (([268435459, 268435472] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_13 : (([268435473, 268435474] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_14 : (([268435475, 268435488] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32_15 : (([268435489, 268435490] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_32 : d2c3Map_ks32.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_32_0 slice_d2c3_32_1) (allJoin slice_d2c3_32_2 slice_d2c3_32_3)) (allJoin (allJoin slice_d2c3_32_4 slice_d2c3_32_5) (allJoin slice_d2c3_32_6 slice_d2c3_32_7))) (allJoin (allJoin (allJoin slice_d2c3_32_8 slice_d2c3_32_9) (allJoin slice_d2c3_32_10 slice_d2c3_32_11)) (allJoin (allJoin slice_d2c3_32_12 slice_d2c3_32_13) (allJoin slice_d2c3_32_14 slice_d2c3_32_15))))

private theorem slice_d2c3_33_0 : (([268435491, 268435504] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_1 : (([268435505, 268435506] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_2 : (([268435712, 268435713] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_3 : (([268435714, 268435715] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_4 : (([268435728, 268435729] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_5 : (([268435730, 268435731] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_6 : (([268435744, 268435745] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_7 : (([268435746, 268435968] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_8 : (([268435969, 268435970] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_9 : (([268435971, 268435984] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_10 : (([268435985, 268435986] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_11 : (([268436224, 268436225] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_12 : (([268436226, 268439552] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_13 : (([268439553, 268439554] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_14 : (([268439555, 268439568] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33_15 : (([268439569, 268439570] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_33 : d2c3Map_ks33.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_33_0 slice_d2c3_33_1) (allJoin slice_d2c3_33_2 slice_d2c3_33_3)) (allJoin (allJoin slice_d2c3_33_4 slice_d2c3_33_5) (allJoin slice_d2c3_33_6 slice_d2c3_33_7))) (allJoin (allJoin (allJoin slice_d2c3_33_8 slice_d2c3_33_9) (allJoin slice_d2c3_33_10 slice_d2c3_33_11)) (allJoin (allJoin slice_d2c3_33_12 slice_d2c3_33_13) (allJoin slice_d2c3_33_14 slice_d2c3_33_15))))

private theorem slice_d2c3_34_0 : (([268439571, 268439584] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_1 : (([268439585, 268439586] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_2 : (([268439600, 268439601] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_3 : (([268439808, 268439809] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_4 : (([268439810, 268439811] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_5 : (([268439824, 268439825] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_6 : (([268439826, 268439840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_7 : (([268439841, 268440064] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_8 : (([268440065, 268440066] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_9 : (([268440080, 268440081] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_10 : (([268440320, 268440321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_11 : (([268443648, 268443649] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_12 : (([268443650, 268443664] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_13 : (([268443665, 268443666] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_14 : (([268443680, 268443681] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34_15 : (([268443904, 268443905] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_34 : d2c3Map_ks34.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_34_0 slice_d2c3_34_1) (allJoin slice_d2c3_34_2 slice_d2c3_34_3)) (allJoin (allJoin slice_d2c3_34_4 slice_d2c3_34_5) (allJoin slice_d2c3_34_6 slice_d2c3_34_7))) (allJoin (allJoin (allJoin slice_d2c3_34_8 slice_d2c3_34_9) (allJoin slice_d2c3_34_10 slice_d2c3_34_11)) (allJoin (allJoin slice_d2c3_34_12 slice_d2c3_34_13) (allJoin slice_d2c3_34_14 slice_d2c3_34_15))))

private theorem slice_d2c3_35_0 : (([268443906, 268443920] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_1 : (([268443921, 268444160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_2 : (([268444161, 268500992] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_3 : (([268500993, 268500994] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_4 : (([268500995, 268501008] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_5 : (([268501009, 268501010] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_6 : (([268501011, 268501024] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_7 : (([268501025, 268501026] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_8 : (([268501248, 268501249] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_9 : (([268501250, 268501251] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_10 : (([268501264, 268501265] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_11 : (([268501266, 268501280] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_12 : (([268501281, 268501504] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_13 : (([268501505, 268501506] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_14 : (([268501520, 268501521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35_15 : (([268501760, 268501761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_35 : d2c3Map_ks35.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_35_0 slice_d2c3_35_1) (allJoin slice_d2c3_35_2 slice_d2c3_35_3)) (allJoin (allJoin slice_d2c3_35_4 slice_d2c3_35_5) (allJoin slice_d2c3_35_6 slice_d2c3_35_7))) (allJoin (allJoin (allJoin slice_d2c3_35_8 slice_d2c3_35_9) (allJoin slice_d2c3_35_10 slice_d2c3_35_11)) (allJoin (allJoin slice_d2c3_35_12 slice_d2c3_35_13) (allJoin slice_d2c3_35_14 slice_d2c3_35_15))))

private theorem slice_d2c3_36_0 : (([268505088, 268505089] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_1 : (([268505090, 268505091] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_2 : (([268505104, 268505105] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_3 : (([268505106, 268505120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_4 : (([268505121, 268505344] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_5 : (([268505345, 268505346] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_6 : (([268505360, 268505361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_7 : (([268505376, 268505600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_8 : (([268505601, 268505616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_9 : (([268505856, 268509184] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_10 : (([268509185, 268509186] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_11 : (([268509200, 268509201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_12 : (([268509440, 268509441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_13 : (([268509456, 268509696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_14 : (([268566528, 268566529] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36_15 : (([268566530, 268566531] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_36 : d2c3Map_ks36.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_36_0 slice_d2c3_36_1) (allJoin slice_d2c3_36_2 slice_d2c3_36_3)) (allJoin (allJoin slice_d2c3_36_4 slice_d2c3_36_5) (allJoin slice_d2c3_36_6 slice_d2c3_36_7))) (allJoin (allJoin (allJoin slice_d2c3_36_8 slice_d2c3_36_9) (allJoin slice_d2c3_36_10 slice_d2c3_36_11)) (allJoin (allJoin slice_d2c3_36_12 slice_d2c3_36_13) (allJoin slice_d2c3_36_14 slice_d2c3_36_15))))

private theorem slice_d2c3_37_0 : (([268566544, 268566545] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_1 : (([268566546, 268566784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_2 : (([268566785, 268566786] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_3 : (([268566800, 268566801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_4 : (([268567040, 268567041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_5 : (([268567056, 268567296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_6 : (([268570624, 268570625] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_7 : (([268570626, 268570640] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_8 : (([268570641, 268570880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_9 : (([268570881, 268570896] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_10 : (([268571136, 268574720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_11 : (([268574721, 268574976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_12 : (([268632064, 268632065] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_13 : (([268632066, 268632320] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_14 : (([268632321, 268632576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37_15 : (([268636160, 268636161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_37 : d2c3Map_ks37.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_37_0 slice_d2c3_37_1) (allJoin slice_d2c3_37_2 slice_d2c3_37_3)) (allJoin (allJoin slice_d2c3_37_4 slice_d2c3_37_5) (allJoin slice_d2c3_37_6 slice_d2c3_37_7))) (allJoin (allJoin (allJoin slice_d2c3_37_8 slice_d2c3_37_9) (allJoin slice_d2c3_37_10 slice_d2c3_37_11)) (allJoin (allJoin slice_d2c3_37_12 slice_d2c3_37_13) (allJoin slice_d2c3_37_14 slice_d2c3_37_15))))

private theorem slice_d2c3_38_0 : (([268636416, 269484032] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_1 : (([269484033, 269484034] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_2 : (([269484035, 269484048] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_3 : (([269484049, 269484050] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_4 : (([269484051, 269484064] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_5 : (([269484065, 269484066] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_6 : (([269484080, 269484081] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_7 : (([269484288, 269484289] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_8 : (([269484290, 269484291] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_9 : (([269484304, 269484305] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_10 : (([269484306, 269484320] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_11 : (([269484321, 269484544] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_12 : (([269484545, 269484546] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_13 : (([269484560, 269484561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_14 : (([269488128, 269488129] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38_15 : (([269488130, 269488131] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_38 : d2c3Map_ks38.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_38_0 slice_d2c3_38_1) (allJoin slice_d2c3_38_2 slice_d2c3_38_3)) (allJoin (allJoin slice_d2c3_38_4 slice_d2c3_38_5) (allJoin slice_d2c3_38_6 slice_d2c3_38_7))) (allJoin (allJoin (allJoin slice_d2c3_38_8 slice_d2c3_38_9) (allJoin slice_d2c3_38_10 slice_d2c3_38_11)) (allJoin (allJoin slice_d2c3_38_12 slice_d2c3_38_13) (allJoin slice_d2c3_38_14 slice_d2c3_38_15))))

private theorem slice_d2c3_39_0 : (([269488144, 269488145] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_1 : (([269488146, 269488160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_2 : (([269488161, 269488176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_3 : (([269488384, 269488385] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_4 : (([269488386, 269488400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_5 : (([269488401, 269488416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_6 : (([269488640, 269488641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_7 : (([269488656, 269492224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_8 : (([269492225, 269492226] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_9 : (([269492240, 269492241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_10 : (([269492256, 269492480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_11 : (([269492481, 269492496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_12 : (([269549568, 269549569] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_13 : (([269549570, 269549571] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_14 : (([269549584, 269549585] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39_15 : (([269549586, 269549600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_39 : d2c3Map_ks39.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_39_0 slice_d2c3_39_1) (allJoin slice_d2c3_39_2 slice_d2c3_39_3)) (allJoin (allJoin slice_d2c3_39_4 slice_d2c3_39_5) (allJoin slice_d2c3_39_6 slice_d2c3_39_7))) (allJoin (allJoin (allJoin slice_d2c3_39_8 slice_d2c3_39_9) (allJoin slice_d2c3_39_10 slice_d2c3_39_11)) (allJoin (allJoin slice_d2c3_39_12 slice_d2c3_39_13) (allJoin slice_d2c3_39_14 slice_d2c3_39_15))))

private theorem slice_d2c3_40_0 : (([269549601, 269549824] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_1 : (([269549825, 269549826] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_2 : (([269549840, 269549841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_3 : (([269549856, 269550080] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_4 : (([269550081, 269550096] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_5 : (([269553664, 269553665] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_6 : (([269553666, 269553680] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_7 : (([269553681, 269553696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_8 : (([269553920, 269553921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_9 : (([269553936, 269554176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_10 : (([269557760, 269557761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_11 : (([269557776, 269558016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_12 : (([269615104, 269615105] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_13 : (([269615106, 269615120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_14 : (([269615121, 269615360] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40_15 : (([269615361, 269615376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_40 : d2c3Map_ks40.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_40_0 slice_d2c3_40_1) (allJoin slice_d2c3_40_2 slice_d2c3_40_3)) (allJoin (allJoin slice_d2c3_40_4 slice_d2c3_40_5) (allJoin slice_d2c3_40_6 slice_d2c3_40_7))) (allJoin (allJoin (allJoin slice_d2c3_40_8 slice_d2c3_40_9) (allJoin slice_d2c3_40_10 slice_d2c3_40_11)) (allJoin (allJoin slice_d2c3_40_12 slice_d2c3_40_13) (allJoin slice_d2c3_40_14 slice_d2c3_40_15))))

private theorem slice_d2c3_41_0 : (([269615616, 269619200] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_1 : (([269619201, 269619216] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_2 : (([269619456, 269623296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_3 : (([269680640, 269680641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_4 : (([269680896, 269684736] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_5 : (([270532608, 270532609] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_6 : (([270532610, 270532624] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_7 : (([270532625, 270532626] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_8 : (([270532640, 270532641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_9 : (([270532864, 270532865] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_10 : (([270532866, 270532880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_11 : (([270532881, 270536704] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_12 : (([270536705, 270536706] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_13 : (([270536720, 270536721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_14 : (([270536736, 270536960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41_15 : (([270536961, 270536976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_41 : d2c3Map_ks41.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_41_0 slice_d2c3_41_1) (allJoin slice_d2c3_41_2 slice_d2c3_41_3)) (allJoin (allJoin slice_d2c3_41_4 slice_d2c3_41_5) (allJoin slice_d2c3_41_6 slice_d2c3_41_7))) (allJoin (allJoin (allJoin slice_d2c3_41_8 slice_d2c3_41_9) (allJoin slice_d2c3_41_10 slice_d2c3_41_11)) (allJoin (allJoin slice_d2c3_41_12 slice_d2c3_41_13) (allJoin slice_d2c3_41_14 slice_d2c3_41_15))))

private theorem slice_d2c3_42_0 : (([270540800, 270540801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_1 : (([270540816, 270598144] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_2 : (([270598145, 270598146] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_3 : (([270598160, 270598161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_4 : (([270598400, 270598401] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_5 : (([270598416, 270602240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_6 : (([270602241, 270602256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_7 : (([270602496, 270606336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_8 : (([270663680, 270663681] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_9 : (([270663936, 270667776] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_10 : (([285212672, 285212673] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_11 : (([285212674, 285212688] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_12 : (([285212689, 285212690] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_13 : (([285212704, 285212705] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_14 : (([285212706, 285212720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42_15 : (([285212721, 285212928] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_42 : d2c3Map_ks42.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_42_0 slice_d2c3_42_1) (allJoin slice_d2c3_42_2 slice_d2c3_42_3)) (allJoin (allJoin slice_d2c3_42_4 slice_d2c3_42_5) (allJoin slice_d2c3_42_6 slice_d2c3_42_7))) (allJoin (allJoin (allJoin slice_d2c3_42_8 slice_d2c3_42_9) (allJoin slice_d2c3_42_10 slice_d2c3_42_11)) (allJoin (allJoin slice_d2c3_42_12 slice_d2c3_42_13) (allJoin slice_d2c3_42_14 slice_d2c3_42_15))))

private theorem slice_d2c3_43_0 : (([285212929, 285212930] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_1 : (([285212944, 285212945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_2 : (([285212946, 285212960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_3 : (([285212961, 285213184] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_4 : (([285213185, 285213186] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_5 : (([285213200, 285213201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_6 : (([285213440, 285213441] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_7 : (([285216768, 285216769] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_8 : (([285216770, 285216784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_9 : (([285216785, 285216786] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_10 : (([285216800, 285216801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_11 : (([285216816, 285217024] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_12 : (([285217025, 285217026] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_13 : (([285217040, 285217041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_14 : (([285217056, 285217280] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43_15 : (([285217281, 285217296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_43 : d2c3Map_ks43.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_43_0 slice_d2c3_43_1) (allJoin slice_d2c3_43_2 slice_d2c3_43_3)) (allJoin (allJoin slice_d2c3_43_4 slice_d2c3_43_5) (allJoin slice_d2c3_43_6 slice_d2c3_43_7))) (allJoin (allJoin (allJoin slice_d2c3_43_8 slice_d2c3_43_9) (allJoin slice_d2c3_43_10 slice_d2c3_43_11)) (allJoin (allJoin slice_d2c3_43_12 slice_d2c3_43_13) (allJoin slice_d2c3_43_14 slice_d2c3_43_15))))

private theorem slice_d2c3_44_0 : (([285217536, 285220864] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_1 : (([285220865, 285220880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_2 : (([285220881, 285220896] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_3 : (([285221120, 285221121] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_4 : (([285221136, 285221376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_5 : (([285278208, 285278209] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_6 : (([285278210, 285278224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_7 : (([285278225, 285278226] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_8 : (([285278240, 285278241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_9 : (([285278464, 285278465] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_10 : (([285278466, 285278480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_11 : (([285278481, 285278496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_12 : (([285278720, 285278721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_13 : (([285278736, 285278976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_14 : (([285282304, 285282305] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44_15 : (([285282306, 285282320] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_44 : d2c3Map_ks44.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_44_0 slice_d2c3_44_1) (allJoin slice_d2c3_44_2 slice_d2c3_44_3)) (allJoin (allJoin slice_d2c3_44_4 slice_d2c3_44_5) (allJoin slice_d2c3_44_6 slice_d2c3_44_7))) (allJoin (allJoin (allJoin slice_d2c3_44_8 slice_d2c3_44_9) (allJoin slice_d2c3_44_10 slice_d2c3_44_11)) (allJoin (allJoin slice_d2c3_44_12 slice_d2c3_44_13) (allJoin slice_d2c3_44_14 slice_d2c3_44_15))))

private theorem slice_d2c3_45_0 : (([285282321, 285282336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_1 : (([285282560, 285282561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_2 : (([285282576, 285282816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_3 : (([285286400, 285286401] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_4 : (([285286416, 285286656] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_5 : (([285343744, 285343745] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_6 : (([285343746, 285343760] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_7 : (([285343761, 285344000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_8 : (([285344001, 285344016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_9 : (([285344256, 285347840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_10 : (([285347841, 285347856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_11 : (([285348096, 286261248] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_12 : (([286261249, 286261250] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_13 : (([286261264, 286261265] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_14 : (([286261266, 286261280] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45_15 : (([286261281, 286261296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_45 : d2c3Map_ks45.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_45_0 slice_d2c3_45_1) (allJoin slice_d2c3_45_2 slice_d2c3_45_3)) (allJoin (allJoin slice_d2c3_45_4 slice_d2c3_45_5) (allJoin slice_d2c3_45_6 slice_d2c3_45_7))) (allJoin (allJoin (allJoin slice_d2c3_45_8 slice_d2c3_45_9) (allJoin slice_d2c3_45_10 slice_d2c3_45_11)) (allJoin (allJoin slice_d2c3_45_12 slice_d2c3_45_13) (allJoin slice_d2c3_45_14 slice_d2c3_45_15))))

private theorem slice_d2c3_46_0 : (([286261504, 286261505] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_1 : (([286261506, 286261520] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_2 : (([286261521, 286261536] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_3 : (([286261760, 286261761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_4 : (([286261776, 286265344] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_5 : (([286265345, 286265346] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_6 : (([286265360, 286265361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_7 : (([286265376, 286265600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_8 : (([286265601, 286265616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_9 : (([286265856, 286269440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_10 : (([286269441, 286269456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_11 : (([286269696, 286326784] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_12 : (([286326785, 286326786] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_13 : (([286326800, 286326801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_14 : (([286326816, 286327040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46_15 : (([286327041, 286327056] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_46 : d2c3Map_ks46.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_46_0 slice_d2c3_46_1) (allJoin slice_d2c3_46_2 slice_d2c3_46_3)) (allJoin (allJoin slice_d2c3_46_4 slice_d2c3_46_5) (allJoin slice_d2c3_46_6 slice_d2c3_46_7))) (allJoin (allJoin (allJoin slice_d2c3_46_8 slice_d2c3_46_9) (allJoin slice_d2c3_46_10 slice_d2c3_46_11)) (allJoin (allJoin slice_d2c3_46_12 slice_d2c3_46_13) (allJoin slice_d2c3_46_14 slice_d2c3_46_15))))

private theorem slice_d2c3_47_0 : (([286327296, 286330880] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_1 : (([286330881, 286330896] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_2 : (([286331136, 286334976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_3 : (([286392320, 286392321] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_4 : (([286392336, 286392576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_5 : (([286396416, 287309824] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_6 : (([287309825, 287309840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_7 : (([287309841, 287309856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_8 : (([287310080, 287310081] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_9 : (([287310096, 287313920] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_10 : (([287313921, 287313936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_11 : (([287314176, 287318016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_12 : (([287375360, 287375361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_13 : (([287375376, 287375616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_14 : (([287379456, 301989888] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47_15 : (([301989889, 301989904] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_47 : d2c3Map_ks47.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_47_0 slice_d2c3_47_1) (allJoin slice_d2c3_47_2 slice_d2c3_47_3)) (allJoin (allJoin slice_d2c3_47_4 slice_d2c3_47_5) (allJoin slice_d2c3_47_6 slice_d2c3_47_7))) (allJoin (allJoin (allJoin slice_d2c3_47_8 slice_d2c3_47_9) (allJoin slice_d2c3_47_10 slice_d2c3_47_11)) (allJoin (allJoin slice_d2c3_47_12 slice_d2c3_47_13) (allJoin slice_d2c3_47_14 slice_d2c3_47_15))))

private theorem slice_d2c3_48_0 : (([301989905, 301989920] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_1 : (([301989921, 301989936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_2 : (([301990144, 301990145] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_3 : (([301990160, 301990161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_4 : (([301990176, 301990400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_5 : (([301990401, 301990416] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_6 : (([301990656, 301993984] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_7 : (([301993985, 301994000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_8 : (([301994001, 301994016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_9 : (([301994240, 301994241] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_10 : (([301994256, 301994496] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_11 : (([301998080, 301998096] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_12 : (([301998336, 302055424] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_13 : (([302055425, 302055440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_14 : (([302055441, 302055456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48_15 : (([302055680, 302055681] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_48 : d2c3Map_ks48.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_48_0 slice_d2c3_48_1) (allJoin slice_d2c3_48_2 slice_d2c3_48_3)) (allJoin (allJoin slice_d2c3_48_4 slice_d2c3_48_5) (allJoin slice_d2c3_48_6 slice_d2c3_48_7))) (allJoin (allJoin (allJoin slice_d2c3_48_8 slice_d2c3_48_9) (allJoin slice_d2c3_48_10 slice_d2c3_48_11)) (allJoin (allJoin slice_d2c3_48_12 slice_d2c3_48_13) (allJoin slice_d2c3_48_14 slice_d2c3_48_15))))

private theorem slice_d2c3_49_0 : (([302055696, 302055936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_1 : (([302059520, 302059521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_2 : (([302059536, 302059776] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_3 : (([303038464, 303038465] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_4 : (([303038480, 303038481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_5 : (([303038496, 303038720] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_6 : (([303038721, 303038736] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_7 : (([303038976, 303042560] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_8 : (([303042561, 303042576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_9 : (([303042816, 303046656] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_10 : (([303104000, 303104001] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_11 : (([303104016, 303104256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_12 : (([303108096, 304087040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_13 : (([304087056, 304087296] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_14 : (([304091136, 318767104] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49_15 : (([318767120, 318767136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_49 : d2c3Map_ks49.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_49_0 slice_d2c3_49_1) (allJoin slice_d2c3_49_2 slice_d2c3_49_3)) (allJoin (allJoin slice_d2c3_49_4 slice_d2c3_49_5) (allJoin slice_d2c3_49_6 slice_d2c3_49_7))) (allJoin (allJoin (allJoin slice_d2c3_49_8 slice_d2c3_49_9) (allJoin slice_d2c3_49_10 slice_d2c3_49_11)) (allJoin (allJoin slice_d2c3_49_12 slice_d2c3_49_13) (allJoin slice_d2c3_49_14 slice_d2c3_49_15))))

private theorem slice_d2c3_50_0 : (([318767360, 318767376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_1 : (([318767616, 318771200] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_2 : (([318771216, 318771456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_3 : (([319815680, 319815696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_4 : (([319815936, 319819776] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_5 : (([536870912, 536870913] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_6 : (([536870914, 536870915] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_7 : (([536870928, 536870929] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_8 : (([536870930, 536870931] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_9 : (([536870944, 536870945] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_10 : (([536870946, 536870960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_11 : (([536870961, 536871168] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_12 : (([536871169, 536871170] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_13 : (([536871171, 536871184] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_14 : (([536871185, 536871186] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50_15 : (([536871200, 536871201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_50 : d2c3Map_ks50.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_50_0 slice_d2c3_50_1) (allJoin slice_d2c3_50_2 slice_d2c3_50_3)) (allJoin (allJoin slice_d2c3_50_4 slice_d2c3_50_5) (allJoin slice_d2c3_50_6 slice_d2c3_50_7))) (allJoin (allJoin (allJoin slice_d2c3_50_8 slice_d2c3_50_9) (allJoin slice_d2c3_50_10 slice_d2c3_50_11)) (allJoin (allJoin slice_d2c3_50_12 slice_d2c3_50_13) (allJoin slice_d2c3_50_14 slice_d2c3_50_15))))

private theorem slice_d2c3_51_0 : (([536871424, 536871425] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_1 : (([536871426, 536871440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_2 : (([536871441, 536871680] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_3 : (([536871681, 536875008] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_4 : (([536875009, 536875010] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_5 : (([536875024, 536875025] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_6 : (([536875026, 536875040] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_7 : (([536875041, 536875264] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_8 : (([536875265, 536875266] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_9 : (([536875280, 536875281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_10 : (([536875520, 536875521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_11 : (([536936448, 536936449] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_12 : (([536936450, 536936451] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_13 : (([536936464, 536936465] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_14 : (([536936466, 536936480] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51_15 : (([536936481, 536936704] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_51 : d2c3Map_ks51.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_51_0 slice_d2c3_51_1) (allJoin slice_d2c3_51_2 slice_d2c3_51_3)) (allJoin (allJoin slice_d2c3_51_4 slice_d2c3_51_5) (allJoin slice_d2c3_51_6 slice_d2c3_51_7))) (allJoin (allJoin (allJoin slice_d2c3_51_8 slice_d2c3_51_9) (allJoin slice_d2c3_51_10 slice_d2c3_51_11)) (allJoin (allJoin slice_d2c3_51_12 slice_d2c3_51_13) (allJoin slice_d2c3_51_14 slice_d2c3_51_15))))

private theorem slice_d2c3_52_0 : (([536936705, 536936706] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_1 : (([536936720, 536936721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_2 : (([536936736, 536936960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_3 : (([536936961, 536936976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_4 : (([536937216, 536940544] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_5 : (([536940545, 536940546] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_6 : (([536940560, 536940561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_7 : (([536940800, 536940801] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_8 : (([536940816, 536941056] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_9 : (([537001984, 537001985] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_10 : (([537001986, 537002000] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_11 : (([537002001, 537002240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_12 : (([537002241, 537002256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_13 : (([537002496, 537006080] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_14 : (([537006081, 537006336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52_15 : (([537067520, 537067521] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_52 : d2c3Map_ks52.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_52_0 slice_d2c3_52_1) (allJoin slice_d2c3_52_2 slice_d2c3_52_3)) (allJoin (allJoin slice_d2c3_52_4 slice_d2c3_52_5) (allJoin slice_d2c3_52_6 slice_d2c3_52_7))) (allJoin (allJoin (allJoin slice_d2c3_52_8 slice_d2c3_52_9) (allJoin slice_d2c3_52_10 slice_d2c3_52_11)) (allJoin (allJoin slice_d2c3_52_12 slice_d2c3_52_13) (allJoin slice_d2c3_52_14 slice_d2c3_52_15))))

private theorem slice_d2c3_53_0 : (([537067776, 537919488] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_1 : (([537919489, 537919490] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_2 : (([537919504, 537919505] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_3 : (([537919506, 537919520] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_4 : (([537919521, 537919744] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_5 : (([537919745, 537919746] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_6 : (([537919760, 537919761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_7 : (([537920000, 537920001] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_8 : (([537923584, 537923585] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_9 : (([537923586, 537923600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_10 : (([537923601, 537923616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_11 : (([537923840, 537923841] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_12 : (([537923856, 537985024] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_13 : (([537985025, 537985026] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_14 : (([537985040, 537985041] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53_15 : (([537985280, 537985281] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_53 : d2c3Map_ks53.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_53_0 slice_d2c3_53_1) (allJoin slice_d2c3_53_2 slice_d2c3_53_3)) (allJoin (allJoin slice_d2c3_53_4 slice_d2c3_53_5) (allJoin slice_d2c3_53_6 slice_d2c3_53_7))) (allJoin (allJoin (allJoin slice_d2c3_53_8 slice_d2c3_53_9) (allJoin slice_d2c3_53_10 slice_d2c3_53_11)) (allJoin (allJoin slice_d2c3_53_12 slice_d2c3_53_13) (allJoin slice_d2c3_53_14 slice_d2c3_53_15))))

private theorem slice_d2c3_54_0 : (([537985296, 537985536] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_1 : (([537989120, 537989121] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_2 : (([537989136, 537989376] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_3 : (([538050560, 538050561] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_4 : (([538050816, 538054656] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_5 : (([553648128, 553648129] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_6 : (([553648130, 553648144] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_7 : (([553648145, 553648146] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_8 : (([553648160, 553648161] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_9 : (([553648176, 553648384] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_10 : (([553648385, 553648386] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_11 : (([553648400, 553648401] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_12 : (([553648416, 553648640] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_13 : (([553648641, 553648656] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_14 : (([553648896, 553652224] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54_15 : (([553652225, 553652240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_54 : d2c3Map_ks54.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_54_0 slice_d2c3_54_1) (allJoin slice_d2c3_54_2 slice_d2c3_54_3)) (allJoin (allJoin slice_d2c3_54_4 slice_d2c3_54_5) (allJoin slice_d2c3_54_6 slice_d2c3_54_7))) (allJoin (allJoin (allJoin slice_d2c3_54_8 slice_d2c3_54_9) (allJoin slice_d2c3_54_10 slice_d2c3_54_11)) (allJoin (allJoin slice_d2c3_54_12 slice_d2c3_54_13) (allJoin slice_d2c3_54_14 slice_d2c3_54_15))))

private theorem slice_d2c3_55_0 : (([553652241, 553652256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_1 : (([553652480, 553652481] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_2 : (([553652496, 553652736] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_3 : (([553713664, 553713665] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_4 : (([553713666, 553713680] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_5 : (([553713681, 553713696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_6 : (([553713920, 553713921] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_7 : (([553713936, 553714176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_8 : (([553717760, 553717761] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_9 : (([553717776, 553718016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_10 : (([553779200, 553779201] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_11 : (([553779216, 553779456] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_12 : (([554696704, 554696705] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_13 : (([554696720, 554696721] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_14 : (([554696736, 554696960] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55_15 : (([554696961, 554696976] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_55 : d2c3Map_ks55.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_55_0 slice_d2c3_55_1) (allJoin slice_d2c3_55_2 slice_d2c3_55_3)) (allJoin (allJoin slice_d2c3_55_4 slice_d2c3_55_5) (allJoin slice_d2c3_55_6 slice_d2c3_55_7))) (allJoin (allJoin (allJoin slice_d2c3_55_8 slice_d2c3_55_9) (allJoin slice_d2c3_55_10 slice_d2c3_55_11)) (allJoin (allJoin slice_d2c3_55_12 slice_d2c3_55_13) (allJoin slice_d2c3_55_14 slice_d2c3_55_15))))

private theorem slice_d2c3_56_0 : (([554697216, 554700800] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_1 : (([554700801, 554700816] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_2 : (([554701056, 554762240] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_3 : (([554762241, 554762256] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_4 : (([554762496, 554766336] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_5 : (([570425344, 570425345] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_6 : (([570425360, 570425361] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_7 : (([570425376, 570425600] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_8 : (([570425601, 570425616] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_9 : (([570425856, 570429440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_10 : (([570429456, 570429696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_11 : (([570490880, 570490881] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_12 : (([570490896, 570491136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_13 : (([571473920, 571473936] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_14 : (([571474176, 571478016] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56_15 : (([587202560, 587202576] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_56 : d2c3Map_ks56.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_56_0 slice_d2c3_56_1) (allJoin slice_d2c3_56_2 slice_d2c3_56_3)) (allJoin (allJoin slice_d2c3_56_4 slice_d2c3_56_5) (allJoin slice_d2c3_56_6 slice_d2c3_56_7))) (allJoin (allJoin (allJoin slice_d2c3_56_8 slice_d2c3_56_9) (allJoin slice_d2c3_56_10 slice_d2c3_56_11)) (allJoin (allJoin slice_d2c3_56_12 slice_d2c3_56_13) (allJoin slice_d2c3_56_14 slice_d2c3_56_15))))

private theorem slice_d2c3_57_0 : (([587202816, 805306368] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_1 : (([805306369, 805306370] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_2 : (([805306384, 805306385] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_3 : (([805306386, 805306400] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_4 : (([805306401, 805306624] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_5 : (([805306625, 805306626] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_6 : (([805306640, 805306641] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_7 : (([805306880, 805306881] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_8 : (([805371904, 805371905] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_9 : (([805371906, 805371920] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_10 : (([805371921, 805372160] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_11 : (([805372161, 805372176] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_12 : (([805372416, 805437440] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_13 : (([805437441, 805437696] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_14 : (([822083584, 822083585] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57_15 : (([822083600, 822083601] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_57 : d2c3Map_ks57.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_d2c3_57_0 slice_d2c3_57_1) (allJoin slice_d2c3_57_2 slice_d2c3_57_3)) (allJoin (allJoin slice_d2c3_57_4 slice_d2c3_57_5) (allJoin slice_d2c3_57_6 slice_d2c3_57_7))) (allJoin (allJoin (allJoin slice_d2c3_57_8 slice_d2c3_57_9) (allJoin slice_d2c3_57_10 slice_d2c3_57_11)) (allJoin (allJoin slice_d2c3_57_12 slice_d2c3_57_13) (allJoin slice_d2c3_57_14 slice_d2c3_57_15))))

private theorem slice_d2c3_58_0 : (([822083616, 822083840] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58_1 : (([822083841, 822083856] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58_2 : (([822084096, 822149120] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58_3 : (([822149121, 822149136] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58_4 : (([822149376, 838860800] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58_5 : (([838860816, 838861056] : List Nat).all (sliceCheck c3Blocks d2Map d2c3Map)) = true := by decide +kernel

private theorem slice_d2c3_58 : d2c3Map_ks58.all (sliceCheck c3Blocks d2Map d2c3Map) = true :=
  (allJoin (allJoin slice_d2c3_58_0 (allJoin slice_d2c3_58_1 slice_d2c3_58_2)) (allJoin slice_d2c3_58_3 (allJoin slice_d2c3_58_4 slice_d2c3_58_5)))

theorem d2c3_slices : ∀ k v, d2c3Map.lookup k = some v → v = cauchyMapAt8 k c3Blocks d2Map :=
  slicesOfCheck d2c3Map_keys_eq (allJoin (allJoin (allJoin (allJoin (allJoin slice_d2c3_0 (allJoin slice_d2c3_1 slice_d2c3_2)) (allJoin (allJoin slice_d2c3_3 slice_d2c3_4) (allJoin slice_d2c3_5 slice_d2c3_6))) (allJoin (allJoin slice_d2c3_7 (allJoin slice_d2c3_8 slice_d2c3_9)) (allJoin (allJoin slice_d2c3_10 slice_d2c3_11) (allJoin slice_d2c3_12 slice_d2c3_13)))) (allJoin (allJoin (allJoin slice_d2c3_14 (allJoin slice_d2c3_15 slice_d2c3_16)) (allJoin (allJoin slice_d2c3_17 slice_d2c3_18) (allJoin slice_d2c3_19 slice_d2c3_20))) (allJoin (allJoin (allJoin slice_d2c3_21 slice_d2c3_22) (allJoin slice_d2c3_23 slice_d2c3_24)) (allJoin (allJoin slice_d2c3_25 slice_d2c3_26) (allJoin slice_d2c3_27 slice_d2c3_28))))) (allJoin (allJoin (allJoin (allJoin slice_d2c3_29 (allJoin slice_d2c3_30 slice_d2c3_31)) (allJoin (allJoin slice_d2c3_32 slice_d2c3_33) (allJoin slice_d2c3_34 slice_d2c3_35))) (allJoin (allJoin (allJoin slice_d2c3_36 slice_d2c3_37) (allJoin slice_d2c3_38 slice_d2c3_39)) (allJoin (allJoin slice_d2c3_40 slice_d2c3_41) (allJoin slice_d2c3_42 slice_d2c3_43)))) (allJoin (allJoin (allJoin slice_d2c3_44 (allJoin slice_d2c3_45 slice_d2c3_46)) (allJoin (allJoin slice_d2c3_47 slice_d2c3_48) (allJoin slice_d2c3_49 slice_d2c3_50))) (allJoin (allJoin (allJoin slice_d2c3_51 slice_d2c3_52) (allJoin slice_d2c3_53 slice_d2c3_54)) (allJoin (allJoin slice_d2c3_55 slice_d2c3_56) (allJoin slice_d2c3_57 slice_d2c3_58))))))

private theorem slice_negD2c2_0_0 : (([0, 1] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_1 : (([2, 3] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_2 : (([16, 17] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_3 : (([18, 19] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_4 : (([32, 33] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_5 : (([34, 35] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_6 : (([48, 49] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_7 : (([50, 256] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_8 : (([257, 258] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_9 : (([259, 272] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_10 : (([273, 274] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_11 : (([275, 288] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_12 : (([289, 290] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_13 : (([512, 513] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_14 : (([514, 515] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0_15 : (([528, 529] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_0 : negD2c2Map_ks0.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_0_0 slice_negD2c2_0_1) (allJoin slice_negD2c2_0_2 slice_negD2c2_0_3)) (allJoin (allJoin slice_negD2c2_0_4 slice_negD2c2_0_5) (allJoin slice_negD2c2_0_6 slice_negD2c2_0_7))) (allJoin (allJoin (allJoin slice_negD2c2_0_8 slice_negD2c2_0_9) (allJoin slice_negD2c2_0_10 slice_negD2c2_0_11)) (allJoin (allJoin slice_negD2c2_0_12 slice_negD2c2_0_13) (allJoin slice_negD2c2_0_14 slice_negD2c2_0_15))))

private theorem slice_negD2c2_1_0 : (([530, 768] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_1 : (([769, 770] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_2 : (([4096, 4097] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_3 : (([4098, 4099] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_4 : (([4112, 4113] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_5 : (([4114, 4115] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_6 : (([4128, 4129] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_7 : (([4130, 4144] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_8 : (([4145, 4352] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_9 : (([4353, 4354] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_10 : (([4355, 4368] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_11 : (([4369, 4370] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_12 : (([4384, 4385] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_13 : (([4608, 4609] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_14 : (([4610, 4624] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1_15 : (([4625, 4864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_1 : negD2c2Map_ks1.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_1_0 slice_negD2c2_1_1) (allJoin slice_negD2c2_1_2 slice_negD2c2_1_3)) (allJoin (allJoin slice_negD2c2_1_4 slice_negD2c2_1_5) (allJoin slice_negD2c2_1_6 slice_negD2c2_1_7))) (allJoin (allJoin (allJoin slice_negD2c2_1_8 slice_negD2c2_1_9) (allJoin slice_negD2c2_1_10 slice_negD2c2_1_11)) (allJoin (allJoin slice_negD2c2_1_12 slice_negD2c2_1_13) (allJoin slice_negD2c2_1_14 slice_negD2c2_1_15))))

private theorem slice_negD2c2_2_0 : (([4865, 8192] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_1 : (([8193, 8194] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_2 : (([8195, 8208] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_3 : (([8209, 8210] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_4 : (([8224, 8225] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_5 : (([8240, 8448] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_6 : (([8449, 8450] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_7 : (([8464, 8465] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_8 : (([8480, 8704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_9 : (([8705, 8720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_10 : (([8960, 12288] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_11 : (([12289, 12290] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_12 : (([12304, 12305] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_13 : (([12320, 12544] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_14 : (([12545, 12560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2_15 : (([12800, 65536] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_2 : negD2c2Map_ks2.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_2_0 slice_negD2c2_2_1) (allJoin slice_negD2c2_2_2 slice_negD2c2_2_3)) (allJoin (allJoin slice_negD2c2_2_4 slice_negD2c2_2_5) (allJoin slice_negD2c2_2_6 slice_negD2c2_2_7))) (allJoin (allJoin (allJoin slice_negD2c2_2_8 slice_negD2c2_2_9) (allJoin slice_negD2c2_2_10 slice_negD2c2_2_11)) (allJoin (allJoin slice_negD2c2_2_12 slice_negD2c2_2_13) (allJoin slice_negD2c2_2_14 slice_negD2c2_2_15))))

private theorem slice_negD2c2_3_0 : (([65537, 65538] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_1 : (([65539, 65552] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_2 : (([65553, 65554] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_3 : (([65555, 65568] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_4 : (([65569, 65570] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_5 : (([65792, 65793] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_6 : (([65794, 65795] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_7 : (([65808, 65809] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_8 : (([65810, 65824] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_9 : (([65825, 66048] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_10 : (([66049, 66050] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_11 : (([66064, 66065] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_12 : (([66304, 66305] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_13 : (([69632, 69633] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_14 : (([69634, 69635] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3_15 : (([69648, 69649] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_3 : negD2c2Map_ks3.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_3_0 slice_negD2c2_3_1) (allJoin slice_negD2c2_3_2 slice_negD2c2_3_3)) (allJoin (allJoin slice_negD2c2_3_4 slice_negD2c2_3_5) (allJoin slice_negD2c2_3_6 slice_negD2c2_3_7))) (allJoin (allJoin (allJoin slice_negD2c2_3_8 slice_negD2c2_3_9) (allJoin slice_negD2c2_3_10 slice_negD2c2_3_11)) (allJoin (allJoin slice_negD2c2_3_12 slice_negD2c2_3_13) (allJoin slice_negD2c2_3_14 slice_negD2c2_3_15))))

private theorem slice_negD2c2_4_0 : (([69650, 69664] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_1 : (([69665, 69888] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_2 : (([69889, 69890] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_3 : (([69904, 69905] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_4 : (([69920, 70144] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_5 : (([70145, 70160] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_6 : (([70400, 73728] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_7 : (([73729, 73730] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_8 : (([73744, 73745] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_9 : (([73760, 73984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_10 : (([73985, 74000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_11 : (([74240, 77824] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_12 : (([77825, 77840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_13 : (([78080, 131072] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_14 : (([131073, 131074] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4_15 : (([131075, 131088] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_4 : negD2c2Map_ks4.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_4_0 slice_negD2c2_4_1) (allJoin slice_negD2c2_4_2 slice_negD2c2_4_3)) (allJoin (allJoin slice_negD2c2_4_4 slice_negD2c2_4_5) (allJoin slice_negD2c2_4_6 slice_negD2c2_4_7))) (allJoin (allJoin (allJoin slice_negD2c2_4_8 slice_negD2c2_4_9) (allJoin slice_negD2c2_4_10 slice_negD2c2_4_11)) (allJoin (allJoin slice_negD2c2_4_12 slice_negD2c2_4_13) (allJoin slice_negD2c2_4_14 slice_negD2c2_4_15))))

private theorem slice_negD2c2_5_0 : (([131089, 131090] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_1 : (([131328, 131329] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_2 : (([131330, 131344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_3 : (([131345, 131584] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_4 : (([131585, 131600] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_5 : (([131840, 135168] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_6 : (([135169, 135170] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_7 : (([135184, 135185] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_8 : (([135424, 135425] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_9 : (([135440, 135680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_10 : (([139264, 139265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_11 : (([139280, 139520] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_12 : (([143360, 196608] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_13 : (([196609, 196610] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_14 : (([196864, 196865] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5_15 : (([197120, 200704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_5 : negD2c2Map_ks5.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_5_0 slice_negD2c2_5_1) (allJoin slice_negD2c2_5_2 slice_negD2c2_5_3)) (allJoin (allJoin slice_negD2c2_5_4 slice_negD2c2_5_5) (allJoin slice_negD2c2_5_6 slice_negD2c2_5_7))) (allJoin (allJoin (allJoin slice_negD2c2_5_8 slice_negD2c2_5_9) (allJoin slice_negD2c2_5_10 slice_negD2c2_5_11)) (allJoin (allJoin slice_negD2c2_5_12 slice_negD2c2_5_13) (allJoin slice_negD2c2_5_14 slice_negD2c2_5_15))))

private theorem slice_negD2c2_6_0 : (([200705, 200960] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_1 : (([204800, 1048576] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_2 : (([1048577, 1048578] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_3 : (([1048579, 1048592] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_4 : (([1048593, 1048594] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_5 : (([1048595, 1048608] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_6 : (([1048609, 1048610] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_7 : (([1048624, 1048625] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_8 : (([1048832, 1048833] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_9 : (([1048834, 1048835] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_10 : (([1048848, 1048849] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_11 : (([1048850, 1048864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_12 : (([1048865, 1049088] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_13 : (([1049089, 1049090] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_14 : (([1049104, 1049105] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6_15 : (([1052672, 1052673] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_6 : negD2c2Map_ks6.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_6_0 slice_negD2c2_6_1) (allJoin slice_negD2c2_6_2 slice_negD2c2_6_3)) (allJoin (allJoin slice_negD2c2_6_4 slice_negD2c2_6_5) (allJoin slice_negD2c2_6_6 slice_negD2c2_6_7))) (allJoin (allJoin (allJoin slice_negD2c2_6_8 slice_negD2c2_6_9) (allJoin slice_negD2c2_6_10 slice_negD2c2_6_11)) (allJoin (allJoin slice_negD2c2_6_12 slice_negD2c2_6_13) (allJoin slice_negD2c2_6_14 slice_negD2c2_6_15))))

private theorem slice_negD2c2_7_0 : (([1052674, 1052675] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_1 : (([1052688, 1052689] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_2 : (([1052690, 1052704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_3 : (([1052705, 1052720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_4 : (([1052928, 1052929] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_5 : (([1052930, 1052944] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_6 : (([1052945, 1052960] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_7 : (([1053184, 1053185] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_8 : (([1053200, 1056768] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_9 : (([1056769, 1056770] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_10 : (([1056784, 1056785] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_11 : (([1056800, 1057024] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_12 : (([1057025, 1057040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_13 : (([1057280, 1060864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_14 : (([1060865, 1060880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7_15 : (([1061120, 1114112] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_7 : negD2c2Map_ks7.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_7_0 slice_negD2c2_7_1) (allJoin slice_negD2c2_7_2 slice_negD2c2_7_3)) (allJoin (allJoin slice_negD2c2_7_4 slice_negD2c2_7_5) (allJoin slice_negD2c2_7_6 slice_negD2c2_7_7))) (allJoin (allJoin (allJoin slice_negD2c2_7_8 slice_negD2c2_7_9) (allJoin slice_negD2c2_7_10 slice_negD2c2_7_11)) (allJoin (allJoin slice_negD2c2_7_12 slice_negD2c2_7_13) (allJoin slice_negD2c2_7_14 slice_negD2c2_7_15))))

private theorem slice_negD2c2_8_0 : (([1114113, 1114114] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_1 : (([1114115, 1114128] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_2 : (([1114129, 1114130] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_3 : (([1114144, 1114145] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_4 : (([1114368, 1114369] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_5 : (([1114370, 1114384] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_6 : (([1114385, 1114400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_7 : (([1114624, 1114625] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_8 : (([1114640, 1118208] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_9 : (([1118209, 1118210] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_10 : (([1118224, 1118225] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_11 : (([1118240, 1118464] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_12 : (([1118465, 1118480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_13 : (([1118720, 1122304] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_14 : (([1122305, 1122320] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8_15 : (([1122560, 1126400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_8 : negD2c2Map_ks8.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_8_0 slice_negD2c2_8_1) (allJoin slice_negD2c2_8_2 slice_negD2c2_8_3)) (allJoin (allJoin slice_negD2c2_8_4 slice_negD2c2_8_5) (allJoin slice_negD2c2_8_6 slice_negD2c2_8_7))) (allJoin (allJoin (allJoin slice_negD2c2_8_8 slice_negD2c2_8_9) (allJoin slice_negD2c2_8_10 slice_negD2c2_8_11)) (allJoin (allJoin slice_negD2c2_8_12 slice_negD2c2_8_13) (allJoin slice_negD2c2_8_14 slice_negD2c2_8_15))))

private theorem slice_negD2c2_9_0 : (([1179648, 1179649] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_1 : (([1179650, 1179664] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_2 : (([1179665, 1179904] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_3 : (([1179905, 1179920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_4 : (([1180160, 1183744] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_5 : (([1183745, 1183760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_6 : (([1184000, 1187840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_7 : (([1245184, 1245185] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_8 : (([1245440, 1249280] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_9 : (([2097152, 2097153] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_10 : (([2097154, 2097155] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_11 : (([2097168, 2097169] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_12 : (([2097170, 2097184] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_13 : (([2097185, 2097200] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_14 : (([2097408, 2097409] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9_15 : (([2097410, 2097424] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_9 : negD2c2Map_ks9.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_9_0 slice_negD2c2_9_1) (allJoin slice_negD2c2_9_2 slice_negD2c2_9_3)) (allJoin (allJoin slice_negD2c2_9_4 slice_negD2c2_9_5) (allJoin slice_negD2c2_9_6 slice_negD2c2_9_7))) (allJoin (allJoin (allJoin slice_negD2c2_9_8 slice_negD2c2_9_9) (allJoin slice_negD2c2_9_10 slice_negD2c2_9_11)) (allJoin (allJoin slice_negD2c2_9_12 slice_negD2c2_9_13) (allJoin slice_negD2c2_9_14 slice_negD2c2_9_15))))

private theorem slice_negD2c2_10_0 : (([2097425, 2097440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_1 : (([2101248, 2101249] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_2 : (([2101250, 2101264] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_3 : (([2101265, 2101280] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_4 : (([2101504, 2101505] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_5 : (([2101520, 2105344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_6 : (([2105345, 2105360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_7 : (([2105600, 2109440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_8 : (([2162688, 2162689] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_9 : (([2162690, 2162704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_10 : (([2162705, 2162720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_11 : (([2162944, 2162945] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_12 : (([2162960, 2166784] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_13 : (([2166785, 2166800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_14 : (([2167040, 2170880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10_15 : (([2228224, 2228225] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_10 : negD2c2Map_ks10.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_10_0 slice_negD2c2_10_1) (allJoin slice_negD2c2_10_2 slice_negD2c2_10_3)) (allJoin (allJoin slice_negD2c2_10_4 slice_negD2c2_10_5) (allJoin slice_negD2c2_10_6 slice_negD2c2_10_7))) (allJoin (allJoin (allJoin slice_negD2c2_10_8 slice_negD2c2_10_9) (allJoin slice_negD2c2_10_10 slice_negD2c2_10_11)) (allJoin (allJoin slice_negD2c2_10_12 slice_negD2c2_10_13) (allJoin slice_negD2c2_10_14 slice_negD2c2_10_15))))

private theorem slice_negD2c2_11_0 : (([2228240, 2228480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_1 : (([2232320, 2293760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_2 : (([3145728, 3145729] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_3 : (([3145730, 3145744] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_4 : (([3145745, 3145760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_5 : (([3149824, 3149825] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_6 : (([3149840, 3153920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_7 : (([3211264, 3211265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_8 : (([3211280, 3215360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_9 : (([3276800, 16777216] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_10 : (([16777217, 16777218] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_11 : (([16777232, 16777233] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_12 : (([16777234, 16777248] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_13 : (([16777249, 16777250] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_14 : (([16777264, 16777265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11_15 : (([16777472, 16777473] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_11 : negD2c2Map_ks11.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_11_0 slice_negD2c2_11_1) (allJoin slice_negD2c2_11_2 slice_negD2c2_11_3)) (allJoin (allJoin slice_negD2c2_11_4 slice_negD2c2_11_5) (allJoin slice_negD2c2_11_6 slice_negD2c2_11_7))) (allJoin (allJoin (allJoin slice_negD2c2_11_8 slice_negD2c2_11_9) (allJoin slice_negD2c2_11_10 slice_negD2c2_11_11)) (allJoin (allJoin slice_negD2c2_11_12 slice_negD2c2_11_13) (allJoin slice_negD2c2_11_14 slice_negD2c2_11_15))))

private theorem slice_negD2c2_12_0 : (([16777474, 16777488] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_1 : (([16777489, 16777490] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_2 : (([16777504, 16777505] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_3 : (([16777728, 16777729] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_4 : (([16777730, 16777744] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_5 : (([16777745, 16777984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_6 : (([16777985, 16781312] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_7 : (([16781313, 16781314] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_8 : (([16781328, 16781329] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_9 : (([16781330, 16781344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_10 : (([16781345, 16781360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_11 : (([16781568, 16781569] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_12 : (([16781570, 16781584] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_13 : (([16781585, 16781600] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_14 : (([16781824, 16781825] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12_15 : (([16781840, 16782080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_12 : negD2c2Map_ks12.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_12_0 slice_negD2c2_12_1) (allJoin slice_negD2c2_12_2 slice_negD2c2_12_3)) (allJoin (allJoin slice_negD2c2_12_4 slice_negD2c2_12_5) (allJoin slice_negD2c2_12_6 slice_negD2c2_12_7))) (allJoin (allJoin (allJoin slice_negD2c2_12_8 slice_negD2c2_12_9) (allJoin slice_negD2c2_12_10 slice_negD2c2_12_11)) (allJoin (allJoin slice_negD2c2_12_12 slice_negD2c2_12_13) (allJoin slice_negD2c2_12_14 slice_negD2c2_12_15))))

private theorem slice_negD2c2_13_0 : (([16785408, 16785409] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_1 : (([16785410, 16785424] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_2 : (([16785425, 16785440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_3 : (([16785664, 16785665] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_4 : (([16785680, 16785920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_5 : (([16789504, 16789505] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_6 : (([16789520, 16789760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_7 : (([16842752, 16842753] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_8 : (([16842754, 16842768] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_9 : (([16842769, 16842770] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_10 : (([16842784, 16842785] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_11 : (([16843008, 16843009] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_12 : (([16843010, 16843024] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_13 : (([16843025, 16843040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_14 : (([16843264, 16843265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13_15 : (([16843280, 16843520] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_13 : negD2c2Map_ks13.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_13_0 slice_negD2c2_13_1) (allJoin slice_negD2c2_13_2 slice_negD2c2_13_3)) (allJoin (allJoin slice_negD2c2_13_4 slice_negD2c2_13_5) (allJoin slice_negD2c2_13_6 slice_negD2c2_13_7))) (allJoin (allJoin (allJoin slice_negD2c2_13_8 slice_negD2c2_13_9) (allJoin slice_negD2c2_13_10 slice_negD2c2_13_11)) (allJoin (allJoin slice_negD2c2_13_12 slice_negD2c2_13_13) (allJoin slice_negD2c2_13_14 slice_negD2c2_13_15))))

private theorem slice_negD2c2_14_0 : (([16846848, 16846849] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_1 : (([16846850, 16846864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_2 : (([16846865, 16846880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_3 : (([16847104, 16847105] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_4 : (([16847120, 16847360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_5 : (([16850944, 16850945] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_6 : (([16850960, 16851200] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_7 : (([16855040, 16908288] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_8 : (([16908289, 16908290] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_9 : (([16908304, 16908305] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_10 : (([16908544, 16908545] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_11 : (([16908560, 16908800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_12 : (([16912384, 16912385] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_13 : (([16912400, 16912640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_14 : (([16916480, 17825792] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14_15 : (([17825793, 17825794] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_14 : negD2c2Map_ks14.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_14_0 slice_negD2c2_14_1) (allJoin slice_negD2c2_14_2 slice_negD2c2_14_3)) (allJoin (allJoin slice_negD2c2_14_4 slice_negD2c2_14_5) (allJoin slice_negD2c2_14_6 slice_negD2c2_14_7))) (allJoin (allJoin (allJoin slice_negD2c2_14_8 slice_negD2c2_14_9) (allJoin slice_negD2c2_14_10 slice_negD2c2_14_11)) (allJoin (allJoin slice_negD2c2_14_12 slice_negD2c2_14_13) (allJoin slice_negD2c2_14_14 slice_negD2c2_14_15))))

private theorem slice_negD2c2_15_0 : (([17825808, 17825809] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_1 : (([17825810, 17825824] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_2 : (([17825825, 17825840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_3 : (([17826048, 17826049] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_4 : (([17826050, 17826064] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_5 : (([17826065, 17826080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_6 : (([17826304, 17826305] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_7 : (([17826320, 17829888] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_8 : (([17829889, 17829890] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_9 : (([17829904, 17829905] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_10 : (([17829920, 17830144] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_11 : (([17830145, 17830160] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_12 : (([17830400, 17833984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_13 : (([17833985, 17834000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_14 : (([17834240, 17838080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15_15 : (([17891328, 17891329] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_15 : negD2c2Map_ks15.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_15_0 slice_negD2c2_15_1) (allJoin slice_negD2c2_15_2 slice_negD2c2_15_3)) (allJoin (allJoin slice_negD2c2_15_4 slice_negD2c2_15_5) (allJoin slice_negD2c2_15_6 slice_negD2c2_15_7))) (allJoin (allJoin (allJoin slice_negD2c2_15_8 slice_negD2c2_15_9) (allJoin slice_negD2c2_15_10 slice_negD2c2_15_11)) (allJoin (allJoin slice_negD2c2_15_12 slice_negD2c2_15_13) (allJoin slice_negD2c2_15_14 slice_negD2c2_15_15))))

private theorem slice_negD2c2_16_0 : (([17891330, 17891344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_1 : (([17891345, 17891360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_2 : (([17891584, 17891585] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_3 : (([17891600, 17891840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_4 : (([17895424, 17895425] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_5 : (([17895440, 17895680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_6 : (([17899520, 17956864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_7 : (([17956865, 17956880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_8 : (([17957120, 17960960] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_9 : (([18874368, 18874369] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_10 : (([18874370, 18874384] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_11 : (([18874385, 18874400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_12 : (([18874624, 18874625] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_13 : (([18874640, 18878464] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_14 : (([18878465, 18878480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16_15 : (([18878720, 18882560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_16 : negD2c2Map_ks16.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_16_0 slice_negD2c2_16_1) (allJoin slice_negD2c2_16_2 slice_negD2c2_16_3)) (allJoin (allJoin slice_negD2c2_16_4 slice_negD2c2_16_5) (allJoin slice_negD2c2_16_6 slice_negD2c2_16_7))) (allJoin (allJoin (allJoin slice_negD2c2_16_8 slice_negD2c2_16_9) (allJoin slice_negD2c2_16_10 slice_negD2c2_16_11)) (allJoin (allJoin slice_negD2c2_16_12 slice_negD2c2_16_13) (allJoin slice_negD2c2_16_14 slice_negD2c2_16_15))))

private theorem slice_negD2c2_17_0 : (([18939904, 18939905] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_1 : (([18939920, 18940160] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_2 : (([18944000, 19005440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_3 : (([19922944, 19922945] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_4 : (([19922960, 19927040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_5 : (([19988480, 33554432] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_6 : (([33554433, 33554448] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_7 : (([33554449, 33554464] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_8 : (([33554465, 33554480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_9 : (([33554688, 33554689] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_10 : (([33554704, 33554705] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_11 : (([33554720, 33554944] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_12 : (([33554945, 33554960] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_13 : (([33555200, 33558528] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_14 : (([33558529, 33558544] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17_15 : (([33558545, 33558560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_17 : negD2c2Map_ks17.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_17_0 slice_negD2c2_17_1) (allJoin slice_negD2c2_17_2 slice_negD2c2_17_3)) (allJoin (allJoin slice_negD2c2_17_4 slice_negD2c2_17_5) (allJoin slice_negD2c2_17_6 slice_negD2c2_17_7))) (allJoin (allJoin (allJoin slice_negD2c2_17_8 slice_negD2c2_17_9) (allJoin slice_negD2c2_17_10 slice_negD2c2_17_11)) (allJoin (allJoin slice_negD2c2_17_12 slice_negD2c2_17_13) (allJoin slice_negD2c2_17_14 slice_negD2c2_17_15))))

private theorem slice_negD2c2_18_0 : (([33558784, 33558785] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_1 : (([33558800, 33559040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_2 : (([33562624, 33562625] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_3 : (([33562640, 33562880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_4 : (([33566720, 33619968] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_5 : (([33619969, 33619984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_6 : (([33619985, 33620000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_7 : (([33620224, 33620225] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_8 : (([33620240, 33620480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_9 : (([33624064, 33624065] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_10 : (([33624080, 33624320] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_11 : (([33628160, 34603008] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_12 : (([34603009, 34603024] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_13 : (([34603025, 34603040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_14 : (([34603264, 34603265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18_15 : (([34603280, 34603520] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_18 : negD2c2Map_ks18.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_18_0 slice_negD2c2_18_1) (allJoin slice_negD2c2_18_2 slice_negD2c2_18_3)) (allJoin (allJoin slice_negD2c2_18_4 slice_negD2c2_18_5) (allJoin slice_negD2c2_18_6 slice_negD2c2_18_7))) (allJoin (allJoin (allJoin slice_negD2c2_18_8 slice_negD2c2_18_9) (allJoin slice_negD2c2_18_10 slice_negD2c2_18_11)) (allJoin (allJoin slice_negD2c2_18_12 slice_negD2c2_18_13) (allJoin slice_negD2c2_18_14 slice_negD2c2_18_15))))

private theorem slice_negD2c2_19_0 : (([34607104, 34607105] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_1 : (([34607120, 34607360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_2 : (([34611200, 34668544] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_3 : (([34668545, 34668560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_4 : (([34668800, 34672640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_5 : (([35651584, 35651585] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_6 : (([35651600, 35651840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_7 : (([35655680, 35717120] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_8 : (([36700160, 50331648] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_9 : (([50331664, 50331680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_10 : (([50331904, 50331920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_11 : (([50332160, 50335744] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_12 : (([50335760, 50336000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_13 : (([50339840, 51380224] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_14 : (([51380240, 51380480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19_15 : (([51384320, 52428800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_19 : negD2c2Map_ks19.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_19_0 slice_negD2c2_19_1) (allJoin slice_negD2c2_19_2 slice_negD2c2_19_3)) (allJoin (allJoin slice_negD2c2_19_4 slice_negD2c2_19_5) (allJoin slice_negD2c2_19_6 slice_negD2c2_19_7))) (allJoin (allJoin (allJoin slice_negD2c2_19_8 slice_negD2c2_19_9) (allJoin slice_negD2c2_19_10 slice_negD2c2_19_11)) (allJoin (allJoin slice_negD2c2_19_12 slice_negD2c2_19_13) (allJoin slice_negD2c2_19_14 slice_negD2c2_19_15))))

private theorem slice_negD2c2_20_0 : (([268435456, 268435457] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_1 : (([268435458, 268435459] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_2 : (([268435472, 268435473] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_3 : (([268435474, 268435475] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_4 : (([268435488, 268435489] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_5 : (([268435490, 268435504] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_6 : (([268435505, 268435712] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_7 : (([268435713, 268435714] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_8 : (([268435715, 268435728] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_9 : (([268435729, 268435730] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_10 : (([268435744, 268435745] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_11 : (([268435968, 268435969] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_12 : (([268435970, 268435984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_13 : (([268435985, 268436224] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_14 : (([268436225, 268439552] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20_15 : (([268439553, 268439554] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_20 : negD2c2Map_ks20.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_20_0 slice_negD2c2_20_1) (allJoin slice_negD2c2_20_2 slice_negD2c2_20_3)) (allJoin (allJoin slice_negD2c2_20_4 slice_negD2c2_20_5) (allJoin slice_negD2c2_20_6 slice_negD2c2_20_7))) (allJoin (allJoin (allJoin slice_negD2c2_20_8 slice_negD2c2_20_9) (allJoin slice_negD2c2_20_10 slice_negD2c2_20_11)) (allJoin (allJoin slice_negD2c2_20_12 slice_negD2c2_20_13) (allJoin slice_negD2c2_20_14 slice_negD2c2_20_15))))

private theorem slice_negD2c2_21_0 : (([268439555, 268439568] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_1 : (([268439569, 268439570] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_2 : (([268439584, 268439585] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_3 : (([268439600, 268439808] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_4 : (([268439809, 268439810] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_5 : (([268439824, 268439825] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_6 : (([268439840, 268440064] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_7 : (([268440065, 268440080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_8 : (([268440320, 268443648] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_9 : (([268443649, 268443650] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_10 : (([268443664, 268443665] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_11 : (([268443680, 268443904] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_12 : (([268443905, 268443920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_13 : (([268444160, 268500992] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_14 : (([268500993, 268500994] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21_15 : (([268500995, 268501008] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_21 : negD2c2Map_ks21.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_21_0 slice_negD2c2_21_1) (allJoin slice_negD2c2_21_2 slice_negD2c2_21_3)) (allJoin (allJoin slice_negD2c2_21_4 slice_negD2c2_21_5) (allJoin slice_negD2c2_21_6 slice_negD2c2_21_7))) (allJoin (allJoin (allJoin slice_negD2c2_21_8 slice_negD2c2_21_9) (allJoin slice_negD2c2_21_10 slice_negD2c2_21_11)) (allJoin (allJoin slice_negD2c2_21_12 slice_negD2c2_21_13) (allJoin slice_negD2c2_21_14 slice_negD2c2_21_15))))

private theorem slice_negD2c2_22_0 : (([268501009, 268501010] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_1 : (([268501024, 268501025] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_2 : (([268501248, 268501249] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_3 : (([268501250, 268501264] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_4 : (([268501265, 268501280] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_5 : (([268501504, 268501505] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_6 : (([268501520, 268501760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_7 : (([268505088, 268505089] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_8 : (([268505090, 268505104] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_9 : (([268505105, 268505120] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_10 : (([268505344, 268505345] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_11 : (([268505360, 268505600] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_12 : (([268509184, 268509185] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_13 : (([268509200, 268509440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_14 : (([268566528, 268566529] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22_15 : (([268566530, 268566544] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_22 : negD2c2Map_ks22.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_22_0 slice_negD2c2_22_1) (allJoin slice_negD2c2_22_2 slice_negD2c2_22_3)) (allJoin (allJoin slice_negD2c2_22_4 slice_negD2c2_22_5) (allJoin slice_negD2c2_22_6 slice_negD2c2_22_7))) (allJoin (allJoin (allJoin slice_negD2c2_22_8 slice_negD2c2_22_9) (allJoin slice_negD2c2_22_10 slice_negD2c2_22_11)) (allJoin (allJoin slice_negD2c2_22_12 slice_negD2c2_22_13) (allJoin slice_negD2c2_22_14 slice_negD2c2_22_15))))

private theorem slice_negD2c2_23_0 : (([268566545, 268566784] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_1 : (([268566785, 268566800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_2 : (([268567040, 268570624] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_3 : (([268570625, 268570640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_4 : (([268570880, 268574720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_5 : (([268632064, 268632065] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_6 : (([268632320, 268636160] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_7 : (([269484032, 269484033] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_8 : (([269484034, 269484035] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_9 : (([269484048, 269484049] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_10 : (([269484050, 269484064] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_11 : (([269484065, 269484080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_12 : (([269484288, 269484289] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_13 : (([269484290, 269484304] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_14 : (([269484305, 269484320] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23_15 : (([269484544, 269484545] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_23 : negD2c2Map_ks23.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_23_0 slice_negD2c2_23_1) (allJoin slice_negD2c2_23_2 slice_negD2c2_23_3)) (allJoin (allJoin slice_negD2c2_23_4 slice_negD2c2_23_5) (allJoin slice_negD2c2_23_6 slice_negD2c2_23_7))) (allJoin (allJoin (allJoin slice_negD2c2_23_8 slice_negD2c2_23_9) (allJoin slice_negD2c2_23_10 slice_negD2c2_23_11)) (allJoin (allJoin slice_negD2c2_23_12 slice_negD2c2_23_13) (allJoin slice_negD2c2_23_14 slice_negD2c2_23_15))))

private theorem slice_negD2c2_24_0 : (([269484560, 269488128] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_1 : (([269488129, 269488130] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_2 : (([269488144, 269488145] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_3 : (([269488160, 269488384] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_4 : (([269488385, 269488400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_5 : (([269488640, 269492224] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_6 : (([269492225, 269492240] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_7 : (([269492480, 269549568] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_8 : (([269549569, 269549570] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_9 : (([269549584, 269549585] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_10 : (([269549600, 269549824] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_11 : (([269549825, 269549840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_12 : (([269550080, 269553664] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_13 : (([269553665, 269553680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_14 : (([269553920, 269557760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24_15 : (([269615104, 269615105] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_24 : negD2c2Map_ks24.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_24_0 slice_negD2c2_24_1) (allJoin slice_negD2c2_24_2 slice_negD2c2_24_3)) (allJoin (allJoin slice_negD2c2_24_4 slice_negD2c2_24_5) (allJoin slice_negD2c2_24_6 slice_negD2c2_24_7))) (allJoin (allJoin (allJoin slice_negD2c2_24_8 slice_negD2c2_24_9) (allJoin slice_negD2c2_24_10 slice_negD2c2_24_11)) (allJoin (allJoin slice_negD2c2_24_12 slice_negD2c2_24_13) (allJoin slice_negD2c2_24_14 slice_negD2c2_24_15))))

private theorem slice_negD2c2_25_0 : (([269615120, 269615360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_1 : (([269619200, 269680640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_2 : (([270532608, 270532609] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_3 : (([270532610, 270532624] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_4 : (([270532625, 270532640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_5 : (([270532864, 270532865] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_6 : (([270532880, 270536704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_7 : (([270536705, 270536720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_8 : (([270536960, 270540800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_9 : (([270598144, 270598145] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_10 : (([270598160, 270598400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_11 : (([270602240, 270663680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_12 : (([285212672, 285212673] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_13 : (([285212674, 285212688] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_14 : (([285212689, 285212690] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25_15 : (([285212704, 285212705] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_25 : negD2c2Map_ks25.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_25_0 slice_negD2c2_25_1) (allJoin slice_negD2c2_25_2 slice_negD2c2_25_3)) (allJoin (allJoin slice_negD2c2_25_4 slice_negD2c2_25_5) (allJoin slice_negD2c2_25_6 slice_negD2c2_25_7))) (allJoin (allJoin (allJoin slice_negD2c2_25_8 slice_negD2c2_25_9) (allJoin slice_negD2c2_25_10 slice_negD2c2_25_11)) (allJoin (allJoin slice_negD2c2_25_12 slice_negD2c2_25_13) (allJoin slice_negD2c2_25_14 slice_negD2c2_25_15))))

private theorem slice_negD2c2_26_0 : (([285212720, 285212928] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_1 : (([285212929, 285212930] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_2 : (([285212944, 285212945] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_3 : (([285212960, 285213184] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_4 : (([285213185, 285213200] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_5 : (([285213440, 285216768] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_6 : (([285216769, 285216770] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_7 : (([285216784, 285216785] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_8 : (([285216800, 285217024] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_9 : (([285217025, 285217040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_10 : (([285217280, 285220864] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_11 : (([285220865, 285220880] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_12 : (([285221120, 285278208] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_13 : (([285278209, 285278210] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_14 : (([285278224, 285278225] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26_15 : (([285278240, 285278464] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_26 : negD2c2Map_ks26.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_26_0 slice_negD2c2_26_1) (allJoin slice_negD2c2_26_2 slice_negD2c2_26_3)) (allJoin (allJoin slice_negD2c2_26_4 slice_negD2c2_26_5) (allJoin slice_negD2c2_26_6 slice_negD2c2_26_7))) (allJoin (allJoin (allJoin slice_negD2c2_26_8 slice_negD2c2_26_9) (allJoin slice_negD2c2_26_10 slice_negD2c2_26_11)) (allJoin (allJoin slice_negD2c2_26_12 slice_negD2c2_26_13) (allJoin slice_negD2c2_26_14 slice_negD2c2_26_15))))

private theorem slice_negD2c2_27_0 : (([285278465, 285278480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_1 : (([285278720, 285282304] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_2 : (([285282305, 285282320] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_3 : (([285282560, 285286400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_4 : (([285343744, 285343745] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_5 : (([285343760, 285344000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_6 : (([285347840, 286261248] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_7 : (([286261249, 286261250] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_8 : (([286261264, 286261265] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_9 : (([286261280, 286261504] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_10 : (([286261505, 286261520] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_11 : (([286261760, 286265344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_12 : (([286265345, 286265360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_13 : (([286265600, 286269440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_14 : (([286326784, 286326785] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27_15 : (([286326800, 286327040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_27 : negD2c2Map_ks27.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_27_0 slice_negD2c2_27_1) (allJoin slice_negD2c2_27_2 slice_negD2c2_27_3)) (allJoin (allJoin slice_negD2c2_27_4 slice_negD2c2_27_5) (allJoin slice_negD2c2_27_6 slice_negD2c2_27_7))) (allJoin (allJoin (allJoin slice_negD2c2_27_8 slice_negD2c2_27_9) (allJoin slice_negD2c2_27_10 slice_negD2c2_27_11)) (allJoin (allJoin slice_negD2c2_27_12 slice_negD2c2_27_13) (allJoin slice_negD2c2_27_14 slice_negD2c2_27_15))))

private theorem slice_negD2c2_28_0 : (([286330880, 286392320] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_1 : (([287309824, 287309825] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_2 : (([287309840, 287310080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_3 : (([287313920, 287375360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_4 : (([301989888, 301989889] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_5 : (([301989904, 301989905] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_6 : (([301989920, 301990144] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_7 : (([301990145, 301990160] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_8 : (([301990400, 301993984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_9 : (([301993985, 301994000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_10 : (([301994240, 301998080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_11 : (([302055424, 302055425] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_12 : (([302055440, 302055680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_13 : (([302059520, 303038464] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_14 : (([303038465, 303038480] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28_15 : (([303038720, 303042560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_28 : negD2c2Map_ks28.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_28_0 slice_negD2c2_28_1) (allJoin slice_negD2c2_28_2 slice_negD2c2_28_3)) (allJoin (allJoin slice_negD2c2_28_4 slice_negD2c2_28_5) (allJoin slice_negD2c2_28_6 slice_negD2c2_28_7))) (allJoin (allJoin (allJoin slice_negD2c2_28_8 slice_negD2c2_28_9) (allJoin slice_negD2c2_28_10 slice_negD2c2_28_11)) (allJoin (allJoin slice_negD2c2_28_12 slice_negD2c2_28_13) (allJoin slice_negD2c2_28_14 slice_negD2c2_28_15))))

private theorem slice_negD2c2_29_0 : (([303104000, 304087040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_1 : (([318767104, 318767120] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_2 : (([318767360, 318771200] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_3 : (([319815680, 536870912] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_4 : (([536870913, 536870914] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_5 : (([536870915, 536870928] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_6 : (([536870929, 536870930] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_7 : (([536870944, 536870945] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_8 : (([536870960, 536871168] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_9 : (([536871169, 536871170] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_10 : (([536871184, 536871185] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_11 : (([536871200, 536871424] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_12 : (([536871425, 536871440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_13 : (([536871680, 536875008] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_14 : (([536875009, 536875010] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29_15 : (([536875024, 536875025] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_29 : negD2c2Map_ks29.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_29_0 slice_negD2c2_29_1) (allJoin slice_negD2c2_29_2 slice_negD2c2_29_3)) (allJoin (allJoin slice_negD2c2_29_4 slice_negD2c2_29_5) (allJoin slice_negD2c2_29_6 slice_negD2c2_29_7))) (allJoin (allJoin (allJoin slice_negD2c2_29_8 slice_negD2c2_29_9) (allJoin slice_negD2c2_29_10 slice_negD2c2_29_11)) (allJoin (allJoin slice_negD2c2_29_12 slice_negD2c2_29_13) (allJoin slice_negD2c2_29_14 slice_negD2c2_29_15))))

private theorem slice_negD2c2_30_0 : (([536875040, 536875264] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_1 : (([536875265, 536875280] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_2 : (([536875520, 536936448] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_3 : (([536936449, 536936450] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_4 : (([536936464, 536936465] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_5 : (([536936480, 536936704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_6 : (([536936705, 536936720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_7 : (([536936960, 536940544] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_8 : (([536940545, 536940560] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_9 : (([536940800, 537001984] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_10 : (([537001985, 537002000] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_11 : (([537002240, 537006080] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_12 : (([537067520, 537919488] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_13 : (([537919489, 537919490] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_14 : (([537919504, 537919505] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30_15 : (([537919520, 537919744] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_30 : negD2c2Map_ks30.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_30_0 slice_negD2c2_30_1) (allJoin slice_negD2c2_30_2 slice_negD2c2_30_3)) (allJoin (allJoin slice_negD2c2_30_4 slice_negD2c2_30_5) (allJoin slice_negD2c2_30_6 slice_negD2c2_30_7))) (allJoin (allJoin (allJoin slice_negD2c2_30_8 slice_negD2c2_30_9) (allJoin slice_negD2c2_30_10 slice_negD2c2_30_11)) (allJoin (allJoin slice_negD2c2_30_12 slice_negD2c2_30_13) (allJoin slice_negD2c2_30_14 slice_negD2c2_30_15))))

private theorem slice_negD2c2_31_0 : (([537919745, 537919760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_1 : (([537920000, 537923584] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_2 : (([537923585, 537923600] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_3 : (([537923840, 537985024] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_4 : (([537985025, 537985040] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_5 : (([537985280, 537989120] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_6 : (([538050560, 553648128] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_7 : (([553648129, 553648130] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_8 : (([553648144, 553648145] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_9 : (([553648160, 553648384] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_10 : (([553648385, 553648400] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_11 : (([553648640, 553652224] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_12 : (([553652225, 553652240] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_13 : (([553652480, 553713664] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_14 : (([553713665, 553713680] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31_15 : (([553713920, 553717760] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_31 : negD2c2Map_ks31.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_31_0 slice_negD2c2_31_1) (allJoin slice_negD2c2_31_2 slice_negD2c2_31_3)) (allJoin (allJoin slice_negD2c2_31_4 slice_negD2c2_31_5) (allJoin slice_negD2c2_31_6 slice_negD2c2_31_7))) (allJoin (allJoin (allJoin slice_negD2c2_31_8 slice_negD2c2_31_9) (allJoin slice_negD2c2_31_10 slice_negD2c2_31_11)) (allJoin (allJoin slice_negD2c2_31_12 slice_negD2c2_31_13) (allJoin slice_negD2c2_31_14 slice_negD2c2_31_15))))

private theorem slice_negD2c2_32_0 : (([553779200, 554696704] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_1 : (([554696705, 554696720] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_2 : (([554696960, 554700800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_3 : (([554762240, 570425344] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_4 : (([570425345, 570425360] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_5 : (([570425600, 570429440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_6 : (([570490880, 571473920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_7 : (([587202560, 805306368] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_8 : (([805306369, 805306370] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_9 : (([805306384, 805306385] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_10 : (([805306400, 805306624] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_11 : (([805306625, 805306640] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_12 : (([805306880, 805371904] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_13 : (([805371905, 805371920] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_14 : (([805372160, 805437440] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32_15 : (([822083584, 822083585] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_32 : negD2c2Map_ks32.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin (allJoin (allJoin (allJoin slice_negD2c2_32_0 slice_negD2c2_32_1) (allJoin slice_negD2c2_32_2 slice_negD2c2_32_3)) (allJoin (allJoin slice_negD2c2_32_4 slice_negD2c2_32_5) (allJoin slice_negD2c2_32_6 slice_negD2c2_32_7))) (allJoin (allJoin (allJoin slice_negD2c2_32_8 slice_negD2c2_32_9) (allJoin slice_negD2c2_32_10 slice_negD2c2_32_11)) (allJoin (allJoin slice_negD2c2_32_12 slice_negD2c2_32_13) (allJoin slice_negD2c2_32_14 slice_negD2c2_32_15))))

private theorem slice_negD2c2_33_0 : (([822083600, 822083840] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_33_1 : (([822149120, 838860800] : List Nat).all (sliceCheck c2Blocks negD2Map negD2c2Map)) = true := by decide +kernel

private theorem slice_negD2c2_33 : negD2c2Map_ks33.all (sliceCheck c2Blocks negD2Map negD2c2Map) = true :=
  (allJoin slice_negD2c2_33_0 slice_negD2c2_33_1)

theorem negD2c2_slices : ∀ k v, negD2c2Map.lookup k = some v → v = cauchyMapAt8 k c2Blocks negD2Map :=
  slicesOfCheck negD2c2Map_keys_eq (allJoin (allJoin (allJoin (allJoin (allJoin slice_negD2c2_0 slice_negD2c2_1) (allJoin slice_negD2c2_2 slice_negD2c2_3)) (allJoin (allJoin slice_negD2c2_4 slice_negD2c2_5) (allJoin slice_negD2c2_6 slice_negD2c2_7))) (allJoin (allJoin (allJoin slice_negD2c2_8 slice_negD2c2_9) (allJoin slice_negD2c2_10 slice_negD2c2_11)) (allJoin (allJoin slice_negD2c2_12 slice_negD2c2_13) (allJoin slice_negD2c2_14 (allJoin slice_negD2c2_15 slice_negD2c2_16))))) (allJoin (allJoin (allJoin (allJoin slice_negD2c2_17 slice_negD2c2_18) (allJoin slice_negD2c2_19 slice_negD2c2_20)) (allJoin (allJoin slice_negD2c2_21 slice_negD2c2_22) (allJoin slice_negD2c2_23 slice_negD2c2_24))) (allJoin (allJoin (allJoin slice_negD2c2_25 slice_negD2c2_26) (allJoin slice_negD2c2_27 slice_negD2c2_28)) (allJoin (allJoin slice_negD2c2_29 slice_negD2c2_30) (allJoin slice_negD2c2_31 (allJoin slice_negD2c2_32 slice_negD2c2_33))))))

/-- The Mathlib-free proposition used by the semantic assembly. -/
def pairFacts (cap : Nat) (t : KeyTree) (s : Blocks8) (l : BlockMap) : Prop :=
  l.bstOrdered = true ∧ coversMap t s l.toList = true ∧
    ∃ mo no mi ni, blocksBounded8 mo mi s = true ∧ blocksBounded8 no ni l.toList = true ∧
      mo + no < 16 ∧ mi + ni ≤ cap

theorem d2c3_inputs : pairFacts 4 d2c3KeysTree c3Blocks d2Map :=
  ⟨d2_ordered, d2c3_covers, 1, 3, 1, 3, c3_bounded, d2_bounded, by decide, by decide⟩

theorem negD2c2_inputs : pairFacts 4 negD2c2KeysTree c2Blocks negD2Map :=
  ⟨negD2_ordered, negD2c2_covers, 1, 3, 1, 3, c2_bounded, negD2_bounded, by decide, by decide⟩

theorem bandPairChecks : ∀ x ∈ bandPairs, pairFacts 7 allKeysTree x.1 x.2 := by
  intro x h
  simp only [bandPairs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨d2c3_ordered, c4_covers, 1, 3, 1, 3, c4_bounded, d2c3_bounded, by decide, by decide⟩
  · exact ⟨negD2c2_ordered, P5_covers, 1, 3, 1, 3, P5_bounded, negD2c2_bounded, by decide, by decide⟩
  · exact ⟨negL5_ordered, l5_covers, 2, 2, 2, 2, l5_bounded, negL5_bounded, by decide, by decide⟩
  · exact ⟨W0_ordered, remainder_covers, 1, 3, 1, 3, remainder_bounded, W0_bounded, by decide, by decide⟩

end Conjectures.EnzymeCRNT.VassenaBandFastFactorChecks
