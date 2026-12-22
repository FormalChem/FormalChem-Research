import Conjectures.FancherHorowitz.BipartiteCutC

open scoped BigOperators
open Function Relation

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

private inductive PathToSet (G : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    ℕ → Fin N → Prop
  | nil {v : Fin N} : v ∈ T → PathToSet G T 0 v
  | cons {u v : Fin N} {k : ℕ} : G u v → PathToSet G T k v → PathToSet G T (k + 1) u

private theorem exists_pathToSet {T : Finset (Fin N)} {v w : Fin N}
    (hw : w ∈ T) (h : ReflTransGen G v w) :
    ∃ k, PathToSet G T k v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil hw⟩
  | head he _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .cons he hk⟩

private theorem pathToSet_step {T : Finset (Fin N)} {v : Fin N} (d : ℕ)
    (hp : PathToSet G T d v) (hv : v ∉ T) :
    ∃ u, G v u ∧ ∃ d', d = d' + 1 ∧ PathToSet G T d' u := by
  cases hp with
  | nil hmem => exact (hv hmem).elim
  | cons he htail => exact ⟨_, he, _, rfl, htail⟩

theorem exists_functional_digraph_unique_cycle
    (hConn : ∀ a b, ReflTransGen G a b) (C : SimpleDirectedCycle G) :
    ∃ h : Fin N → Fin N,
      (∀ x, G x (h x)) ∧
      (∀ x (hx : x ∈ C.vertices), h x = (C.next ⟨x, hx⟩).val) ∧
      (∀ x, ∃ k : ℕ, (h^[k]) x ∈ C.vertices) := by
  classical
  let T := C.vertices
  have hEx (v : Fin N) : ∃ k, PathToSet G T k v := by
    obtain ⟨c, hc⟩ := C.nonempty
    exact exists_pathToSet hc (hConn v c)
  let dist (v : Fin N) : ℕ := Nat.find (hEx v)
  have hdist (v : Fin N) : PathToSet G T (dist v) v := Nat.find_spec (hEx v)
  have hstep (v : Fin N) (hv : v ∉ T) :
      ∃ u, G v u ∧ PathToSet G T (dist v - 1) u := by
    obtain ⟨u, he, d', hd', htail⟩ := pathToSet_step (dist v) (hdist v) hv
    refine ⟨u, he, ?_⟩
    have hk : dist v - 1 = d' := by omega
    rwa [hk]
  let h (v : Fin N) : Fin N :=
    if hv : v ∈ T then (C.next ⟨v, hv⟩).val else (hstep v hv).choose
  have hOutside (v : Fin N) (hv : v ∉ T) :
      G v (h v) ∧ PathToSet G T (dist v - 1) (h v) := by
    have hh : h v = (hstep v hv).choose := by simp [h, hv]
    rw [hh]
    exact (hstep v hv).choose_spec
  have hEdge (v : Fin N) : G v (h v) := by
    by_cases hv : v ∈ T
    · have hh : h v = (C.next ⟨v, hv⟩).val := by simp [h, hv]
      rw [hh]
      exact C.edge ⟨v, hv⟩
    · exact (hOutside v hv).1
  have hCycle (x : Fin N) (hx : x ∈ C.vertices) :
      h x = (C.next ⟨x, hx⟩).val := by
    have hxT : x ∈ T := hx
    simp [h, hxT]
  have hFall (v : Fin N) : ∃ k : ℕ, (h^[k]) v ∈ C.vertices := by
    generalize hd : dist v = d
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases hv : v ∈ T
      · exact ⟨0, by simpa [T] using hv⟩
      · rcases hOutside v hv with ⟨_, htail⟩
        have hle : dist (h v) ≤ dist v - 1 := Nat.find_min' (hEx (h v)) htail
        have hpos : 0 < dist v := by
          by_contra h0
          have hzero : dist v = 0 := by omega
          have hp := hdist v
          rw [hzero] at hp
          cases hp with
          | nil hmem => exact hv hmem
        have hlt : dist (h v) < d := by omega
        obtain ⟨k, hk⟩ := ih (dist (h v)) hlt (h v) rfl
        exact ⟨k.succ, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact ⟨h, hEdge, fun x hx => hCycle x hx, hFall⟩

def removeArcParent (h : Fin N → Fin N) (u : Fin N) : Fin N → Fin N :=
  fun x => if x = u then u else h x

theorem cycle_remove_arc_rootedTree
    (h : Fin N → Fin N) (C : SimpleDirectedCycle G)
    (u : Fin N) (hu : u ∈ C.vertices)
    (hEdge : ∀ x, G x (h x))
    (hC : ∀ x (hx : x ∈ C.vertices), h x = (C.next ⟨x, hx⟩).val)
    (hFall : ∀ x, ∃ k : ℕ, (h^[k]) x ∈ C.vertices)
    (d : Fin N × Fin N → ℝ) :
    ∃ T : RootedTree G u,
      T.parent = removeArcParent h u ∧
      cutTreeScore T d = (∑ x, d (x, h x)) - d (u, h u) := by
  classical
  let p := removeArcParent h u
  have hp_u : p u = u := by simp [p, removeArcParent]
  have hp_ne (x : Fin N) (hx : x ≠ u) : p x = h x := by
    simp [p, removeArcParent, hx]
  have hCycleReach (x : Fin N) (hx : x ∈ C.vertices) : ∃ k, (p^[k]) x = u := by
    have hExOrbit : ∃ k : ℕ, (C.next^[k]) ⟨x, hx⟩ = ⟨u, hu⟩ :=
      C.orbit ⟨x, hx⟩ ⟨u, hu⟩
    let k := Nat.find hExOrbit
    have hk : (C.next^[k]) ⟨x, hx⟩ = ⟨u, hu⟩ := Nat.find_spec hExOrbit
    have hmin : ∀ j < k, (C.next^[j]) ⟨x, hx⟩ ≠ ⟨u, hu⟩ :=
      fun j hj => Nat.find_min hExOrbit hj
    have hagree : ∀ j ≤ k, (p^[j]) x = ((C.next^[j]) ⟨x, hx⟩).val := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hjlt : j < k := Nat.lt_of_succ_le hj
        have hprev := ih (Nat.le_of_lt hjlt)
        have hne : ((C.next^[j]) ⟨x, hx⟩).val ≠ u := by
          intro hval
          exact hmin j hjlt (Subtype.ext hval)
        have hmem : ((C.next^[j]) ⟨x, hx⟩).val ∈ C.vertices :=
          ((C.next^[j]) ⟨x, hx⟩).property
        rw [Function.iterate_succ_apply', hprev, hp_ne _ hne, hC _ hmem]
        have hstep : (C.next ⟨((C.next^[j]) ⟨x, hx⟩).val, hmem⟩) =
            (C.next^[j.succ]) ⟨x, hx⟩ := by
          rw [Function.iterate_succ_apply']
        exact congrArg Subtype.val hstep
    refine ⟨k, ?_⟩
    rw [hagree k le_rfl]
    exact congrArg Subtype.val hk
  have hOutsideReach (x : Fin N) : ∃ k, (p^[k]) x = u := by
    by_cases hx : x ∈ C.vertices
    · exact hCycleReach x hx
    · have hExist : ∃ k, (h^[k]) x ∈ C.vertices := hFall x
      let k := Nat.find hExist
      have hk : (h^[k]) x ∈ C.vertices := Nat.find_spec hExist
      have hmin : ∀ j < k, (h^[j]) x ∉ C.vertices :=
        fun j hj => Nat.find_min hExist hj
      have hprefix : ∀ j ≤ k, (p^[j]) x = (h^[j]) x := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          have hjlt : j < k := Nat.lt_of_succ_le hj
          have hprev := ih (Nat.le_of_lt hjlt)
          have hnot : (h^[j]) x ∉ C.vertices := hmin j hjlt
          have hne : (h^[j]) x ≠ u := fun he => hnot (he ▸ hu)
          rw [Function.iterate_succ_apply', hprev, hp_ne _ hne, Function.iterate_succ_apply']
      have hk' : (p^[k]) x ∈ C.vertices := by
        rw [hprefix k le_rfl]
        exact hk
      obtain ⟨m, hm⟩ := hCycleReach ((p^[k]) x) hk'
      refine ⟨k + m, ?_⟩
      rw [Nat.add_comm k m, Function.iterate_add_apply, hm]
  have hTreeValid : ∀ x, x ≠ u → G x (p x) := by
    intro x hx
    rw [hp_ne x hx]
    exact hEdge x
  have hReachN (x : Fin N) : (p^[N]) x = u :=
    iterate_eq_fixed_of_exists hp_u (hOutsideReach x)
  let T : RootedTree G u := ⟨p, hp_u, hTreeValid, hReachN⟩
  refine ⟨T, rfl, ?_⟩
  have hscore : cutTreeScore T d = ∑ x ∈ Finset.univ.erase u, d (x, h x) := by
    unfold cutTreeScore
    apply Finset.sum_congr rfl
    intro x hx
    have hxne : x ≠ u := (Finset.mem_erase.mp hx).1
    change d (x, p x) = d (x, h x)
    rw [hp_ne x hxne]
  rw [hscore]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
    (fun x => d (x, h x)) (Finset.mem_univ u)
  linarith

theorem exists_extremeFamily
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G,
      (∀ l ∈ S, ∀ T : RootedTree G l,
        cutTreeScore T d ≤ cutTreeScore (α l) d) ∧
      (∀ r, r ∉ S → ∀ T : RootedTree G r,
        cutTreeScore (α r) d ≤ cutTreeScore T d) := by
  classical
  have hmax (r : Fin N) : ∃ T : RootedTree G r,
      ∀ U : RootedTree G r, cutTreeScore U d ≤ cutTreeScore T d := by
    obtain ⟨T0⟩ := trees_of_strongly_connected hConn r
    obtain ⟨T, _, hT⟩ := Finset.exists_max_image (Finset.univ : Finset (RootedTree G r))
      (fun U => cutTreeScore U d) ⟨T0, Finset.mem_univ _⟩
    exact ⟨T, fun U => hT U (Finset.mem_univ _)⟩
  have hmin (r : Fin N) : ∃ T : RootedTree G r,
      ∀ U : RootedTree G r, cutTreeScore T d ≤ cutTreeScore U d := by
    obtain ⟨T0⟩ := trees_of_strongly_connected hConn r
    obtain ⟨T, _, hT⟩ := Finset.exists_min_image (Finset.univ : Finset (RootedTree G r))
      (fun U => cutTreeScore U d) ⟨T0, Finset.mem_univ _⟩
    exact ⟨T, fun U => hT U (Finset.mem_univ _)⟩
  choose Tmax hTmax using hmax
  choose Tmin hTmin using hmin
  let α : TreeFamily G := fun r => if r ∈ S then Tmax r else Tmin r
  refine ⟨α, ?_, ?_⟩
  · intro l hl U
    have h : α l = Tmax l := by simp [α, hl]
    rw [h]
    exact hTmax l U
  · intro r hr U
    have h : α r = Tmin r := by simp [α, hr]
    rw [h]
    exact hTmin r U

theorem extremeFamily_cycle_inequality
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hG : PureBipartite G S)
    (C : SimpleDirectedCycle G) (d : Fin N × Fin N → ℝ) (α : TreeFamily G)
    (hMax : ∀ l ∈ S, ∀ T : RootedTree G l,
      cutTreeScore T d ≤ cutTreeScore (α l) d)
    (hMin : ∀ r, r ∉ S → ∀ T : RootedTree G r,
      cutTreeScore (α r) d ≤ cutTreeScore T d) :
    (∑ x : ↥C.vertices, if x.val ∈ S then
        (G_factor d α x.val + d (x.val, (C.next x).val)) else 0) ≥
      (∑ x : ↥C.vertices, if x.val ∈ S then 0 else
        (G_factor d α x.val + d (x.val, (C.next x).val))) := by
  classical
  obtain ⟨h, hEdge, hC, hFall⟩ := exists_functional_digraph_unique_cycle hConn C
  let total := ∑ x : Fin N, d (x, h x)
  have hh (x : ↥C.vertices) : h x.val = (C.next x).val := by
    have := hC x.val x.property
    simpa using this
  have hTree (x : ↥C.vertices) :
      ∃ T : RootedTree G x.val,
        cutTreeScore T d = total - d (x.val, h x.val) := by
    obtain ⟨T, _, hscore⟩ := cycle_remove_arc_rootedTree h C x.val x.property
      hEdge hC hFall d
    exact ⟨T, hscore⟩
  choose Tx hTx using hTree
  have hTxScore (x : ↥C.vertices) :
      cutTreeScore (Tx x) d = total - d (x.val, (C.next x).val) := by
    rw [hTx x, hh x]
  have hleft (x : ↥C.vertices) (hxs : x.val ∈ S) :
      total ≤ G_factor d α x.val + d (x.val, (C.next x).val) := by
    have hm := hMax x.val hxs (Tx x)
    rw [hTxScore x, ← G_factor_eq_cutTreeScore] at hm
    linarith
  have hright (x : ↥C.vertices) (hxs : x.val ∉ S) :
      G_factor d α x.val + d (x.val, (C.next x).val) ≤ total := by
    have hm := hMin x.val hxs (Tx x)
    rw [hTxScore x, ← G_factor_eq_cutTreeScore] at hm
    linarith
  let L : Finset ↥C.vertices := Finset.univ.filter (fun x => x.val ∈ S)
  let R : Finset ↥C.vertices := Finset.univ.filter (fun x => x.val ∉ S)
  have hcard : L.card = R.card := by
    apply Finset.card_bij (fun x _ => C.next x)
    · intro x hx
      have hxs : x.val ∈ S := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG _ _ (C.edge x)).mp hxs⟩
    · intro x1 _ x2 _ heq
      exact C.next.injective heq
    · intro y hy
      have hys : y.val ∉ S := (Finset.mem_filter.mp hy).2
      let x : ↥C.vertices := C.next.symm y
      have hnext : C.next x = y := C.next.apply_symm_apply y
      have hxm : x.val ∈ S := by
        have he := C.edge x
        have he' : G x.val y.val := by rw [hnext] at he; exact he
        exact (hG _ _ he').mpr hys
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩, hnext⟩
  have hLsum : (L.card : ℝ) * total ≤
      ∑ x ∈ L, (G_factor d α x.val + d (x.val, (C.next x).val)) := by
    calc (L.card : ℝ) * total = ∑ x ∈ L, total := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx =>
          hleft x (Finset.mem_filter.mp hx).2
  have hRsum : ∑ x ∈ R, (G_factor d α x.val + d (x.val, (C.next x).val)) ≤
      (R.card : ℝ) * total := by
    calc ∑ x ∈ R, (G_factor d α x.val + d (x.val, (C.next x).val)) ≤
          ∑ x ∈ R, total := Finset.sum_le_sum fun x hx =>
          hright x (Finset.mem_filter.mp hx).2
      _ = (R.card : ℝ) * total := by rw [Finset.sum_const, nsmul_eq_mul]
  have hLR : (∑ x ∈ L, (G_factor d α x.val + d (x.val, (C.next x).val))) ≥
      ∑ x ∈ R, (G_factor d α x.val + d (x.val, (C.next x).val)) := by
    rw [hcard] at hLsum
    linarith
  have hEqL : (∑ x : ↥C.vertices, if x.val ∈ S then
        (G_factor d α x.val + d (x.val, (C.next x).val)) else 0) =
      ∑ x ∈ L, (G_factor d α x.val + d (x.val, (C.next x).val)) := by
    rw [Finset.sum_filter]
  have hEqR : (∑ x : ↥C.vertices, if x.val ∈ S then 0 else
        (G_factor d α x.val + d (x.val, (C.next x).val))) =
      ∑ x ∈ R, (G_factor d α x.val + d (x.val, (C.next x).val)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x.val ∈ S <;> simp [hx]
  rw [hEqL, hEqR]
  exact hLR

private abbrev PathIndex (N : ℕ) := Σ k : Fin N, Fin (k.val + 1) → Fin N

private def IsSimplePath (G : Fin N → Fin N → Prop) (p : PathIndex N) : Prop :=
  Function.Injective p.2 ∧
    ∀ i : Fin p.1.val, G (p.2 i.castSucc) (p.2 i.succ)

private def pathWeight (c : Fin N × Fin N → ℝ) (p : PathIndex N) : ℝ :=
  ∑ i : Fin p.1.val, c (p.2 i.castSucc, p.2 i.succ)

private def edgeCost (c : Fin N × Fin N → ℝ) (p : PathIndex N) (j : ℕ) : ℝ :=
  if hj : j < p.1.val then
    c (p.2 ⟨j, by omega⟩, p.2 ⟨j + 1, by omega⟩)
  else 0

private theorem pathWeight_eq_sum_range (c : Fin N × Fin N → ℝ) (p : PathIndex N) :
    pathWeight c p = ∑ j ∈ Finset.range p.1.val, edgeCost c p j := by
  calc pathWeight c p
      = ∑ i : Fin p.1.val, edgeCost c p i.val := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [edgeCost, i.isLt, ↓reduceDIte]
        congr 1
      _ = ∑ j ∈ Finset.range p.1.val, edgeCost c p j :=
        Fin.sum_univ_eq_sum_range (fun j => edgeCost c p j) p.1.val

private theorem snoc_injective_of_not_mem {p : PathIndex N} {b : Fin N}
    (hp : Function.Injective p.2) (hb : ∀ i, p.2 i ≠ b) :
    Function.Injective (Fin.snoc p.2 b) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      exfalso
      have h1 : Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (p.1.val + 1)) = b :=
        Fin.snoc_last (α := fun _ => Fin N) (p := p.2) (x := b)
      have h2 : Fin.snoc (α := fun _ => Fin N) p.2 b j.castSucc = p.2 j :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) j
      rw [h1, h2] at hij
      exact hb j hij.symm
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      exfalso
      have h1 : Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (p.1.val + 1)) = b :=
        Fin.snoc_last (α := fun _ => Fin N) (p := p.2) (x := b)
      have h2 : Fin.snoc (α := fun _ => Fin N) p.2 b i.castSucc = p.2 i :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) i
      rw [h1, h2] at hij
      exact hb i hij
    | cast j =>
      have h1 : Fin.snoc (α := fun _ => Fin N) p.2 b i.castSucc = p.2 i :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) i
      have h2 : Fin.snoc (α := fun _ => Fin N) p.2 b j.castSucc = p.2 j :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) j
      rw [h1, h2] at hij
      exact congrArg Fin.castSucc (hp hij)


private theorem extend_simplePath {p : PathIndex N} {b : Fin N}
    (hp : IsSimplePath G p) (hb : ∀ i, p.2 i ≠ b)
    (hab : G (p.2 (Fin.last p.1.val)) b)
    (c : Fin N × Fin N → ℝ) :
    ∃ q : PathIndex N, IsSimplePath G q ∧
      q.2 (Fin.last q.1.val) = b ∧
      pathWeight c q = pathWeight c p + c (p.2 (Fin.last p.1.val), b) := by
  classical
  let k := p.1.val
  have hsnocInj : Function.Injective (Fin.snoc (α := fun _ => Fin N) p.2 b) :=
    snoc_injective_of_not_mem hp.1 hb
  have hklt : k + 1 < N := by
    have hcard := Fintype.card_le_of_injective (Fin.snoc (α := fun _ => Fin N) p.2 b) hsnocInj
    simp only [Fintype.card_fin] at hcard
    omega
  let q : PathIndex N :=
    ⟨⟨k + 1, hklt⟩, Fin.snoc (α := fun _ => Fin N) p.2 b⟩
  have hq1 : q.1.val = k + 1 := rfl
  have hqend : q.2 (Fin.last q.1.val) = b := by
    change Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (k + 1)) = b
    exact Fin.snoc_last (α := fun _ => Fin N) (p := p.2) (x := b)
  have hqedge : ∀ i : Fin q.1.val,
      G (q.2 i.castSucc) (q.2 i.succ) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      change G (q.2 (Fin.last k).castSucc) (q.2 (Fin.last k).succ)
      have h1 : q.2 (Fin.last k).castSucc = p.2 (Fin.last k) :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) (Fin.last k)
      have h2 : q.2 (Fin.last k).succ = b := by
        change Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (k + 1)) = b
        exact Fin.snoc_last (α := fun _ => Fin N) (p := p.2) (x := b)
      rw [h1, h2]
      exact hab
    | cast j =>
      change G (q.2 (j.castSucc).castSucc) (q.2 (j.castSucc).succ)
      have h1 : q.2 (j.castSucc).castSucc = p.2 j.castSucc :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) (j.castSucc)
      have hidx : (j.castSucc : Fin (k + 1)).succ = (j.succ).castSucc := Fin.ext rfl
      have h2 : q.2 (j.castSucc).succ = p.2 j.succ := by
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) j.succ
      rw [h1, h2]
      exact hp.2 j
  have hqweight : pathWeight c q = pathWeight c p + c (p.2 (Fin.last k), b) := by
    rw [pathWeight, pathWeight]
    change (∑ i : Fin (k + 1), c (q.2 i.castSucc, q.2 i.succ)) =
      (∑ i : Fin k, c (p.2 i.castSucc, p.2 i.succ)) + c (p.2 (Fin.last k), b)
    rw [Fin.sum_univ_castSucc (n := k)
      (f := fun i : Fin (k + 1) => c (q.2 i.castSucc, q.2 i.succ))]
    have hsum : (∑ i : Fin k, c (q.2 i.castSucc.castSucc, q.2 i.castSucc.succ)) =
        ∑ i : Fin k, c (p.2 i.castSucc, p.2 i.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      have h1 : q.2 i.castSucc.castSucc = p.2 i.castSucc :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) i.castSucc
      have hidx : (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := Fin.ext rfl
      have h2 : q.2 i.castSucc.succ = p.2 i.succ := by
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) i.succ
      rw [h1, h2]
    rw [hsum]
    have hlast : c (q.2 (Fin.last k).castSucc, q.2 (Fin.last k).succ) =
        c (p.2 (Fin.last k), b) := by
      have h1 : q.2 (Fin.last k).castSucc = p.2 (Fin.last k) :=
        Fin.snoc_castSucc (α := fun _ => Fin N) (p := p.2) (x := b) (Fin.last k)
      have h2 : q.2 (Fin.last k).succ = b := by
        change Fin.snoc (α := fun _ => Fin N) p.2 b (Fin.last (k + 1)) = b
        exact Fin.snoc_last (α := fun _ => Fin N) (p := p.2) (x := b)
      rw [h1, h2]
    rw [hlast]
  exact ⟨q, ⟨hsnocInj, hqedge⟩, hqend, hqweight⟩
private inductive WalkValid (G : Fin N → Fin N → Prop) :
    Fin N → List (Fin N × Fin N) → Fin N → Prop
  | nil (v : Fin N) : WalkValid G v [] v
  | cons {s u t : Fin N} {rest : List (Fin N × Fin N)}
      (he : G s u) (h : WalkValid G u rest t) :
      WalkValid G s ((s, u) :: rest) t

private def walkWeight (c : Fin N × Fin N → ℝ) (es : List (Fin N × Fin N)) : ℝ :=
  (es.map c).sum

private theorem walkWeight_append (c : Fin N × Fin N → ℝ) (es₁ es₂) :
    walkWeight c (es₁ ++ es₂) = walkWeight c es₁ + walkWeight c es₂ := by
  simp [walkWeight, List.map_append, List.sum_append]

private theorem walkValid_edges {s t es} (h : WalkValid G s es t) :
    ∀ e ∈ es, G e.1 e.2 := by
  induction h with
  | nil v => intro e he; simp at he
  | @cons s u t rest he h ih =>
    intro e he_mem
    rcases List.mem_cons.mp he_mem with rfl | hmem
    · exact he
    · exact ih e hmem

private theorem walkValid_append {s u t} {es₁ es₂ : List (Fin N × Fin N)}
    (h1 : WalkValid G s es₁ u) (h2 : WalkValid G u es₂ t) :
    WalkValid G s (es₁ ++ es₂) t := by
  induction h1 with
  | nil v => simpa using h2
  | @cons s x u rest he h ih =>
    simp only [List.cons_append]
    exact WalkValid.cons he (ih h2)

private theorem count_cons_pair (es : List (Fin N × Fin N)) (s u a b : Fin N) :
    ((((s, u) :: es).count (a, b) : ℕ) : ℝ) =
      ((es.count (a, b) : ℕ) : ℝ) + if (s, u) = (a, b) then 1 else 0 := by
  classical
  by_cases h : (s, u) = (a, b)
  · rw [← h, List.count_cons_self]
    simp
  · rw [List.count_cons_of_ne h]
    simp [h]

private theorem sum_count_out_cons (es : List (Fin N × Fin N)) (s u a : Fin N) :
    (∑ b, ((((s, u) :: es).count (a, b) : ℕ) : ℝ)) =
      (∑ b, ((es.count (a, b) : ℕ) : ℝ)) + if a = s then 1 else 0 := by
  classical
  simp_rw [count_cons_pair es s u a]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases has : a = s
  · subst has
    have hsum : (∑ b, (if (a, u) = (a, b) then (1:ℝ) else 0)) =
        ∑ b, (if u = b then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [Prod.mk.injEq, true_and]
    rw [hsum, Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      have hne : ¬ (u = b) := Ne.symm hb
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hsum : (∑ b, (if (s, u) = (a, b) then (1:ℝ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hne : (s, u) ≠ (a, b) := by
        intro h
        exact has (congrArg Prod.fst h).symm
      simp [hne]
    rw [hsum]
    simp [has]

private theorem sum_count_in_cons (es : List (Fin N × Fin N)) (s u a : Fin N) :
    (∑ b, ((((s, u) :: es).count (b, a) : ℕ) : ℝ)) =
      (∑ b, ((es.count (b, a) : ℕ) : ℝ)) + if a = u then 1 else 0 := by
  classical
  have hsplit : ∀ b, ((((s, u) :: es).count (b, a) : ℕ) : ℝ) =
      ((es.count (b, a) : ℕ) : ℝ) + if (s, u) = (b, a) then 1 else 0 := by
    intro b
    exact count_cons_pair es s u b a
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hau : a = u
  · subst hau
    have hsum : (∑ b, (if (s, a) = (b, a) then (1:ℝ) else 0)) =
        ∑ b, (if s = b then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [Prod.mk.injEq, and_true]
    rw [hsum, Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      have hne : ¬ (s = b) := Ne.symm hb
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hsum : (∑ b, (if (s, u) = (b, a) then (1:ℝ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hne : (s, u) ≠ (b, a) := by
        intro h
        exact hau (congrArg Prod.snd h).symm
      simp [hne]
    rw [hsum]
    simp [hau]

private theorem walkValid_balance_diff {s t es} (h : WalkValid G s es t) (a : Fin N) :
    (∑ b, ((es.count (b, a) : ℕ) : ℝ)) - (∑ b, ((es.count (a, b) : ℕ) : ℝ)) =
      (if a = t then 1 else 0) - (if a = s then 1 else 0) := by
  classical
  induction h with
  | nil v => simp
  | @cons s u t rest he h ih =>
    rw [sum_count_in_cons, sum_count_out_cons]
    linarith only [ih]

private theorem sum_count_mul (c : Fin N × Fin N → ℝ) (es : List (Fin N × Fin N)) :
    (∑ a, ∑ b, ((es.count (a, b) : ℕ) : ℝ) * c (a, b)) = walkWeight c es := by
  classical
  induction es with
  | nil => simp [walkWeight]
  | cons e rest ih =>
    rcases e with ⟨s, u⟩
    simp only [walkWeight, List.map_cons, List.sum_cons]
    have hsplit : ∀ a b, (((((s,u) :: rest).count (a,b) : ℕ) : ℝ)) * c (a,b) =
        ((rest.count (a,b) : ℕ) : ℝ) * c (a,b) +
          (if (s,u) = (a,b) then c (a,b) else 0) := by
      intro a b
      rw [count_cons_pair]
      by_cases h : (s, u) = (a, b)
      · simp [h]
        ring
      · simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih]
    have hS : (∑ a, ∑ b, (if (s, u) = (a, b) then c (a, b) else 0)) =
        c (s, u) := by
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hb
          have hne : (s, u) ≠ (s, b) := by
            intro h
            exact hb (congrArg Prod.snd h).symm
          simp [hne]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        have hne : (s, u) ≠ (a, b) := by
          intro h
          exact ha (congrArg Prod.fst h).symm
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hS, walkWeight]
    ring

private theorem closed_walk_weight_nonneg (c : Fin N × Fin N → ℝ)
    (hcycle : ∀ C : SimpleDirectedCycle G, 0 ≤ ∑ x : ↥C.vertices, c (x.val, (C.next x).val))
    {s es} (h : WalkValid G s es s) :
    0 ≤ walkWeight c es := by
  classical
  have hcirc := circulation_sum_nonneg_of_cycles G
    (fun a b => ((es.count (a, b) : ℕ) : ℝ)) (fun a b => c (a, b))
    (fun a b => by positivity)
    (fun a b hnot => by
      have hc0 : es.count (a, b) = 0 := by
        by_contra hne
        have hmem : (a, b) ∈ es := by
          by_contra hnotmem
          exact hne ((List.count_eq_zero).mpr hnotmem)
        exact hnot (walkValid_edges h (a, b) hmem)
      simp [hc0])
    (fun a => by
      have hdiff := walkValid_balance_diff h a
      linarith only [hdiff])
    hcycle
  rw [← sum_count_mul c es]
  exact hcirc

private theorem walkWeight_ofFn (c : Fin N × Fin N → ℝ) {len : ℕ}
    (f : Fin len → Fin N × Fin N) :
    walkWeight c (List.ofFn f) = ∑ i, c (f i) := by
  simp [walkWeight, List.map_ofFn, List.sum_ofFn]

private theorem walkValid_of_pathFn {len : ℕ} (f : Fin (len + 1) → Fin N)
    (h : ∀ i : Fin len, G (f i.castSucc) (f i.succ)) :
    WalkValid G (f 0) (List.ofFn (fun i : Fin len => (f i.castSucc, f i.succ)))
      (f (Fin.last len)) := by
  induction len with
  | zero =>
    simp only [List.ofFn_zero]
    have h0 : (0 : Fin 1) = Fin.last 0 := by apply Fin.ext; rfl
    rw [show f (Fin.last 0) = f 0 from congrArg f h0]
    exact WalkValid.nil (f 0)
  | succ len ih =>
    rw [List.ofFn_succ]
    have htail := ih (fun j : Fin (len + 1) => f j.succ)
      (fun i : Fin len => by
        have he := h i.succ
        have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        rw [← hidx] at he
        exact he)
    refine WalkValid.cons ?_ (by simpa using htail)
    have he := h 0
    convert he using 2
    apply Fin.ext
    rfl

theorem exists_potential_of_cycle_nonneg
    (G : Fin N → Fin N → Prop) (c : Fin N × Fin N → ℝ)
    (hcycle : ∀ C : SimpleDirectedCycle G,
      0 ≤ ∑ x : ↥C.vertices, c (x.val, (C.next x).val)) :
    ∃ ψ : Fin N → ℝ, ∀ a b, G a b → ψ a - ψ b ≤ c (a, b) := by
  classical
  by_cases hN : N = 0
  · subst hN
    exact ⟨fun a => a.elim0, by intro a; exact a.elim0⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let Pset (v : Fin N) : Finset (PathIndex N) :=
      Finset.univ.filter (fun p => IsSimplePath G p ∧ p.2 (Fin.last p.1.val) = v)
    have hPne (v : Fin N) : (Pset v).Nonempty := by
      let k0 : Fin N := ⟨0, hNpos⟩
      let f0 : Fin (k0.val + 1) → Fin N := fun _ => v
      let p0 : PathIndex N := ⟨k0, f0⟩
      refine ⟨p0, ?_⟩
      simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · constructor
        · intro i j _
          apply Fin.ext
          have hi : i.val < 1 := by
            have := i.isLt
            simp only [p0, k0] at this
            exact this
          have hj : j.val < 1 := by
            have := j.isLt
            simp only [p0, k0] at this
            exact this
          omega
        · intro i
          exact Fin.elim0 i
      · rfl
    have hmin (v : Fin N) : ∃ p : PathIndex N, p ∈ Pset v ∧
        ∀ q ∈ Pset v, pathWeight c p ≤ pathWeight c q := by
      obtain ⟨p, hp, hle⟩ := Finset.exists_min_image (Pset v) (fun p => pathWeight c p)
        (hPne v)
      exact ⟨p, hp, hle⟩
    choose pmin hpminMem hpminLe using hmin
    let dist (v : Fin N) := pathWeight c (pmin v)
    have hp_simple (v : Fin N) : IsSimplePath G (pmin v) :=
      (Finset.mem_filter.mp (hpminMem v)).2.1
    have hp_end (v : Fin N) : (pmin v).2 (Fin.last (pmin v).1.val) = v :=
      (Finset.mem_filter.mp (hpminMem v)).2.2
    have hdist_le (v : Fin N) (q : PathIndex N) (hq : IsSimplePath G q)
        (hqend : q.2 (Fin.last q.1.val) = v) : dist v ≤ pathWeight c q := by
      have hmem : q ∈ Pset v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hqend⟩
      exact hpminLe v q hmem
    refine ⟨fun a => -dist a, ?_⟩
    intro a b hab
    have hineq : dist b ≤ dist a + c (a, b) := by
      let p := pmin a
      let k := p.1.val
      have hps := hp_simple a
      have hpe := hp_end a
      by_cases hb : ∃ i : Fin (k + 1), p.2 i = b
      · obtain ⟨i0, hi0⟩ := hb
        let m := i0.val
        have hmk : m ≤ k := by
          have := i0.isLt
          omega
        let fPre : Fin (m + 1) → Fin N := fun j => p.2 ⟨j.val, by omega⟩
        let qPre : PathIndex N := ⟨⟨m, by have := p.1.isLt; omega⟩, fPre⟩
        have hqPre_simple : IsSimplePath G qPre := by
          constructor
          · intro j l hjl
            have h1 := hps.1 hjl
            exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h1)
          · intro j
            have hjlt : j.val < m := j.isLt
            have hjltk : j.val < k := by omega
            let kidx : Fin k := ⟨j.val, hjltk⟩
            have he := hps.2 kidx
            have h1 : fPre j.castSucc = p.2 kidx.castSucc :=
              congrArg p.2 (Fin.ext rfl)
            have h2 : fPre j.succ = p.2 kidx.succ :=
              congrArg p.2 (Fin.ext rfl)
            change G (fPre j.castSucc) (fPre j.succ)
            rw [h1, h2]
            exact he
        have hqPre_end : qPre.2 (Fin.last qPre.1.val) = b := by
          change p.2 ⟨m, by omega⟩ = b
          have hi : (⟨m, by omega⟩ : Fin (k + 1)) = i0 := Fin.ext rfl
          rw [hi]
          exact hi0
        have hqPre_weight : pathWeight c qPre =
            ∑ j ∈ Finset.range m, edgeCost c p j := by
          rw [pathWeight_eq_sum_range]
          apply Finset.sum_congr rfl
          intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          have hjltq : j < qPre.1.val := by simpa [qPre] using hjlt
          have hjk : j < p.1.val := by omega
          simp only [edgeCost, hjltq, hjk, ↓reduceDIte]
          congr 1
        let fSuf : Fin ((k - m) + 1) → Fin N := fun t => p.2 ⟨m + t.val, by omega⟩
        have hfSuf_edges : ∀ t : Fin (k - m),
            G (fSuf t.castSucc) (fSuf t.succ) := by
          intro t
          have htm : m + t.val < k := by have := t.isLt; omega
          let kidx : Fin k := ⟨m + t.val, htm⟩
          have he := hps.2 kidx
          have h1 : fSuf t.castSucc = p.2 kidx.castSucc :=
            congrArg p.2 (Fin.ext rfl)
          have h2 : fSuf t.succ = p.2 kidx.succ :=
            congrArg p.2 (Fin.ext rfl)
          rw [h1, h2]
          exact he
        let esSuf : List (Fin N × Fin N) :=
          List.ofFn (fun t : Fin (k - m) => (fSuf t.castSucc, fSuf t.succ))
        have hSuf_walk0 : WalkValid G (fSuf 0) esSuf (fSuf (Fin.last (k - m))) :=
          walkValid_of_pathFn fSuf hfSuf_edges
        have hSuf_start : fSuf 0 = b := by
          change p.2 ⟨m + 0, by omega⟩ = b
          have hidx : (⟨m + 0, by omega⟩ : Fin (k + 1)) = i0 := by
            apply Fin.ext
            simp [m]
          rw [hidx]
          exact hi0
        have hSuf_end : fSuf (Fin.last (k - m)) = a := by
          have hidx : (⟨m + (Fin.last (k - m)).val, by omega⟩ : Fin (k + 1)) =
              Fin.last k := by
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          have hf : fSuf (Fin.last (k - m)) =
              p.2 ⟨m + (Fin.last (k - m)).val, by omega⟩ := rfl
          rw [hf, hidx]
          exact hpe
        have hClosedWalk : WalkValid G b (esSuf ++ [(a, b)]) b := by
          have h1 : WalkValid G b esSuf a := by
            have := hSuf_walk0
            rwa [hSuf_start, hSuf_end] at this
          have h2 : WalkValid G a [(a, b)] b :=
            WalkValid.cons (s := a) (u := b) hab (WalkValid.nil b)
          exact walkValid_append h1 h2
        have hSuf_weight : walkWeight c esSuf =
            ∑ j ∈ Finset.range (k - m), edgeCost c p (m + j) := by
          rw [walkWeight_ofFn]
          calc (∑ t : Fin (k - m), c (fSuf t.castSucc, fSuf t.succ))
              = ∑ t : Fin (k - m), edgeCost c p (m + t.val) := by
                apply Finset.sum_congr rfl
                intro t _
                have htm : m + t.val < p.1.val := by have := t.isLt; omega
                simp only [edgeCost, htm, ↓reduceDIte]
                congr 1
            _ = ∑ j ∈ Finset.range (k - m), edgeCost c p (m + j) :=
                Fin.sum_univ_eq_sum_range (fun j => edgeCost c p (m + j)) (k - m)
        have hclosed_nonneg : 0 ≤ walkWeight c esSuf + c (a, b) := by
          have hcl := closed_walk_weight_nonneg c hcycle hClosedWalk
          rw [walkWeight_append] at hcl
          simpa [walkWeight] using hcl
        rw [hSuf_weight] at hclosed_nonneg
        have hdist_b : dist b ≤ pathWeight c qPre :=
          hdist_le b qPre hqPre_simple hqPre_end
        have hsplit2 : pathWeight c p =
            (∑ j ∈ Finset.range m, edgeCost c p j) +
              ∑ j ∈ Finset.range (k - m), edgeCost c p (m + j) := by
          rw [pathWeight_eq_sum_range]
          have hmk' : m + (k - m) = k := Nat.add_sub_of_le hmk
          have hs := Finset.sum_range_add (f := fun j => edgeCost c p j) m (k - m)
          rw [hmk'] at hs
          exact hs
        have hdist_def : dist a = pathWeight c p := rfl
        linarith only [hdist_b, hqPre_weight, hsplit2, hclosed_nonneg, hdist_def]
      · push Not at hb
        have hlast : G (p.2 (Fin.last p.1.val)) b := by
          rw [hpe]
          exact hab
        obtain ⟨q, hq_simple, hq_end, hq_weight⟩ :=
          extend_simplePath hps hb hlast c
        have hq_weight' : pathWeight c q = pathWeight c p + c (a, b) := by
          rw [hq_weight, hpe]
        have hb_le := hdist_le b q hq_simple hq_end
        have hdist_def : dist a = pathWeight c p := rfl
        linarith only [hb_le, hq_weight', hdist_def]
    change -dist a - -dist b ≤ c (a, b)
    linarith only [hineq]

/-- Gate 1: the extremal tree family (maximum score on `S`, minimum score
off `S`) admits a Bellman–Ford potential for the binary cut. -/
theorem extremeFamily_binaryCutPotential
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (_hS : S.Nonempty) (_hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, ∃ ψ : Fin N → ℝ,
      (∀ l ∈ S, ∀ T : RootedTree G l,
        cutTreeScore T d ≤ cutTreeScore (α l) d) ∧
      (∀ r, r ∉ S → ∀ T : RootedTree G r,
        cutTreeScore (α r) d ≤ cutTreeScore T d) ∧
      BinaryCutPotential G S d α ψ := by
  classical
  obtain ⟨α, hMax, hMin⟩ := exists_extremeFamily hConn S d
  let c : Fin N × Fin N → ℝ := fun e =>
    (cutIndicator S e.1 - cutIndicator S e.2) * (G_factor d α e.1 + d e)
  have hcycle : ∀ C : SimpleDirectedCycle G,
      0 ≤ ∑ x : ↥C.vertices, c (x.val, (C.next x).val) := by
    intro C
    have hineq := extremeFamily_cycle_inequality hConn S hG C d α hMax hMin
    have hsplit : (∑ x : ↥C.vertices, c (x.val, (C.next x).val)) =
        (∑ x : ↥C.vertices, if x.val ∈ S then
            (G_factor d α x.val + d (x.val, (C.next x).val)) else 0) -
          (∑ x : ↥C.vertices, if x.val ∈ S then 0 else
            (G_factor d α x.val + d (x.val, (C.next x).val))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hcross : (x.val ∈ S ↔ (C.next x).val ∉ S) := hG _ _ (C.edge x)
      by_cases hx : x.val ∈ S
      · have hxn : (C.next x).val ∉ S := hcross.mp hx
        simp [c, cutIndicator, hx, hxn]
      · have hxn : (C.next x).val ∈ S := not_not.mp (mt hcross.mpr hx)
        simp [c, cutIndicator, hx, hxn]
    rw [hsplit]
    linarith only [hineq]
  obtain ⟨ψ, hψ⟩ := exists_potential_of_cycle_nonneg G c hcycle
  exact ⟨α, ψ, hMax, hMin, by
    intro a b hab
    exact hψ a b hab⟩

/-- Re-expose the potential-to-bound step from `BipartiteCutC` for arbitrary
dominant tree families. -/
theorem binaryCutBound_of_dominant_potential [DecidableRel G]
    {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ} {α : TreeFamily G} {ψ : Fin N → ℝ}
    (hα : IsDominant G α) (hψ : BinaryCutPotential G S d α ψ) :
    BinaryCutBound G S d α := by
  classical
  let θ (β : TreeFamily G) : ℝ := if β = α then 1 else 0
  have hθ : UniqueWeights G θ := by
    refine ⟨fun β => ?_, fun β hβ => ?_, by simp [θ]⟩
    · by_cases h : β = α <;> simp [θ, h]
    · have h : β ≠ α := fun he => hβ (he.symm ▸ isDominant_implies_unique hα)
      simp [θ, h]
  have h := globalW_potential_implies_adjObs_bound G (cutIndicator S) d θ hθ ψ
    (by
      intro a b hab
      simpa [θ, ite_mul] using hψ a b hab)
  intro W hW
  simpa [θ, ite_mul] using (h W fun a b hab => (hW a b hab).le).1

/-- Gate 2 combinational exit: any dominant family with a binary-cut potential
immediately yields the pure-bipartite all-`N` binary-cut bound and the Eq. (8)
adjoint covariance bound at every positive rate vector. -/
theorem bipartite_allN_conjectureC_of_dominant_potential [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (_hS : S.Nonempty) (_hSc : Sᶜ.Nonempty)
    (_hG : PureBipartite G S) (d : Fin N × Fin N → ℝ)
    (α : TreeFamily G) (ψ : Fin N → ℝ)
    (hα : IsDominant G α) (hψ : BinaryCutPotential G S d α ψ) :
    BinaryCutBound G S d α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  have hbound := binaryCutBound_of_dominant_potential hα hψ
  refine ⟨hbound, ?_⟩
  intro W hW
  let u : Fin N → ℝ := adjObs G W (cutIndicator S)
  have htree : ∀ r, 0 < treeSum G W r := treeSum_pos_of_connected G W hConn hW
  have hu : ∑ r, u r = 0 := sum_adjObs_eq_zero G W (cutIndicator S)
  have hz : (∑ r, u r * F_vec G W d r) ≤ ∑ r, u r * G_factor d α r := hbound W hW
  dsimp only
  exact (eq8_div_iff_zeroSum_bound G W htree d u hu α).mpr hz

/-- Packaged gate 2 exit with the existential family hypothesis. -/
theorem bipartite_allN_conjectureC_of_exists_dominant_potential [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (d : Fin N × Fin N → ℝ)
    (h : ∃ α : TreeFamily G, IsDominant G α ∧
      ∃ ψ : Fin N → ℝ, BinaryCutPotential G S d α ψ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ BinaryCutBound G S d α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨α, hα, ψ, hψ⟩ := h
  obtain ⟨hbound, hEq8⟩ :=
    bipartite_allN_conjectureC_of_dominant_potential hConn S hS hSc hG d α ψ hα hψ
  exact ⟨α, hα, hbound, hEq8⟩

end

end FancherHorowitz
