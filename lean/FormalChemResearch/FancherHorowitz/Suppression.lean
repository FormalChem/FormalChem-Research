module

public import FormalChemResearch.FancherHorowitz.PairContraction

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : Fin N → Fin N → ℝ}
variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

structure Suppressible (H : Fin N → Fin N → Prop) (first mid last : Fin N) : Prop where
  incoming : H first mid
  outgoing : H mid last
  incoming_unique (i : Fin N) : H i mid → i = first
  outgoing_unique (i : Fin N) : H mid i → i = last
  ends_distinct : first ≠ last
  target_distinct : last ≠ mid

abbrev addReturnArc (H : Fin N → Fin N → Prop) (i j : Fin N) :=
  fun x y => H x y ∨ (x = j ∧ y = i)

theorem tree_not_two_cycle {H : Fin N → Fin N → Prop}
    (T : Row H r) {x y : Fin N} (hxy : x ≠ y)
    (hx : T.parent x = y) (hy : T.parent y = x) : False := by
  have hxr : x ≠ r := fun h =>
    hxy (h.trans (T.root_fixed.symm.trans ((congrArg T.parent h.symm).trans hx)))
  have hyr : y ≠ r := fun h =>
    hxy (hy.symm.trans ((congrArg T.parent h).trans (T.root_fixed.trans h.symm)))
  have h (k : ℕ) : (T.parent^[k]) x ≠ r ∧ (T.parent^[k]) y ≠ r := by
    induction k with
    | zero => exact ⟨hxr, hyr⟩
    | succ k ih => simpa only [Function.iterate_succ_apply, hx, hy] using ih.symm
  exact (h N).1 (T.reaches_root x)

theorem tree_exists_parent_of_root {H : Fin N → Fin N → Prop}
    (T : Row H r) {x : Fin N} (hx : x ≠ r) :
    ∃ v, v ≠ r ∧ T.parent v = r := by
  by_contra! h
  have hiter (k : ℕ) : (T.parent^[k]) x ≠ r := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hiter N (T.reaches_root x)

def redirectTreeLeaf {H J : Fin N → Fin N → Prop} (T : Row H r) {v d : Fin N}
    (hvr : v ≠ r) (hn : ∀ x, x ≠ v → T.parent x ≠ v) (hd : d ≠ v) (hnew : J v d)
    (hkeep : ∀ i, i ≠ r → i ≠ v → J i (T.parent i)) : Row J r := by
  let p := fun i => if i = v then d else T.parent i
  have hpr : p r = r := by simp [p,hvr.symm,T.root_fixed]

  have hiter (k : ℕ) (x : Fin N) (hx : x ≠ v) :
      (p^[k]) x = (T.parent^[k]) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show p x = T.parent x from ite_eq_right hx, ih _ (hn x hx)]
  refine Row.ofSteps p hpr (fun x hx => ?_) (fun x => ?_)
  · by_cases hxv : x = v
    · simpa [p, hxv] using hnew
    · simpa [p, hxv] using hkeep x hx hxv
  · by_cases hxv : x = v
    · exact iterate_eq_fixed_of_exists hpr ⟨N + 1, by
        rw [Function.iterate_succ_apply, show p x = d from ite_eq_left hxv,
          hiter N d hd, T.reaches_root d]⟩
    · rw [hiter N x hxv, T.reaches_root x]

theorem innerArc_iff (hπ : PairFiber π a b) {H : Fin N → Fin N → Prop}
    (hl : ∀ x, ¬ H x x) (T : Row H r) :
    (∃ x, x ≠ r ∧ π (T.parent x) = π x) ↔
      (a ≠ r ∧ T.parent a = b) ∨ (b ≠ r ∧ T.parent b = a) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    rcases hπ.cases hp.symm with he | ⟨he, he'⟩ | ⟨he, he'⟩
    · exact (hl x (by simpa only [← he] using T.valid_edge x hx)).elim
    · exact Or.inl ⟨he ▸ hx, he ▸ he'⟩
    · exact Or.inr ⟨he ▸ hx, he ▸ he'⟩
  · rintro (⟨ha, hp⟩ | ⟨hb, hp⟩)
    · exact ⟨a, ha, hp ▸ hπ.same.symm⟩
    · exact ⟨b, hb, hp ▸ hπ.same⟩

theorem returnGraph_loopless (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x) :
    ∀ x, ¬ addReturnArc G a b x x := by
  intro x h
  exact h.elim (hl x) (fun e => hπ.distinct (e.2.symm.trans e.1))

def suppressionToSlice (hπ : PairFiber π a b) (hv : Suppressible G a b c)
    (T : Row G r) : {t : Row (addReturnArc G a b) r //
      ∃ i, i ≠ r ∧ π (t.parent i) = π i} := by
  classical
  by_cases hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · exact ⟨⟨T.parent, T.legal.1,fun i hi => .inl (T.valid_edge i hi)⟩,hT⟩

  · have hbr : b ≠ r := by
      intro he
      obtain ⟨x, hx, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq he)
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp, ← he] using T.valid_edge x hx)
      exact hT ⟨x, hx, by rw [hp, hxa, ← he, hπ.same]⟩
    have hno (x : Fin N) (hxb : x ≠ b) : T.parent x ≠ b := by
      intro hp
      have hxr : x ≠ r := fun h => hxb (h.trans ((T.root_fixed.symm.trans (congrArg T.parent h.symm)).trans hp))
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp] using T.valid_edge x hxr)
      exact hT ⟨x, hxr, by rw [hp, hxa, hπ.same]⟩
    let U : Row (addReturnArc G a b) r :=
      redirectTreeLeaf T hbr hno hπ.distinct (Or.inr ⟨rfl, rfl⟩)
      (fun x hx _ => Or.inl (T.valid_edge x hx))
    exact ⟨U, b, hbr, by change π (if b = b then a else T.parent b) = π b; simp [hπ.same]⟩

theorem suppressionToSlice_parent (hπ : PairFiber π a b)
    (hv : Suppressible G a b c) (T : Row G r) (x : Fin N) :
    (suppressionToSlice hπ hv T).val.parent x =
      if (∃ z, z ≠ r ∧ π (T.parent z) = π z) then T.parent x
      else if x = b then a else T.parent x := by
  classical
  unfold suppressionToSlice
  split <;> rfl

def suppressionFromSlice (hπ : PairFiber π a b) (hv : Suppressible G a b c)
    (U : Row (addReturnArc G a b) r) : Row G r := by

  classical
  by_cases hp : U.parent b = a
  · have hbr : b ≠ r := fun h =>
      hπ.distinct (hp.symm.trans ((congrArg U.parent h).trans (U.root_fixed.trans h.symm)))
    have hno (x : Fin N) (hxb : x ≠ b) : U.parent x ≠ b := by
      intro hx
      have hxr : x ≠ r := fun h => hxb (h.trans ((U.root_fixed.symm.trans (congrArg U.parent h.symm)).trans hx))
      have hvalid : addReturnArc G a b x b := by simpa only [hx] using U.valid_edge x hxr
      have hxa : x = a := hv.incoming_unique x (hvalid.resolve_right fun h => hxb h.1)
      exact tree_not_two_cycle U hxb hx (hp.trans hxa.symm)
    exact redirectTreeLeaf U hbr hno hv.target_distinct hv.outgoing
      (fun x hx hxb => (U.valid_edge x hx).resolve_right fun he => hxb he.1)
  · exact ⟨U.parent, U.legal.1, fun x hx => (U.valid_edge x hx).resolve_right
      (fun he => hp (he.1 ▸ he.2))⟩

theorem suppressionFromSlice_parent (hπ : PairFiber π a b) (hv : Suppressible G a b c)
    (U : Row (addReturnArc G a b) r) (x : Fin N) :
    (suppressionFromSlice hπ hv U).parent x =
      if U.parent b = a ∧ x = b then c else U.parent x := by
  classical
  unfold suppressionFromSlice
  split <;> simp_all [redirectTreeLeaf,Row.ofSteps]

def suppressionSliceEquiv (hπ : PairFiber π a b) (hl : ∀ i, ¬ G i i)
    (hv : Suppressible G a b c) :
    Row G r ≃ {t : Row (addReturnArc G a b) r // ∃ i, i ≠ r ∧ π (t.parent i) = π i} where
  toFun t := suppressionToSlice hπ hv t
  invFun t := suppressionFromSlice hπ hv t.val

  left_inv T := by
    classical
    apply Row.ext
    funext x
    rw [suppressionFromSlice_parent, suppressionToSlice_parent, suppressionToSlice_parent]
    split
    · have hba : T.parent b ≠ a := by
        by_cases hbr : b = r
        · simpa only [hbr, T.root_fixed] using hπ.distinct.symm
        · rw [hv.outgoing_unique _ (T.valid_edge b hbr)]
          exact hv.ends_distinct.symm
      rw [ite_eq_right (fun he => hba he.1)]
    · rename_i h
      by_cases hxb : x = b
      · have hbr : b ≠ r := by
          intro he
          obtain ⟨y, hy, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq he)
          have hya : y = a := hv.incoming_unique y
            (by simpa only [hp, ← he] using T.valid_edge y hy)
          exact h ⟨y, hy, by rw [hp, hya, ← he, hπ.same]⟩
        simpa [h, hxb] using (hv.outgoing_unique _ (T.valid_edge b hbr)).symm
      · simp [hxb]
  right_inv U := by
    classical
    apply Subtype.ext
    apply Row.ext
    funext x
    rw [suppressionToSlice_parent]
    by_cases hba : U.val.parent b = a
    · have hno : ¬ (∃ y, y ≠ r ∧ π ((suppressionFromSlice hπ hv U.val).parent y) = π y) := by
        rw [innerArc_iff hπ hl]
        rintro (⟨_, hp⟩ | ⟨_, hp⟩)
        · rw [suppressionFromSlice_parent, ite_eq_right (fun h => hπ.distinct h.2)] at hp
          exact tree_not_two_cycle U.val hπ.distinct hp hba
        · rw [suppressionFromSlice_parent, ite_eq_left ⟨hba, rfl⟩] at hp
          exact hv.ends_distinct hp.symm
      rw [ite_eq_right hno]
      by_cases hxb : x = b
      · rw [ite_eq_left hxb, hxb, hba]
      · rw [ite_eq_right hxb, suppressionFromSlice_parent, ite_eq_right (fun h => hxb h.2)]
    · have hp (y : Fin N) : (suppressionFromSlice hπ hv U.val).parent y = U.val.parent y := by
        simp [suppressionFromSlice_parent, hba]
      have hinner : ∃ y, y ≠ r ∧ π ((suppressionFromSlice hπ hv U.val).parent y) = π y := by
        simpa only [hp] using U.property
      rw [ite_eq_left hinner, hp]

def returnArcWeight (a b c : Fin N) (w : Fin N → Fin N → ℝ) :=
  fun i j => if i = b then (if j = a then w b c else w a b)
    else if i = a ∧ j = b then w b c else w i j

theorem suppression_treeWeight_identity (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (w : Fin N → Fin N → ℝ) (T : Row G r) :
    (if r = b then w b c else 1) * rowMass w T =
      (if r = b then w a b else 1) *
        rowMass (returnArcWeight a b c w) (suppressionToSlice hπ hv T).val := by
  classical
  let U := (suppressionToSlice hπ hv T).val
  let S := Finset.univ.erase r
  by_cases hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · have hp (x : Fin N) : U.parent x = T.parent x := by
      rw [suppressionToSlice_parent, ite_eq_left hT]
    have hab := ((innerArc_iff hπ hl T).1 hT).resolve_right (fun h =>
      hv.ends_distinct ((hv.outgoing_unique _ (T.valid_edge b h.1)).symm.trans h.2).symm)
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab.1, Finset.mem_univ _⟩
    have hab' : returnArcWeight a b c w a (U.parent a) = w b c := by
      simp [returnArcWeight, hp, hab.2, hπ.distinct]
    have hrest : ∀ x ∈ (S.erase a).erase b,
        w x (T.parent x) = returnArcWeight a b c w x (U.parent x) := by
      intro x hx
      have hxB := (Finset.mem_erase.mp hx).1
      have hxA := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [returnArcWeight, hp, hxA, hxB]
    change (if r = b then w b c else 1) * (∏ x ∈ S, w x (T.parent x)) = _
    change _ = (if r = b then w a b else 1) *
      (∏ x ∈ S, returnArcWeight a b c w x (U.parent x))
    rw [← Finset.prod_erase_mul _ _ haS, ← Finset.prod_erase_mul _ _ haS, hab.2, hab']
    by_cases hr : r = b
    · have hbS : b ∉ S.erase a := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 hr.symm
      rw [Finset.erase_eq_of_notMem hbS] at hrest
      rw [Finset.prod_congr rfl hrest, ite_eq_left hr, ite_eq_left hr]
      ring
    · have hr' : b ≠ r := Ne.symm hr
      have hbS : b ∈ S.erase a := Finset.mem_erase.mpr
        ⟨hπ.distinct.symm, Finset.mem_erase.mpr ⟨hr', Finset.mem_univ _⟩⟩
      have hbc : T.parent b = c := hv.outgoing_unique _ (T.valid_edge b hr')
      have hbc' : returnArcWeight a b c w b (U.parent b) = w a b := by
        simp [returnArcWeight, hp, hbc, hv.ends_distinct.symm]
      rw [← Finset.prod_erase_mul _ _ hbS, ← Finset.prod_erase_mul _ _ hbS, hbc, hbc',
        Finset.prod_congr rfl hrest, ite_eq_right hr, ite_eq_right hr]
      ring
  · have hr : r ≠ b := by
      intro h
      obtain ⟨x, hx, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq h.symm)
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp, h] using T.valid_edge x hx)
      exact hT ⟨x, hx, by rw [hp, hxa, h, hπ.same]⟩
    rw [ite_eq_right hr, ite_eq_right hr, one_mul, one_mul]
    unfold rowMass Exchange.productScore
    apply Finset.prod_congr rfl
    intro x hx
    have hxR := (Finset.mem_erase.mp hx).1
    have hp : U.parent x = if x = b then a else T.parent x := by
      rw [suppressionToSlice_parent, ite_eq_right hT]
    by_cases hxB : x = b
    · subst x
      change w b (T.parent b) = returnArcWeight a b c w b (U.parent b)
      rw [hp, ite_eq_left (show b = b from rfl)]
      simpa [returnArcWeight] using congrArg (w b) (hv.outgoing_unique _ (T.valid_edge b hr.symm))
    · have hnot : ¬ (x = a ∧ T.parent x = b) := fun h =>
        hT ⟨x, hxR, by rw [h.2, h.1, hπ.same]⟩
      rw [hp, ite_eq_right hxB, returnArcWeight, ite_eq_right hxB, ite_eq_right hnot]

def suppressionTreeEquiv (hπ : PairFiber π a b) (hl : ∀ i, ¬ G i i)
    (hv : Suppressible G a b c) (hq : ∀ i j, G i j → π i ≠ π j → 0 < q i j)
    (hs : ∀ i j, ¬ G i j → q i j = 0) :
    LabelledRow (contractedDigraph π q) (π r) ≃ Row G r := by
  refine Equiv.trans (contractionTreeEquiv hπ (.inl hv.incoming) (.inr ⟨rfl,rfl⟩)
    (returnGraph_loopless hπ hl) ?_ ?_) (suppressionSliceEquiv hπ hl hv).symm
  · exact fun i j h hi => hq i j (h.resolve_right fun e => hi (by rw [e.1,e.2,hπ.same])) hi
  · exact fun i j h => hs i j (fun e => h (.inl e))
end

end FormalChemResearch.FancherHorowitz.FiniteGraph
