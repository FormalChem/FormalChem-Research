module

public import FormalChemResearch.FancherHorowitz.Spanning

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section
variable {N : ℕ} {H : Fin N → Fin N → Prop}

def attachVertex [NeZero N] (G : Fin N → Fin N → Prop) :=
  Fin.lastCases (motive := fun _ => Fin (N+1) → Prop)
    (Fin.lastCases False (· = (0 : Fin N)))
    (fun i : Fin N => Fin.lastCases (i = 0) (G i))

instance [NeZero N] [DecidableRel H] : DecidableRel (attachVertex H) := by
  classical exact fun _ _ => inferInstance

def attachVertexRates (rates : Fin N → Fin N → ℝ) :=
  Fin.lastCases (motive := fun _ => Fin (N+1) → ℝ)
    (fun _ => 1) (fun i : Fin N => Fin.lastCases 1 (rates i))

private theorem attached_loopless [NeZero N] (hH : ∀ v, ¬ H v v) :
    ∀ v, ¬ attachVertex H v v := by
  intro v
  refine Fin.lastCases ?_ (fun u => ?_) v
  · simp [attachVertex]
  · simpa [attachVertex] using hH u

private theorem attachVertexRates_pos [NeZero N] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) :
    ∀ u v, attachVertex H u v → 0 < attachVertexRates W u v := by
  intro u v
  refine Fin.lastCases (by simp [attachVertexRates]) (fun i => ?_) u
  refine Fin.lastCases (by simp [attachVertexRates]) (fun j => ?_) v
  simpa [attachVertex, attachVertexRates] using hW i j

def attachTree [NeZero N] {r : Fin N} (T : Row H r) : Row (attachVertex H) r.castSucc :=
  Row.ofSteps (Fin.lastCases (0 : Fin N).castSucc (Fin.castSucc ∘ T.parent))
    (by simp [T.root_fixed]) (by

    intro v
    refine Fin.lastCases (by simp only [Fin.lastCases_last, attachVertex,
      Fin.lastCases_castSucc]; exact fun _ => True.intro) (fun i hi => ?_) v
    simpa [attachVertex] using T.valid_edge i (fun he => hi (congrArg Fin.castSucc he))

    ) (by

    let p (v : Fin (N + 1)) := Fin.lastCases (motive := fun _ => Fin (N + 1)) (Fin.castSucc (0 : Fin N))
      (fun i => (T.parent i).castSucc) v
    have hcomm : Function.Semiconj Fin.castSucc T.parent p := by intro v; simp [p]
    intro v
    change (p^[N + 1]) v = _
    refine Fin.lastCases ?_ (fun i => ?_) v
    · rw [Function.iterate_succ_apply]
      simp only [p, Fin.lastCases_last]
      change (p^[N]) (Fin.castSucc (0 : Fin N)) = _
      rw [← hcomm.iterate_right N _, T.reaches_root]
    · rw [Function.iterate_succ_apply', ← hcomm.iterate_right N _, T.reaches_root]
      simp [p, T.root_fixed]

    )

private theorem attachTree_last_parent [NeZero N] {r : Fin N}
    (T : Row (attachVertex H) r.castSucc) :
    T.parent (Fin.last N) = Fin.castSucc (0 : Fin N) := by
  have he := T.valid_edge (Fin.last N) (Ne.symm (Fin.castSucc_ne_last _))
  refine Fin.lastCases ?_ (fun i => ?_) (T.parent (Fin.last N)) he
  · simp [attachVertex]
  · simp [attachVertex]

private theorem attachTree_parent_ne_last [NeZero N] {r : Fin N}
    (T : Row (attachVertex H) r.castSucc) (v : Fin N) :
    T.parent v.castSucc ≠ Fin.last N := by
  intro hp
  have hv : v.castSucc ≠ r.castSucc := fun he => by
    rw [he, T.root_fixed] at hp
    exact Fin.castSucc_ne_last _ hp
  have he := T.valid_edge v.castSucc hv
  rw [hp] at he
  have hv0 : v = 0 := by simpa [attachVertex] using he
  have hback : T.parent (Fin.last N) = v.castSucc := by rw [hv0, attachTree_last_parent T]
  have hiter (k : ℕ) :
      (T.parent^[k]) v.castSucc ≠ r.castSucc ∧ (T.parent^[k]) (Fin.last N) ≠ r.castSucc := by
    induction k with
    | zero => exact ⟨hv, Ne.symm (Fin.castSucc_ne_last _)⟩
    | succ k ih => simpa only [Function.iterate_succ_apply, hp, hback] using ih.symm
  exact (hiter _).1 (T.reaches_root _)

def restrictParent [NeZero N] {r : Fin N} (T : Row (attachVertex H) r.castSucc) :=
  fun i : Fin N => Fin.lastCases (motive := fun _ => Fin N) 0 id (T.parent i.castSucc)

private theorem restrictParent_cast [NeZero N] {r : Fin N}
    (T : Row (attachVertex H) r.castSucc) (v : Fin N) :
    (restrictParent T v).castSucc = T.parent v.castSucc := by
  have he := attachTree_parent_ne_last T v
  unfold restrictParent
  refine Fin.lastCases (fun h => (h rfl).elim) (fun i _ => ?_) (T.parent v.castSucc) he
  simp

def restrictTree [NeZero N] {r : Fin N} (T : Row (attachVertex H) r.castSucc) : Row H r :=
  Row.ofSteps (restrictParent T) (Fin.castSucc_injective _ (by rw [restrictParent_cast,T.root_fixed])) (by

    intro v hv
    have ht := T.valid_edge v.castSucc (fun he => hv (Fin.castSucc_injective _ he))
    rw [← restrictParent_cast] at ht
    simpa [attachVertex] using ht

    ) (by

    intro v
    have hc : Function.Semiconj Fin.castSucc (restrictParent T) T.parent := restrictParent_cast T
    have hr : restrictParent T r = r :=
      Fin.castSucc_injective _ (by rw [restrictParent_cast, T.root_fixed])
    refine fixed_reached_by_card _ _ _ hr ⟨N + 1, Fin.castSucc_injective _ ?_⟩
    rw [hc.iterate_right, T.reaches_root]

    )

def attachTreeEquiv [NeZero N] (r : Fin N) : Row H r ≃ Row (attachVertex H) r.castSucc :=
  ⟨attachTree,restrictTree,fun T =>

   Row.ext (funext fun v => by
    apply Fin.castSucc_injective _
    simpa only [restrictTree, attachTree, Row.ofSteps, Function.comp_apply, Fin.lastCases_castSucc] using
      restrictParent_cast (attachTree T) v)
  ,fun T => Row.ext (funext fun v => by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simpa [attachTree, Row.ofSteps] using (attachTree_last_parent T).symm
    · simpa only [attachTree, Row.ofSteps, Function.comp_apply, restrictTree, Fin.lastCases_castSucc] using restrictParent_cast T i)

  ⟩

def treeAtNewVertex [NeZero N] (T : Row H 0) : Row (attachVertex H) (Fin.last N) :=
  Row.ofSteps (Fin.lastCases (Fin.last N) (fun i : Fin N =>
    if i = 0 then Fin.last N else (T.parent i).castSucc)) (by simp) (by

    intro v
    refine Fin.lastCases (by simp) (fun i _ => ?_) v
    by_cases hi : i = 0
    · simp only [Fin.lastCases_castSucc, hi, ite_true, attachVertex, Fin.lastCases_last]
    · simpa only [Fin.lastCases_castSucc, hi, ite_false, attachVertex] using T.valid_edge i hi

    ) (by

    let p (v : Fin (N + 1)) := Fin.lastCases (motive := fun _ => Fin (N + 1)) (Fin.last N)
      (fun i : Fin N => if i = 0 then Fin.last N else (T.parent i).castSucc) v
    let q (v : Fin (N + 1)) : Fin N := Fin.lastCases 0 id v
    have hc : Function.Semiconj q p T.parent := by
      intro v
      refine Fin.lastCases ?_ (fun i => ?_) v
      · simpa [p, q] using T.root_fixed.symm
      · by_cases hi : i = 0
        · simp only [p, q, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq, hi, ite_true,
            T.root_fixed]
        · simp only [p, q, Fin.lastCases_castSucc, id_eq, hi, ite_false]
    intro v
    change (p^[N + 1]) v = _
    rw [Function.iterate_succ_apply']
    have h := hc.iterate_right N v
    rw [T.reaches_root] at h
    refine Fin.lastCases (fun _ => by simp [p]) (fun i hi => ?_) ((p^[N]) v) h
    simp only [q, Fin.lastCases_castSucc, id_eq] at hi
    simp only [p, Fin.lastCases_castSucc, hi, ite_true]

    )

private theorem sum_attached {α : Type} [AddCommMonoid α] (f : Fin (N + 1) → α) :
    (∑ i, f i) = (∑ i : Fin N, f i.castSucc) + f (Fin.last N) := by
  classical
  let E : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have he : Finset.univ.map E = Finset.univ.erase (Fin.last N) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [E, Finset.mem_map]
    · simp [E, Fin.castSucc_ne_last]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N)), ← he, Finset.sum_map]
  rfl

private theorem prod_attached {α : Type} [CommMonoid α] (f : Fin (N + 1) → α) :
    (∏ i, f i) = (∏ i : Fin N, f i.castSucc) * f (Fin.last N) :=
  sum_attached (α := Additive α) f

private theorem attachTree_weight [NeZero N] (W : Fin N → Fin N → ℝ)
    {r : Fin N} (T : Row H r) :
    rowMass (attachVertexRates W) (attachTree T) = rowMass W T := by
  have h (m : ℕ) (rr : Fin m) (f : Fin m → ℝ) :
      (∏ i ∈ Finset.univ.erase rr, f i) = ∏ i, if i = rr then 1 else f i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ rr), ite_eq_left rfl, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    exact (ite_eq_right (Finset.mem_erase.mp hi).1).symm
  unfold rowMass Exchange.productScore
  rw [h, h, prod_attached]
  simp only [ite_self, attachTree, Row.ofSteps, attachVertexRates,
    Fin.lastCases_last, mul_one, Fin.lastCases_castSucc]
  apply Finset.prod_congr rfl
  intro i _
  simp

private theorem attachTree_usesEdge [NeZero N] {r : Fin N} (T : Row H r)
    (e : Fin N × Fin N) :
    (attachTree T).usesEdge (e.1.castSucc, e.2.castSucc) = T.usesEdge e := by
  simp [Row.usesEdge, attachTree, Row.ofSteps]

private theorem attachVertex_P [NeZero N] [DecidableRel H] (W : Fin N → Fin N → ℝ)
    (r : Fin N) (e : Fin N × Fin N) :
    prob (attachVertex H) (attachVertexRates W) r.castSucc (e.1.castSucc, e.2.castSucc) =
      prob H W r e := by
  unfold prob partition
  rw [← (attachTreeEquiv (H := H) r).sum_comp, ← (attachTreeEquiv (H := H) r).sum_comp]
  simp only [attachTreeEquiv, Equiv.coe_fn_mk, attachTree_weight, attachTree_usesEdge]

private theorem restrictFamily_unique [NeZero N] (α : Profile (attachVertex H))
    (hα : Identifiable _ α) :
    Identifiable H (fun r => restrictTree (α r.castSucc)) := by
  classical
  intro β hβ
  let β' : Profile (attachVertex H) := Fin.lastCases (α (Fin.last N)) (fun r => attachTree (β r))
  have hα' (r : Fin N) : attachTree (restrictTree (α r.castSucc)) = α r.castSucc :=
    (attachTreeEquiv r).apply_symm_apply _
  have hmult : edgeMultiset β' = edgeMultiset α := by
    funext e
    have hc (F : Profile (attachVertex H)) :
        edgeMultiset F e =
          (∑ r : Fin N, if (F r.castSucc).usesEdge e then 1 else 0) +
          (if (F (Fin.last N)).usesEdge e then 1 else 0) := by
      unfold edgeMultiset Exchange.frequencies
      rw [Finset.card_filter, sum_attached]
      rfl
    rw [hc, hc]
    congr 1
    swap
    · simp only [β', Fin.lastCases_last]
    rcases e with ⟨u, v⟩
    refine Fin.lastCases ?_ (fun i => ?_) u
    · refine Fin.lastCases ?_ (fun j => ?_) v
      all_goals
        apply Finset.sum_congr rfl
        intro r _
        simp [Row.usesEdge, β', attachTree, Row.ofSteps, attachTree_last_parent]
    · refine Fin.lastCases ?_ (fun j => ?_) v
      · apply Finset.sum_congr rfl
        intro r _
        simp [Row.usesEdge, β', attachTree, Row.ofSteps, Function.comp_apply, attachTree_parent_ne_last]
      · have he := congrFun hβ (i, j)
        rw [edgeMultiset, edgeMultiset, Exchange.frequencies, Exchange.frequencies, Finset.card_filter, Finset.card_filter] at he
        simp only [β', Fin.lastCases_castSucc]
        have hb (r : Fin N) : (attachTree (β r)).usesEdge (i.castSucc, j.castSucc) =
            (β r).usesEdge (i, j) := attachTree_usesEdge (β r) (i, j)
        simp only [hb]
        refine he.trans ?_
        apply Finset.sum_congr rfl
        intro r _
        have hu := attachTree_usesEdge (restrictTree (α r.castSucc)) (i, j)
        rw [hα' r] at hu
        rw [hu]
        rfl
  have he := hα β' hmult
  funext r
  apply (attachTreeEquiv r).injective
  have hr := (congrFun he r.castSucc).trans (hα' r).symm
  simpa only [β', Fin.lastCases_castSucc, attachTreeEquiv, Equiv.coe_fn_mk] using hr

def attachCoefficients (w : Fin N → Fin N × Fin N → ℝ) : Fin (N+1) → Fin (N+1) × Fin (N+1) → ℝ :=
  fun (i : Fin (N+1)) (a : Fin (N+1) × Fin (N+1)) =>
    Fin.lastCases 0 (fun k : Fin N => Fin.lastCases 0 (fun u : Fin N =>
      Fin.lastCases 0 (fun v : Fin N => w k (u,v)) a.snd) a.fst) i

private theorem attachFunctional [NeZero N] (c : Fin N → Fin N × Fin N → ℝ)
    (X : Fin (N + 1) → Fin (N + 1) × Fin (N + 1) → ℝ) :
    incidenceFunctional (attachCoefficients c) X =
      incidenceFunctional c (fun r e => X r.castSucc (e.1.castSucc, e.2.castSucc)) := by
  unfold incidenceFunctional
  rw [sum_attached]
  simp only [attachCoefficients, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ e ∈ (Finset.univ : Finset (Fin (N + 1))) ×ˢ Finset.univ, _) =
    ∑ e ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ, _
  rw [Finset.sum_product, Finset.sum_product]
  rw [sum_attached]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_attached]
  simp

/-- The pendant two-cycle preserves a strict separator, with zero coefficients
at the new root and on the new edges. -/
theorem subgraph_witness_lift_succ [NeZero N] [DecidableRel H]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v)
    (hSum : ∀ r, 0 < partition H W r)
    (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (prob H W))
    (hBound : ∀ α : Profile H, Identifiable H α →
      incidenceFunctional c (entry α) ≤ B) :
    (∀ u v, attachVertex H u v → 0 < attachVertexRates W u v) ∧
    (∀ r, 0 < partition (attachVertex H) (attachVertexRates W) r) ∧
    B < incidenceFunctional (attachCoefficients c) (prob (attachVertex H) (attachVertexRates W)) ∧
    (∀ α : Profile (attachVertex H), Identifiable _ α →
      incidenceFunctional (attachCoefficients c) (entry α) ≤ B) := by
  refine ⟨attachVertexRates_pos hW, fun r => treeSum_pos_of_tree (attachVertexRates_pos hW) ?_,
    ?_, ?_⟩
  · exact Fin.lastCases ⟨treeAtNewVertex (tree_exists_of_treeSum (hSum 0)).some⟩
      (fun i => ⟨attachTree (tree_exists_of_treeSum (hSum i)).some⟩) r
  · rw [attachFunctional]
    simp only [attachVertex_P]
    exact hStrict
  · intro α hα
    rw [attachFunctional]
    have hM (r : Fin N) (e : Fin N × Fin N) :
        entry α r.castSucc (e.1.castSucc, e.2.castSucc) =
          entry (fun k => restrictTree (α k.castSucc)) r e := by
      have he := attachTree_usesEdge (restrictTree (α r.castSucc)) e
      have ht : attachTree (restrictTree (α r.castSucc)) = α r.castSucc :=
        (attachTreeEquiv r).apply_symm_apply _
      rw [ht] at he
      simp [entry, he]
    simpa only [hM] using hBound _ (restrictFamily_unique α hα)

abbrev completeDigraph (n : ℕ) : Fin n → Fin n → Prop := Ne

private theorem witness_at_larger_order {N₀ n : ℕ} (hn₀ : 0 < N₀) (hn : N₀ ≤ n)
    {H₀ : Fin N₀ → Fin N₀ → Prop} [DecidableRel H₀]
    (hLoop : ∀ v, ¬ H₀ v v)
    (W : Fin N₀ → Fin N₀ → ℝ) (hW : ∀ u v, H₀ u v → 0 < W u v)
    (hSum : ∀ r, 0 < partition H₀ W r)
    (c : Fin N₀ → Fin N₀ × Fin N₀ → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (prob H₀ W))
    (hBound : ∀ α : Profile H₀, Identifiable H₀ α →
      incidenceFunctional c (entry α) ≤ B) :
    ∃ (H : Fin n → Fin n → Prop) (dH : DecidableRel H)
      (W' : Fin n → Fin n → ℝ) (c' : Fin n → Fin n × Fin n → ℝ),
      (∀ v, ¬ H v v) ∧ (∀ u v, H u v → 0 < W' u v) ∧
      (∀ r, 0 < @partition n H dH W' r) ∧
      B < incidenceFunctional c' (@prob n H dH W') ∧
      (∀ α : Profile H, Identifiable H α →
        incidenceFunctional c' (entry α) ≤ B) := by
  induction hn with
  | refl => exact ⟨H₀, inferInstance, W, c, hLoop, hW, hSum, hStrict, hBound⟩
  | @step n hn ih =>
    obtain ⟨H, dH, W', c', hL, hp, hs, hst, hb⟩ := ih
    let _ : DecidableRel H := dH
    let _ : NeZero n := ⟨(hn₀.trans_le hn).ne'⟩
    exact ⟨attachVertex H, inferInstance, attachVertexRates W', attachCoefficients c',
      attached_loopless hL, subgraph_witness_lift_succ W' hp hs c' B hst hb⟩

/-- A strict witness at order N₀ refutes A and B on every complete digraph of
order at least N₀. -/
theorem exists_not_conjectureB_completeGraph_of_witness {N₀ n : ℕ}
    (hn₀ : 0 < N₀) (hn : N₀ ≤ n) {H₀ : Fin N₀ → Fin N₀ → Prop} [DecidableRel H₀]
    (hLoop : ∀ v, ¬ H₀ v v)
    (W : Fin N₀ → Fin N₀ → ℝ) (hW : ∀ u v, H₀ u v → 0 < W u v)
    (hSum : ∀ r, 0 < partition H₀ W r)
    (c : Fin N₀ → Fin N₀ × Fin N₀ → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (prob H₀ W))
    (hBound : ∀ α : Profile H₀, Identifiable H₀ α →
      incidenceFunctional c (entry α) ≤ B) :
    ∃ W' : Fin n → Fin n → ℝ, (∀ u v, completeDigraph n u v → 0 < W' u v) ∧
      (∀ r, 0 < partition (completeDigraph n) W' r) ∧
      ¬Hull (completeDigraph n) W' ∧ ¬CenteredHull (completeDigraph n) W' := by
  obtain ⟨H, dH, W', c', hL, hp, hs, hst, hb⟩ :=
    witness_at_larger_order hn₀ hn hLoop W hW hSum c B hStrict hBound
  let _ : DecidableRel H := dH
  exact not_conjectureA_of_subgraph_witness (H := H) (G := completeDigraph n)
    (fun u v huv he => hL u (he.symm ▸ huv)) W' hp hs c' B hst hb

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
