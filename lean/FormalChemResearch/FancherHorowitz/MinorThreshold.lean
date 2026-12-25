module

public import FormalChemResearch.FancherHorowitz.Suppression
public import FormalChemResearch.FancherHorowitz.MixtureMass

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Relation
section TreeReduction
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : Fin N → Fin N → ℝ}

section WeightedReduction

variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

def expandRate (w : ContractedChannel π q → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => if h : 0 < q i j ∧ π i ≠ π j then w ⟨(i,j),h⟩ else 1

private theorem expandRate_channel (W : ContractedChannel π q → ℝ)
    (d : ContractedChannel π q) : expandRate W d.val.1 d.val.2 = W d := by
  simp only [expandRate, dite_eq_left d.property, Prod.eta, Subtype.eta]

private theorem expandRate_pos {W : ContractedChannel π q → ℝ} (hW : ∀ d, 0 < W d)
    (x y : Fin N) : 0 < expandRate W x y := by
  unfold expandRate
  split
  · exact hW _
  · exact zero_lt_one

private theorem contractedTree_weight_expand (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : LabelledRow (contractedDigraph π q) (π r)) (W : ContractedChannel π q → ℝ) :
    rowMass (expandRate W) (expandContractedTree hπ hab hba hs T) = labelMass W T := by
  obtain ⟨z, hz⟩ := expansion_has_innerArc hπ hab hba hs T
  rw [contraction_treeWeight hπ hl hq _ hz _ _ (expandRate_channel W),
    contraction_compress_expand hπ hab hba hl hq hs T]
  have he : expandRate W z ((expandContractedTree hπ hab hba hs T).parent z) = 1 :=
    dite_eq_right fun h => h.2 hz.2.symm
  rw [he, one_mul]

private theorem score_innerArc (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : Row G r) :
    cutTreeScore T (fun e => if π e.2 = π e.1 then 1 else 0) =
      if ∃ x, x ≠ r ∧ π (T.parent x) = π x then 1 else 0 := by
  classical
  let I := (Finset.univ.erase r).filter fun x => π (T.parent x) = π x
  change (∑ x ∈ Finset.univ.erase r, if π (T.parent x) = π x then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  change (∑ _ ∈ I, (1 : ℝ)) = _
  by_cases hi : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · obtain ⟨z, hz⟩ := hi
    have hI : I = {z} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_singleton.mpr (contraction_innerTail_unique hπ hl T
          ⟨(Finset.mem_erase.mp hm).1, hp⟩ hz)
      · intro hx
        obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩, hz.2⟩
    rw [hI, Finset.sum_singleton, ite_eq_left ⟨z, hz⟩]
  · have hI : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hi ⟨x, (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
    simp [hI, hi]

private theorem contraction_dominant [DecidableRel G] (hπ : PairFiber π a b)
    (hab : G a b) (hba : G b a) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    {β : LabelledProfile (contractedDigraph π q)}
    (hd : StrictLabels (contractedDigraph π q) β) :
    Strict G (fun r => expandContractedTree hπ hab hba hs (β (π r))) := by
  classical
  obtain ⟨W, hWp, hWm⟩ := hd
  let A (e : Fin N × Fin N) : ℝ := if π e.2 = π e.1 then 1 else 0
  let B (e : Fin N × Fin N) : ℝ := Real.log (expandRate W e.1 e.2)
  apply dominant_from_lexicographic _ A B
  · intro r T
    rw [score_innerArc hπ hl, score_innerArc hπ hl,
      ite_eq_left (expansion_has_innerArc hπ hab hba hs (β (π r)))]
    split <;> norm_num
  · intro r T he hne
    rw [score_innerArc hπ hl, score_innerArc hπ hl,
      ite_eq_left (expansion_has_innerArc hπ hab hba hs (β (π r)))] at he
    have hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x := by
      by_contra hn
      simp [hn] at he
    let U := compressContractedTree hπ hl hq T hT
    have hTU : expandContractedTree hπ hab hba hs U = T :=
      contraction_expand_compress hπ hab hba hl hq hs T hT
    have hneq : U ≠ β (π r) := fun h => hne (h ▸ hTU.symm)
    apply Real.exp_lt_exp.mp
    have hp x y (_ : G x y) := expandRate_pos hWp x y
    rw [treeWeight_exp_score _ hp, treeWeight_exp_score _ hp, ← hTU,
      contractedTree_weight_expand hπ hab hba hl hq hs,
      contractedTree_weight_expand hπ hab hba hl hq hs]
    exact hWm _ _ hneq

private theorem suppression_weight_transport (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (w : Fin N → Fin N → ℝ)
    (hw : w b c ≠ 0) (W : ContractedChannel π q → ℝ)
    (he : ∀ d, returnArcWeight a b c w d.val.1 d.val.2 = W d)
    (T : LabelledRow (contractedDigraph π q) (π r)) :
    rowMass w (suppressionTreeEquiv hπ hl hv hq hs T) =
      (if r = b then w a b else w b c) * labelMass W T := by
  classical
  let U := suppressionTreeEquiv hπ hl hv hq hs T
  let S := suppressionToSlice hπ hv U
  have hbpos (x y : Fin N) (h : addReturnArc G a b x y) (hn : π x ≠ π y) :
      0 < q x y :=
    hq x y (h.resolve_right (fun h' => hn (by rw [h'.1, h'.2, hπ.same]))) hn
  have hsup (x y : Fin N) (h : ¬ addReturnArc G a b x y) : q x y = 0 :=
    hs x y fun h' => h (Or.inl h')
  let E := contractionTreeEquiv (r := r) hπ (Or.inl hv.incoming) (Or.inr ⟨rfl, rfl⟩)
    (returnGraph_loopless hπ hl) hbpos hsup
  have hE : S = E T := (suppressionSliceEquiv hπ hl hv).apply_symm_apply (E T)
  obtain ⟨z, hz⟩ := S.property
  have hp : returnArcWeight a b c w z (S.val.parent z) = w b c := by
    rcases hπ.cases hz.2.symm with h | h | h
    · exact (returnGraph_loopless hπ hl z
        (by simpa only [← h] using S.val.valid_edge z hz.1)).elim
    · rw [h.2, h.1]
      simp [returnArcWeight, hπ.distinct]
    · rw [h.2, h.1]
      simp [returnArcWeight]
  have hweight := contraction_treeWeight hπ (returnGraph_loopless hπ hl) hbpos S.val hz
    (returnArcWeight a b c w) W he
  have hcomp : compressContractedTree hπ (returnGraph_loopless hπ hl) hbpos S.val ⟨z, hz⟩ = T := by
    change E.symm S = T
    rw [hE, E.symm_apply_apply]
  rw [hp, hcomp] at hweight
  have hid := suppression_treeWeight_identity hπ hl hv w U
  change _ * rowMass w U = _ * rowMass (returnArcWeight a b c w) S.val at hid
  rw [hweight] at hid
  change rowMass w U = _
  by_cases hr : r = b
  · rw [ite_eq_left hr, ite_eq_left hr, mul_left_comm] at hid
    exact (ite_eq_left hr).symm ▸ mul_left_cancel₀ hw hid
  · simpa [hr] using hid

def suppressionExposeRate (i j : Fin N) (w : ContractedChannel π q → ℝ)
    (edge : ContractedChannel π q) :=
  fun u v => if u = j then 1 else if u = i ∧ v = j then w edge else expandRate w u v

private theorem suppression_dominant (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    {β : LabelledProfile (contractedDigraph π q)}
    (hd : StrictLabels (contractedDigraph π q) β) :
    Strict G (fun r => suppressionTreeEquiv hπ hl hv hq hs (β (π r))) := by
  obtain ⟨W, hWp, hWm⟩ := hd
  have hbc : π b ≠ π c := by
    intro h
    rcases hπ.cases h with he | he | he
    · exact hv.target_distinct he.symm
    · exact hπ.distinct he.1.symm
    · exact hv.ends_distinct he.2.symm
  let virtual : ContractedChannel π q := ⟨(b, c), hq b c hv.outgoing hbc, hbc⟩
  let w := suppressionExposeRate a b W virtual
  have hwb : w b c = 1 := by simp [w, suppressionExposeRate]
  have hwa : w a b = W virtual := by simp [w, suppressionExposeRate, hπ.distinct]
  have hw (x y : Fin N) : 0 < w x y := by
    unfold w suppressionExposeRate
    split
    · exact zero_lt_one
    · split
      · exact hWp _
      · exact expandRate_pos hWp _ _
  have he (d : ContractedChannel π q) : returnArcWeight a b c w d.val.1 d.val.2 = W d := by
    obtain ⟨⟨x, y⟩, hd⟩ := d
    by_cases hxb : x = b
    · subst x
      have hy : y = c := hv.outgoing_unique y (contractedEdge_pos_of_support hs ⟨(b, y), hd⟩)
      subst y
      simp [returnArcWeight, hv.ends_distinct.symm, hwa, virtual]
    · have hc : ¬ (x = a ∧ y = b) := fun h => hd.2 (by rw [h.1, h.2, hπ.same])
      simp only [returnArcWeight, ite_eq_right hxb, ite_eq_right hc, w, suppressionExposeRate]
      exact expandRate_channel W ⟨(x, y), hd⟩
  refine ⟨w, fun x y _ => hw x y, ?_⟩
  intro r T hT
  let E := suppressionTreeEquiv (r := r) hπ hl hv hq hs
  obtain ⟨S, rfl⟩ := E.surjective T
  have hne : S ≠ β (π r) := fun h => hT (congrArg E h)
  rw [suppression_weight_transport hπ hl hv hq hs w (hw _ _).ne' W he,
    suppression_weight_transport hπ hl hv hq hs w (hw _ _).ne' W he]
  refine mul_lt_mul_of_pos_left (hWm _ _ hne) ?_
  split <;> exact hw _ _

end WeightedReduction

section TransportMixtures

variable [DecidableRel G]
variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

def LocalObservation {D : Type*} [Fintype D] [DecidableEq D] {H : Network K D}
    {i : Fin K} (readout : LabelledRow H i → ℝ) : Prop :=
  (∃ x, ∀ t, readout t = x) ∨
    ∃ v : {j // j ≠ i}, ∃ g : D → ℝ, ∀ t, readout t = g (t.outChan v)

private theorem expansion_localObservation (x : Fin N) (f : Fin N → ℝ) :
    LocalObservation fun T : LabelledRow (contractedDigraph π q) (π r) =>
      f (expansionParent T x) := by
  by_cases hx : π x = π r
  · refine Or.inl ⟨f r, fun T => congrArg f ?_⟩
    simp [expansionParent, expansionExit, hx]
  · refine Or.inr ⟨⟨π x, hx⟩, fun d => f (if x = d.val.1 then d.val.2 else d.val.1), ?_⟩
    intro T
    simp only [expansionParent, expansionExit, dite_eq_right hx]

omit [DecidableRel G] in
private theorem suppression_localObservation (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (x : Fin N) (f : Fin N → ℝ) :
    LocalObservation fun T : LabelledRow (contractedDigraph π q) (π r) =>
      f ((suppressionTreeEquiv hπ hl hv hq hs T).parent x) := by
  classical
  let g (y : Fin N) := f (if y = a ∧ x = b then c else y)
  rcases expansion_localObservation (π := π) (q := q) (r := r) x g with h | h
  · obtain ⟨z, hz⟩ := h
    refine Or.inl ⟨z, fun T => ?_⟩
    change f ((suppressionFromSlice hπ hv (expandContractedTree hπ (Or.inl hv.incoming)
      (Or.inr ⟨rfl, rfl⟩) (fun x y h => hs x y fun he => h (Or.inl he)) T)).parent x) = z
    rw [suppressionFromSlice_parent]
    change f (if expansionParent T b = a ∧ x = b then c else expansionParent T x) = _
    by_cases hxb : x = b
    · subst x
      simpa [g] using hz T
    · simpa [g, hxb] using hz T
  · obtain ⟨j, g', hg⟩ := h
    refine Or.inr ⟨j, g', fun T => ?_⟩
    change f ((suppressionFromSlice hπ hv (expandContractedTree hπ (Or.inl hv.incoming)
      (Or.inr ⟨rfl, rfl⟩) (fun x y h => hs x y fun he => h (Or.inl he)) T)).parent x) = _
    rw [suppressionFromSlice_parent]
    change f (if expansionParent T b = a ∧ x = b then c else expansionParent T x) = _
    by_cases hxb : x = b
    · subst x
      simpa [g] using hg T
    · simpa [g, hxb] using hg T

private theorem dominantMass_via_contractedDigraph
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => rowMass ((contractedDigraph π q).aggRate contractedRates) T))
    (L : ∀ r : Fin N, LabelledRow (contractedDigraph π q) (π r) → Row G r)
    (k : ℝ) (hk : 0 ≤ k) (m : ∀ r, Row G r → ℝ)
    (hdom : ∀ β, StrictLabels (contractedDigraph π q) β → Strict G (fun r => L r (β (π r))))
    (hobs : ∀ r x (f : Fin N → ℝ), LocalObservation (fun T => f ((L r T).parent x)))
    (hrow : ∀ r (f : Row G r → ℝ), (∑ T, m r T * f T) =
      k * ∑ T, labelMass contractedRates T * f (L r T)) : DominantMass G m := by
  let M := contractedDigraph π q
  let W (d : ContractedChannel π q) := contractedRates d
  have hWp (d : ContractedChannel π q) : 0 < W d := d.property.1
  by_cases hpos : ∃ j, 0 < partition M.underlying (M.aggRate W) j
  · obtain ⟨j, hj⟩ := hpos
    let Z := partition M.underlying (M.aggRate W) j
    have hZ (r : Fin K) : labelTotal M W r = Z := by
      rw [multiTreeSum_eq_agg]
      exact balanced_treeSum_eq
        (fun u v => Finset.sum_nonneg fun d _ => (hWp d).le)
        (fun x y h => Finset.sum_eq_zero fun d hd => (h ⟨d, Network.mem_channels.mp hd⟩).elim)
        (contractedDigraph_balanced π hq hb) hj r
    obtain ⟨θ, hn, hd, ht, hm⟩ := multiConjectureADom_of_underlying M W hWp (hIH.normalize hj)
    apply dominantMass_of_indexed (fun β r => L r (β (π r))) (fun β => (k * Z) * θ β)
      (fun β => mul_nonneg (mul_nonneg hk hj.le) (hn β))
      (fun β hβ => hdom β (Classical.byContradiction fun h =>
        hβ (by rw [hd β h, mul_zero])))
    · intro r
      have he := hrow r (fun _ => 1)
      simp only [mul_one, ← Finset.mul_sum, ht] at he ⊢
      exact he.trans (by rw [← hZ (π r)]; rfl)
    · intro r e
      let F := fun T => treeIncidence (L r T) e
      have he : LocalObservation F := by
        let f (x : Fin N) : ℝ := if e.1 ≠ r ∧ x = e.2 then 1 else 0
        simpa only [F, f, treeIncidence, Row.usesEdge, decide_eq_true_eq] using
          hobs r e.1 f
      have hh := multi_observation_mixture ht hm (by rw [hZ (π r)]; exact hj) F he
      rw [hrow, hh, hZ (π r)]
      simp only [F, treeIncidence, entry, mul_assoc, ← Finset.mul_sum]
  · have hempty (j : Fin K) (T : LabelledRow M j) : False := by
      apply hpos
      refine ⟨j, ?_⟩
      rw [← multiTreeSum_eq_agg]
      exact Finset.sum_pos (fun T _ => Finset.prod_pos fun _ _ => hWp _) ⟨T, Finset.mem_univ _⟩
    have he (r : Fin N) (f : Row G r → ℝ) : ∑ T, m r T * f T = 0 := by
      rw [hrow, Finset.sum_eq_zero (fun T _ => (hempty (π r) T).elim), mul_zero]
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (h rfl).elim, ?_, ?_⟩
    · intro r
      simpa only [mul_one, Finset.sum_const_zero] using he r (fun _ => 1)
    · intro r e
      simpa only [zero_mul, Finset.sum_const_zero] using he r (fun T => treeIncidence T e)

def contractionSliceWeight (hπ : PairFiber π a b) (hl : ∀ i, ¬ G i i)
    (hq : ∀ i j, G i j → π i ≠ π j → 0 < q i j) (s : ℝ) :=
  fun t : Row G r => if h : ∃ i, i ≠ r ∧ π (t.parent i) = π i then
    s * labelMass contractedRates (compressContractedTree hπ hl hq t h) else 0

private theorem dominantMass_contractionSlice (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hab : G a b) (hba : G b a) (hqp : ∀ u v, G u v → 0 < q u v)
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (k : ℝ) (hk : 0 ≤ k)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => rowMass ((contractedDigraph π q).aggRate contractedRates) T)) :
    DominantMass G fun _ T => contractionSliceWeight hπ hl (fun u v he _ => hqp u v he) k T := by
  classical
  have hq' u v (he : G u v) (_ : π u ≠ π v) := hqp u v he
  refine dominantMass_via_contractedDigraph hq hb hIH
    (fun _ T => expandContractedTree hπ hab hba hs T) k hk _ (fun _ => contraction_dominant hπ hab hba hl hq' hs)
    (fun r x f => expansion_localObservation x f) ?_
  intro r f
  let E := contractionTreeEquiv (r := r) hπ hab hba hl hq' hs
  let P (T : Row G r) := ∃ x, x ≠ r ∧ π (T.parent x) = π x
  let F (T : Row G r) := contractionSliceWeight hπ hl hq' k T * f T
  have hz (T : Row G r) (h : ¬ P T) : F T = 0 := by
    change ¬ (∃ x, x ≠ r ∧ π (T.parent x) = π x) at h
    simp only [F, contractionSliceWeight, dite_eq_right h, zero_mul]
  change (∑ T, F T) = _
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)
    (fun T _ h => hz T (fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))),
    Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) F,
    ← E.sum_comp (fun U => F U.val)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  change F (expandContractedTree hπ hab hba hs T) = _
  simp only [F, contractionSliceWeight, dite_eq_left (expansion_has_innerArc hπ hab hba hs T),
    contraction_compress_expand hπ hab hba hl hq' hs T, mul_assoc]

private theorem dominantMass_suppression (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hqp : ∀ u v, G u v → 0 < q u v)
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (hk : q a b = q b c)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => rowMass ((contractedDigraph π q).aggRate contractedRates) T)) :
    DominantMass G fun _ T => rowMass q T := by
  classical
  have hq' u v (he : G u v) (_ : π u ≠ π v) := hqp u v he
  refine dominantMass_via_contractedDigraph hq hb hIH
    (fun _ T => suppressionTreeEquiv hπ hl hv hq' hs T) (q b c) (hq _ _) _
    (fun _ => suppression_dominant hπ hl hv hq' hs)
    (fun _ x f => suppression_localObservation hπ hl hv hq' hs x f) ?_
  intro r f
  have he (d : ContractedChannel π q) :
      returnArcWeight a b c q d.val.1 d.val.2 = contractedRates d := by
    obtain ⟨⟨x, y⟩, hd⟩ := d
    have hxy : G x y := contractedEdge_pos_of_support hs ⟨(x, y), hd⟩
    by_cases hxb : x = b
    · subst x
      have hy := hv.outgoing_unique y hxy
      subst y
      simp [returnArcWeight, hv.ends_distinct.symm, contractedRates, hk]
    · have hc : ¬ (x = a ∧ y = b) := fun h => hd.2 (by rw [h.1, h.2, hπ.same])
      simp [returnArcWeight, hxb, hc, contractedRates]
  let E := suppressionTreeEquiv (r := r) hπ hl hv hq' hs
  rw [← E.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [suppression_weight_transport hπ hl hv hq' hs q (hqp _ _ hv.outgoing).ne' _ he,
    hk, ite_self, mul_assoc]

end TransportMixtures

section Induction

def positiveArcCount (w : Fin N → Fin N → ℝ) :=
  Finset.card (Finset.filter (fun e : Fin N × Fin N => 0 < w e.fst e.snd) Finset.univ)

private theorem exists_pairFiber {a b : Fin N} (hab : a ≠ b) :
    ∃ K < N, ∃ π : Fin N → Fin K, PairFiber π a b := by
  let V := {z : Fin N // z ≠ b}
  let E : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let π := E ∘ collapseVertex hab
  have hK : Fintype.card V < N := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt (p := fun z : Fin N => z ≠ b) (x := b) (fun h => h rfl))
  refine ⟨Fintype.card V, hK, π, ⟨?_, hab, ?_, ?_⟩⟩
  · intro i
    exact ⟨(E.symm i).val, by simp [π, collapseVertex, (E.symm i).property]⟩
  · exact congrArg E ((collapseVertex_eq_iff hab).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro x y h
    exact (collapseVertex_eq_iff hab).1 (E.injective h)

private theorem PairFiber.connected {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hab : G a b) :
    ∀ i x y, π x = i → π y = i → InducedReachable (underlyingUndir G) {z | π z = i} x y := by
  intro i x y hx hy
  rcases hπ.cases (hx.trans hy.symm) with h | h | h
  · subst y
    exact .refl
  · exact ReflTransGen.single ⟨hx, hy, fun e => hπ.distinct (h.1.symm.trans (e.trans h.2)),
      Or.inl (by simpa only [h.1, h.2] using hab)⟩
  · exact ReflTransGen.single ⟨hx, hy, fun e => hπ.distinct (h.2.symm.trans (e.symm.trans h.1)),
      Or.inr (by simpa only [h.1, h.2] using hab)⟩

def subtractPair {K : ℕ} (π : Fin N → Fin K) (s : ℝ) (w : Fin N → Fin N → ℝ) :=
  fun i j => w i j - if π i = π j ∧ i ≠ j then s else 0

private theorem subtractPair_le {K : ℕ} (π : Fin N → Fin K) {k : ℝ} (hk : 0 ≤ k)
    (q : Fin N → Fin N → ℝ) (x y : Fin N) : subtractPair π k q x y ≤ q x y :=
  sub_le_self _ (by split <;> simp [hk])

private theorem subtractPair_nonneg {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hq : ∀ x y, 0 ≤ q x y) :
    ∀ x y, 0 ≤ subtractPair π (min (q a b) (q b a)) q x y := by
  intro x y
  unfold subtractPair
  split
  · rename_i h
    rcases (hπ.cases h.1).resolve_left h.2 with he | he
    · simpa only [he.1, he.2, sub_nonneg] using min_le_left (q a b) (q b a)
    · simpa only [he.1, he.2, sub_nonneg] using min_le_right (q a b) (q b a)
  · simpa only [sub_zero] using hq x y

private theorem subtractPair_balanced {K : ℕ} (π : Fin N → Fin K) (k : ℝ)
    (hb : ∀ x, ∑ y, q x y = ∑ y, q y x) (x : Fin N) :
    (∑ y, subtractPair π k q x y) = ∑ y, subtractPair π k q y x := by
  have he (y : Fin N) : (if π y = π x ∧ y ≠ x then k else 0) =
      if π x = π y ∧ x ≠ y then k else 0 := by
    congr 1
    exact propext (and_congr eq_comm ne_comm)
  simp only [subtractPair, Finset.sum_sub_distrib, hb x, he]

private theorem subtractPair_count_lt {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hab : 0 < q a b) (hba : 0 < q b a) :
    positiveArcCount (subtractPair π (min (q a b) (q b a)) q) < positiveArcCount q := by
  unfold positiveArcCount
  apply Finset.card_lt_card
  have hle (x y : Fin N) := subtractPair_le π (le_min hab.le hba.le) q x y
  have hsub : (Finset.univ.filter fun e : Fin N × Fin N =>
      0 < subtractPair π (min (q a b) (q b a)) q e.1 e.2) ⊆
      (Finset.univ.filter fun e => 0 < q e.1 e.2) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.trans_le (hle _ _)⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, fun he => ?_⟩
  by_cases h : q a b ≤ q b a
  · have hp : (a, b) ∈ Finset.univ.filter (fun e : Fin N × Fin N => 0 < q e.1 e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [← he] at hp
    simpa [subtractPair, hπ.same, hπ.distinct, min_eq_left h] using (Finset.mem_filter.mp hp).2
  · have hp : (b, a) ∈ Finset.univ.filter (fun e : Fin N × Fin N => 0 < q e.1 e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
    rw [← he] at hp
    simpa [subtractPair, hπ.same.symm, hπ.distinct.symm, min_eq_right (le_of_not_ge h)] using
      (Finset.mem_filter.mp hp).2

private theorem treeWeight_subtractPair {K : ℕ} {π : Fin N → Fin K} {a b r : Fin N}
    (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → 0 < q u v)
    (k : ℝ) (T : Row G r) :
    rowMass q T = rowMass (subtractPair π k q) T +
      contractionSliceWeight hπ hl (fun u v h _ => hq u v h) k T := by
  classical
  have hp u v (h : G u v) (_ : π u ≠ π v) := hq u v h
  by_cases ht : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · obtain ⟨z, hz⟩ := ht
    have hzp : z ≠ T.parent z := fun h => hl z (by simpa only [← h] using T.valid_edge z hz.1)
    have hw (c : ContractedChannel π q) :
        subtractPair π k q c.val.1 c.val.2 = contractedRates c := by
      simp [subtractPair, c.property.2, contractedRates]
    rw [contraction_treeWeight hπ hl hp T hz q contractedRates (fun _ => rfl),
      contraction_treeWeight hπ hl hp T hz _ contractedRates hw]
    have hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x := ⟨z, hz⟩
    rw [contractionSliceWeight, dite_eq_left hT, subtractPair, ite_eq_left ⟨hz.2.symm, hzp⟩]
    ring
  · rw [contractionSliceWeight, dite_eq_right ht, add_zero]
    unfold rowMass Exchange.productScore
    apply Finset.prod_congr rfl
    intro x hx
    simp [subtractPair, show π x ≠ π (T.parent x) from fun h =>
      ht ⟨x, (Finset.mem_erase.mp hx).1, h.symm⟩]

private theorem dominantMass_noK4Minor (N : ℕ) :
    ∀ (G : Fin N → Fin N → Prop) [DecidableRel G] (q : Fin N → Fin N → ℝ),
      (∀ x, ¬ G x x) → NoK4Minor (underlyingUndir G) →
      (∀ x y, 0 ≤ q x y) → (∀ x y, ¬ G x y → q x y = 0) →
      (∀ x, ∑ y, q x y = ∑ y, q y x) → DominantMass G (fun _ T => rowMass q T) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have aux (m : ℕ) : ∀ (G : Fin N → Fin N → Prop) [DecidableRel G] (q : Fin N → Fin N → ℝ),
        positiveArcCount q = m → (∀ x, ¬ G x x) → NoK4Minor (underlyingUndir G) →
        (∀ x y, 0 ≤ q x y) → (∀ x y, ¬ G x y → q x y = 0) →
        (∀ x, ∑ y, q x y = ∑ y, q y x) →
        DominantMass G (fun _ T => rowMass q T) := by
      induction m using Nat.strong_induction_on with
      | ind m im =>
        intro G _ q hcount hl hm hq hs hb
        by_cases hN : N ≤ 1
        · exact dominantMass_of_tiny hN q
        let H (u v : Fin N) := 0 < q u v
        let : DecidableRel H := fun _ _ => inferInstanceAs (Decidable (0 < q _ _))
        have hsub (u v : Fin N) (h : H u v) : G u v := Classical.byContradiction fun he =>
          h.ne' (hs u v he)
        have hH (u v : Fin N) (h : ¬ H u v) : q u v = 0 := le_antisymm (le_of_not_gt h) (hq u v)
        have hlH (x : Fin N) : ¬ H x x := fun h => hl x (hsub x x h)
        have hmH : NoK4Minor (underlyingUndir H) :=
          noK4Minor_of_subgraph hm fun u v h => ⟨h.1,
            h.2.elim (fun h => Or.inl (hsub u v h)) (fun h => Or.inr (hsub v u h))⟩
        apply dominantMass_of_support hsub hH
        by_cases hpos : ∃ r, 0 < partition H q r
        · obtain ⟨r, hr⟩ := hpos
          have smaller {K : ℕ} (hK : K < N) {π : Fin N → Fin K} {a b : Fin N}
              (hπ : PairFiber π a b) (hab : H a b) :
              DominantMass (contractedDigraph π q).underlying
                (fun _ T => rowMass ((contractedDigraph π q).aggRate contractedRates) T) := by
            let M := contractedDigraph π q
            exact ih K hK M.underlying (M.aggRate contractedRates) M.underlying_loopless
              (contractedDigraph_noK4Minor π hmH hH hπ.surj (hπ.connected hab))
              (fun _ _ => Finset.sum_nonneg fun d _ => d.property.1.le)
              (fun _ _ h => Finset.sum_eq_zero fun d hd =>
                (h ⟨d, Network.mem_channels.mp hd⟩).elim)
              (contractedDigraph_balanced π hq hb)
          by_cases hpair : ∃ a b, H a b ∧ H b a
          · obtain ⟨a, b, hab, hba⟩ := hpair
            obtain ⟨K, hK, π, hπ⟩ := exists_pairFiber (show a ≠ b from fun h => hlH a (h ▸ hab))
            let k := min (q a b) (q b a)
            let q₀ := subtractPair π k q
            have hk : 0 ≤ k := le_min (hq _ _) (hq _ _)
            have hq₀ := subtractPair_nonneg hπ hq
            have hs₀ (x y : Fin N) (h : ¬ H x y) : q₀ x y = 0 :=
              le_antisymm ((subtractPair_le π hk q x y).trans (le_of_eq (hH x y h))) (hq₀ x y)
            have hlt := subtractPair_count_lt hπ hab hba
            rw [hcount] at hlt
            have hd := (im (positiveArcCount q₀) hlt H q₀ rfl hlH hmH hq₀ hs₀
              (subtractPair_balanced π k hb)).add
              (dominantMass_contractionSlice hπ hlH hab hba (fun _ _ h => h) hq hb hH k hk
                (smaller hK hπ hab))
            convert hd using 1
            funext r T
            exact treeWeight_subtractPair hπ hlH (fun _ _ h => h) k T
          · have hor (u v : Fin N) (he : 0 < q u v) (he' : 0 < q v u) : False :=
              hpair ⟨u, v, he, he'⟩
            obtain ⟨a, b, c, hac, hab, hcb, hep, heq, hin, hout⟩ :=
              balancedFlux_exists_suppressible (G := H) (by omega) hlH hmH hq hH hb hor hr
            obtain ⟨K, hK, π, hπ⟩ := exists_pairFiber hab
            have hv : Suppressible H a b c := ⟨hep, (show 0 < q b c by rwa [← heq]), hin, hout, hac, hcb⟩
            exact dominantMass_suppression hπ hlH hv (fun _ _ h => h) hq hb hH heq (smaller hK hπ hep)
        · apply dominantMass_zero
          intro r T
          unfold rowMass Exchange.productScore
          exact le_antisymm
            ((Finset.single_le_sum (f := fun U : Row H r => ∏ x ∈ Finset.univ.erase r, q x (U.parent x)) (fun U _ => Finset.prod_nonneg fun x _ => hq x (U.parent x))
              (Finset.mem_univ T)).trans (le_of_not_gt fun h => hpos ⟨r, h⟩))
            (Finset.prod_nonneg fun x _ => hq x (T.parent x))
    intro G _ q hl hm hq hs hb
    exact aux (positiveArcCount q) G q rfl hl hm hq hs hb

end Induction

end
end TreeReduction

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]

/-- Balanced nonnegative flux has a convex mixture of dominant families on a
loopless digraph whose undirected graph excludes the \(K_4\) minor. -/
theorem balancedFlux_conjectureADom_noK4Minor (q : Fin N → Fin N → ℝ)
    (hl : ∀ x, ¬ G x x) (hm : NoK4Minor (underlyingUndir G))
    (hq : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, ¬ G x y → q x y = 0)
    (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hpos : ∃ r, 0 < partition G q r) :
    ∃ θ : Profile G → ℝ, (∀ α, 0 ≤ θ α) ∧
      (∀ α, θ α ≠ 0 → Strict G α) ∧ (∑ α, θ α = 1) ∧
      ∀ r u v, prob G q r (u, v) = ∑ α, θ α * entry α r (u, v) := by
  obtain ⟨r, hr⟩ := hpos
  obtain ⟨θ, hn, hd, ht, hP⟩ := (dominantMass_noK4Minor N G q hl hm hq hs hb).normalize hr
  exact ⟨θ, hn, fun α hα => Classical.byContradiction fun h => hα (hd α h), ht,
    fun r u v => hP r (u, v)⟩

theorem treeSum_pos_of_connected (hc : ∀ x y, ReflTransGen G x y)
    {W : Fin N → Fin N → ℝ} (hW : ∀ x y, G x y → 0 < W x y) (r : Fin N) :
    0 < partition G W r := by
  obtain ⟨T⟩ := trees_of_strongly_connected hc r
  unfold partition rowMass Exchange.productScore
  exact Finset.sum_pos (fun U _ => Finset.prod_pos fun x hx =>
    hW x _ (U.valid_edge x (Finset.mem_erase.mp hx).1)) ⟨T, Finset.mem_univ _⟩

/-- Dominant-family Conjecture A holds at positive rates on every strongly
connected loopless digraph with \(K_4\)-minor-free underlying graph. -/
theorem conjectureADom_noK4Minor (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (hm : NoK4Minor (underlyingUndir G))
    (W : Fin N → Fin N → ℝ) (hW : ∀ x y, G x y → 0 < W x y) :
    StrictHull G W := by
  classical
  by_cases hN : N = 0
  · subst N
    exact ⟨fun _ => 1, fun _ => zero_le_one,
      fun _ h => (h ⟨fun _ _ => 1, fun _ _ _ => zero_lt_one, fun r => r.elim0⟩).elim,
      by simp, fun r => r.elim0⟩
  have ht := treeSum_pos_of_connected hc hW
  let q := traffic G W
  have hq (x y : Fin N) : 0 ≤ q x y := by
    by_cases he : G x y
    · simpa [q, traffic, he] using mul_nonneg (ht x).le (hW x y he).le
    · simp [q, traffic, he]
  have hs (x y : Fin N) (h : ¬ G x y) : q x y = 0 := by simp [q, traffic, h]
  have hb (x : Fin N) : ∑ y, q x y = ∑ y, q y x := (balFlux_stationary G W x).symm
  let r : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hp : 0 < partition G q r := by
    obtain ⟨T⟩ := trees_of_strongly_connected hc r
    unfold partition rowMass Exchange.productScore
    exact Finset.sum_pos (fun U _ => Finset.prod_pos fun x hx => by
      have he := U.valid_edge x (Finset.mem_erase.mp hx).1
      simpa [q, traffic, he] using mul_pos (ht x) (hW x _ he)) ⟨T, Finset.mem_univ _⟩
  obtain ⟨θ, hn, hd, hz, hP⟩ := (dominantMass_noK4Minor N G q hl hm hq hs hb).normalize hp
  exact ⟨θ, hn, hd, hz, fun r e => (P_mat_balFlux W ht r e).symm.trans (hP r e)⟩

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
