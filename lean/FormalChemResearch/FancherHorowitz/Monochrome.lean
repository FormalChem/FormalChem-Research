module

public import FormalChemResearch.FancherHorowitz.TwoSide

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}
section Contraction
variable {K : ℕ} (π : Fin N → Fin K)
def block (a : Fin K) := Finset.filter (fun x => π x = a) Finset.univ

theorem mem_block (i : Fin K) (x : Fin N) : x ∈ block π i ↔ π x = i := by
  simp [block]

def internalCost (d : Fin N × Fin N → ℝ) := fun e : Fin N × Fin N =>
  if π e.fst = π e.snd then d e else 0
def blockMarks {r : Fin N} (T : Row G r) :=
  Finset.filter (fun i => i = r ∨ π (T.parent i) ≠ π i) Finset.univ

theorem mem_blockMarks {r : Fin N} (T : Row G r) (x : Fin N) :
    x ∈ blockMarks π T ↔ x = r ∨ π (T.parent x) ≠ π x := by simp [blockMarks]

def blockPenalty := fun a : Fin N × Fin N => if π a.fst = π a.snd then (0 : ℝ) else -1

theorem score_blockPenalty {r : Fin N} (T : Row G r) :
    score T (blockPenalty π) = 1 - (blockMarks π T).card := by
  have he : (Finset.univ.erase r).filter (fun x => π (T.parent x) ≠ π x) =
      (blockMarks π T).erase r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_blockMarks]
    tauto
  change (∑ x ∈ Finset.univ.erase r, blockPenalty π (x, T.parent x)) = _
  have hp (x : Fin N) : blockPenalty π (x, T.parent x) =
      if π (T.parent x) ≠ π x then (-1 : ℝ) else 0 := by
    by_cases h : π (T.parent x) = π x
    · change (if π x = π (T.parent x) then (0 : ℝ) else -1) = _
      rw [ite_eq_left h.symm, ite_eq_right (not_not_intro h)]
    · change (if π x = π (T.parent x) then (0 : ℝ) else -1) = _
      rw [ite_eq_right (Ne.symm h), ite_eq_left h]
  simp_rw [hp]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem]
  · have hn : 1 ≤ (blockMarks π T).card :=
      Finset.card_pos.mpr ⟨r, (mem_blockMarks π T r).mpr (Or.inl rfl)⟩
    rw [Nat.cast_sub hn]
    ring
  · exact (mem_blockMarks π T r).mpr (Or.inl rfl)

theorem blockMarks_surjective {r : Fin N} (T : Row G r)
    (hπ : Surjective π) (i : Fin K) : ∃ x ∈ blockMarks π T, π x = i := by
  obtain ⟨x, hx⟩ := hπ i
  have go (k : ℕ) (y : Fin N) (hy : π y = i) (he : (T.parent^[k]) y = r) :
      ∃ x ∈ blockMarks π T, π x = i := by
    induction k generalizing y with
    | zero =>
      change y = r at he
      exact ⟨y, (mem_blockMarks π T y).mpr (Or.inl he), hy⟩
    | succ k ih =>
      by_cases h : π (T.parent y) = π y
      · exact ih _ (h.trans hy) (by simpa only [iterate_succ_apply] using he)
      · exact ⟨y, (mem_blockMarks π T y).mpr (Or.inr h), hy⟩
  exact go N x hx (T.reaches_root x)

theorem blockMarks_card_ge {r : Fin N} (T : Row G r) (hπ : Surjective π) :
    K ≤ (blockMarks π T).card := by
  have he : (blockMarks π T).image π = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact blockMarks_surjective π T hπ i
  simpa [he] using Finset.card_image_le (s := blockMarks π T) (f := π)

def ContractedArc (H : Fin N → Fin N → Prop) := fun i j =>
  i ≠ j ∧ ∃ x y, H x y ∧ π x = i ∧ π y = j

theorem contracted_connected (hπ : Surjective π) (hConn : ∀ x y, ReflTransGen G x y) :
    ∀ i j, ReflTransGen (ContractedArc π G) i j := by
  intro i j
  obtain ⟨a, rfl⟩ := hπ i
  obtain ⟨b, rfl⟩ := hπ j
  induction hConn a b with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases h : π x = π y
    · exact h ▸ ih
    · exact ih.tail ⟨h, x, y, e, rfl, rfl⟩

def expandTree {r : Fin N} (T : Row (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i) (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ v, InducedInTree G (block π (π v)) v) : Row G r := by
  let p := fun x => if x = r then r else if x = exit (π x) then entry (π x) else (L (exit (π x))).parent x

  have hp : p r = r := by simp [p]
  have hne (x : Fin N) (hx : x ≠ exit (π x)) : x ≠ r := fun he => hx (by simp [he, hRoot])
  have hstep (x : Fin N) (hx : x ≠ exit (π x)) :
      G x (p x) ∧ π (p x) = π x := by
    have hm : x ∈ block π (π (exit (π x))) := (mem_block _ _ _).mpr (hExit _).symm
    have he := (L (exit (π x))).valid_edge x hm hx
    simpa [p, hx, hne x hx] using And.intro he.1
      (((mem_block _ _ _).mp he.2).trans (hExit _))
  have hex (i : Fin K) (hi : i ≠ π r) : p (exit i) = entry i := by
    have h : exit i ≠ r := fun he => hi ((hExit i).symm.trans (congrArg π he))
    simp [p, h, hExit]
  have hLocal (x : Fin N) : ∃ n, (p^[n]) x = exit (π x) := by
    let u := exit (π x)
    have hx : x ∈ block π (π u) := (mem_block _ _ _).mpr (hExit _).symm
    obtain ⟨n, hn⟩ := (L u).reaches_root x hx
    apply iterate_reaches_of_agree hx hn
    intro y hy hyu
    have hy' : π y = π x := ((mem_block _ _ _).mp hy).trans (hExit _)
    have hyne : y ≠ exit (π y) := by rwa [hy']
    have he := (L u).valid_edge y hy hyu
    refine ⟨?_, he.2⟩
    rw [show p y = (L (exit (π y))).parent y by simp only [p, ite_eq_right (hne y hyne), ite_eq_right hyne]]
    exact congrArg (fun i => (L (exit i)).parent y) hy'
  refine Row.ofSteps p hp (fun x hx => ?_) (fun x => iterate_eq_fixed_of_exists hp ?_)
  · by_cases he : x = exit (π x)
    · have hx' : π x ≠ π r := fun hi => hx (he.trans (hi.symm ▸ hRoot))
      have hh := (hEntry (π x) hx').1
      have hp' : p x = entry (π x) := by simp only [p, ite_eq_right hx, ite_eq_left he]
      exact (congrArg₂ G he.symm hp'.symm).mp hh
    · exact (hstep x he).1
  · have go (k : ℕ) (y : Fin N) (hy : (T.parent^[k]) (π y) = π r) : ∃ j, (p^[j]) y = r := by
      induction k generalizing y with
      | zero => exact ⟨(hLocal y).choose, (hLocal y).choose_spec.trans ((congrArg exit (show π y = π r from hy)).trans hRoot)⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := hLocal y
        by_cases h : π y = π r
        · exact ⟨n, hn.trans (h.symm ▸ hRoot)⟩
        have hh : (T.parent^[k]) (π (entry (π y))) = π r := by
          rw [(hEntry _ h).2]
          simpa only [iterate_succ_apply] using hy
        obtain ⟨j, hj⟩ := ih (entry (π y)) hh
        exact ⟨j + (n + 1), by rw [iterate_add_apply, iterate_succ_apply', hn, hex _ h, hj]⟩
    exact go K x (T.reaches_root (π x))

theorem expandTree_parent {r : Fin N} (T : Row (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i)
    (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ x : Fin N, InducedInTree G (block π (π x)) x) (x : Fin N) :
    (expandTree π T exit entry hExit hRoot hEntry L).parent x =
      if x = r then r else if x = exit (π x) then entry (π x) else (L (exit (π x))).parent x :=
  rfl

theorem expandTree_marks {r : Fin N} (T : Row (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i) (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ x : Fin N, InducedInTree G (block π (π x)) x) :
    blockMarks π (expandTree π T exit entry hExit hRoot hEntry L) = Finset.univ.image exit := by
  ext x
  rw [mem_blockMarks, expandTree_parent]
  have hm : x ∈ Finset.univ.image exit ↔ x = exit (π x) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hExit]
    · exact fun he => ⟨π x, he.symm⟩
  rw [hm]
  by_cases hr : x = r
  · subst x
    simp [hRoot]
  by_cases he : x = exit (π x)
  · have hi : π x ≠ π r := fun hi => hr (he.trans (hi.symm ▸ hRoot))
    have hh : π (entry (π x)) ≠ π x := by
      rw [(hEntry _ hi).2]
      exact (T.valid_edge _ hi).1.symm
    refine ⟨fun _ => he, fun _ => Or.inr ?_⟩
    simpa only [ite_eq_right hr, ite_eq_left he] using hh
  · have h := ((L (exit (π x))).valid_edge x ((mem_block _ _ _).mpr (hExit _).symm) he).2
    have h' := ((mem_block _ _ _).mp h).trans (hExit (π x))
    simp [hr, he, h']

theorem exact_blockMarks {r : Fin N} (T : Row G r)
    (hπ : Surjective π) (h : (blockMarks π T).card = K) :
    ∃ exit : Fin K → Fin N, (∀ i, π (exit i) = i) ∧ exit (π r) = r ∧
      (∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) := by
  have hs := blockMarks_surjective π T hπ
  choose exit hm he using hs
  have himage : (blockMarks π T).image π = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact ⟨exit i, hm i, he i⟩
  have hinj : Set.InjOn π (blockMarks π T) :=
    Finset.card_image_iff.mp (by rw [himage, h]; simp)
  have hmem (x : Fin N) : x ∈ blockMarks π T ↔ x = exit (π x) :=
    ⟨fun hx => hinj hx (hm _) (he _).symm, fun e => e.symm ▸ hm _⟩
  exact ⟨exit, he, ((hmem r).mp ((mem_blockMarks π T r).mpr (Or.inl rfl))).symm, hmem⟩

def compressTree {r : Fin N} (T : Row G r) (exit : Fin K → Fin N)
    (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) : Row (ContractedArc π G) (π r) := by
  let q := fun i => π (T.parent (exit i))

  have hroot : q (π r) = π r := by simp [q, hr, T.root_fixed]
  have hex (i : Fin K) (hi : i ≠ π r) : exit i ≠ r := fun h => hi ((he i).symm.trans (congrArg π h))
  refine Row.ofSteps q hroot (fun i hi => ?_) (fun i => iterate_eq_fixed_of_exists hroot ?_)
  · have h : exit i ∈ blockMarks π T := (hm _).mpr (by rw [he])
    have hne := ((mem_blockMarks π T _).mp h).resolve_left (hex i hi)
    exact ⟨fun h => hne (h.symm.trans (he i).symm), exit i, T.parent (exit i),
      T.valid_edge _ (hex i hi), he i, rfl⟩
  · have go (k : ℕ) (x : Fin N) (hx : (T.parent^[k]) x = r) :
        ∃ l, (q^[l]) (π x) = π r := by
      induction k generalizing x with
      | zero => exact ⟨0, congrArg π hx⟩
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih (T.parent x) (by simpa only [iterate_succ_apply] using hx)
        by_cases h : π (T.parent x) = π x
        · exact ⟨l, h ▸ hl⟩
        · have hmark := (hm x).mp ((mem_blockMarks π T x).mpr (Or.inr h))
          exact ⟨l + 1, by rw [iterate_succ_apply]; exact (congrArg (fun y => (q^[l]) (π (T.parent y)))
            hmark).symm.trans hl⟩
    exact go N (exit i) (T.reaches_root _) |> fun ⟨l, hl⟩ => ⟨l, he i ▸ hl⟩

def extractBlockTree {r : Fin N} (T : Row G r) (exit : Fin K → Fin N)
    (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) (i : Fin K) :
    InducedInTree G (block π (π (exit i))) (exit i) := by
  let p := Function.update T.parent (exit i) (exit i)

  have hstep (x : Fin N) (hx : π x = i) (hne : x ≠ exit i) :
      G x (T.parent x) ∧ π (T.parent x) = i := by
    have hx' : x ∉ blockMarks π T := fun h => hne (hx ▸ (hm x).mp h)
    have h := not_or.mp (mt (mem_blockMarks π T x).mpr hx')
    exact ⟨T.valid_edge x h.1, (not_not.mp h.2).trans hx⟩
  refine ⟨p, update_self _ _ _, fun x hx hne => ?_, fun x hx => ?_⟩
  · have heq := ((mem_block _ _ _).mp hx).trans (he i)
    have h := hstep x heq hne
    exact ⟨by simpa only [p, update_of_ne hne] using h.1,
      (mem_block _ _ _).mpr (by simpa only [p, update_of_ne hne] using h.2.trans (he i).symm)⟩
  · have go (k : ℕ) (y : Fin N) (hy : π y = i) (h : (T.parent^[k]) y = r) :
        ∃ l, (p^[l]) y = exit i := by
      induction k generalizing y with
      | zero =>
        change y = r at h
        subst y
        exact ⟨0, (hy ▸ hr).symm⟩
      | succ k ih =>
        by_cases hye : y = exit i
        · exact ⟨0, hye⟩
        obtain ⟨l, hl⟩ := ih (T.parent y) (hstep y hy hye).2
          (by simpa only [iterate_succ_apply] using h)
        exact ⟨l + 1, by rw [iterate_succ_apply, show p y = T.parent y from update_of_ne hye _ _, hl]⟩
    exact go N x (((mem_block _ _ _).mp hx).trans (he i)) (T.reaches_root x)

def blockTreeScore {v : Fin N} (T : InducedInTree G (block π (π v)) v) :=
  fun d : Fin N × Fin N → ℝ => ∑ i ∈ (block π (π v)).erase v, d (i,T.parent i)

theorem score_by_blocks {r : Fin N} (T : Row G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) (d : Fin N × Fin N → ℝ) :
    score T (internalCost π d) =
      ∑ i, blockTreeScore π (extractBlockTree π T exit he hr hm i) d := by
  have hfilter (i : Fin K) : (Finset.univ.erase r).filter (fun x => π x = i ∧
      π (T.parent x) = π x) = (block π (π (exit i))).erase (exit i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_block, he]
    constructor
    · rintro ⟨hxr, hxi, hp⟩
      refine ⟨fun hx => ?_, hxi⟩
      have hmark := (hm x).mpr (hx.trans (congrArg exit hxi).symm)
      exact ((mem_blockMarks π T x).mp hmark).elim hxr (fun h => h hp)
    · rintro ⟨hxe, hxi⟩
      have hmark : x ∉ blockMarks π T := fun h => hxe (hxi ▸ (hm x).mp h)
      have hh := not_or.mp (mt (mem_blockMarks π T x).mpr hmark)
      exact ⟨hh.1, hxi, not_not.mp hh.2⟩
  change (∑ x ∈ Finset.univ.erase r, internalCost π d (x, T.parent x)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  have hp (x : Fin N) : internalCost π d (x, T.parent x) =
      if π (T.parent x) = π x then d (x, T.parent x) else 0 := by
    by_cases h : π (T.parent x) = π x
    · change (if π x = π (T.parent x) then d (x, T.parent x) else 0) = _
      rw [ite_eq_left h.symm, ite_eq_left h]
    · change (if π x = π (T.parent x) then d (x, T.parent x) else 0) = _
      rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  simp_rw [hp]
  rw [← Finset.sum_filter, Finset.filter_filter, hfilter]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [extractBlockTree, update_of_ne (Finset.mem_erase.mp hx).1]

theorem score_by_exits {r : Fin N} (T : Row G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x))
    (B : Fin N × Fin N → ℝ) (hB : ∀ x y, π x = π y → B (x, y) = 0) :
    score T B = ∑ i ∈ Finset.univ.erase (π r), B (exit i, T.parent (exit i)) := by
  let U := (Finset.univ.erase r).filter (fun x => π (T.parent x) ≠ π x)
  have hf : score T B = ∑ x ∈ U, B (x, T.parent x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hn
    apply hB
    exact (not_not.mp (fun he => hn (Finset.mem_filter.mpr ⟨hx, he⟩))).symm
  rw [hf]
  symm
  refine Finset.sum_bij (fun i _ => exit i) ?_ ?_ ?_ (by simp)
  · intro i hi
    have hri := (Finset.mem_erase.mp hi).1
    have hx : exit i ≠ r := fun h => hri ((he i).symm.trans (congrArg π h))
    have hmem := (hm (exit i)).mpr (by rw [he])
    exact Finset.mem_filter.mpr ⟨by simp [hx], ((mem_blockMarks π T _).mp hmem).resolve_left hx⟩
  · intro i _ j _ h
    exact (he i).symm.trans ((congrArg π h).trans (he j))
  · intro x hx
    obtain ⟨hxr, _⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
    have h := (hm x).mp ((mem_blockMarks π T x).mpr (Or.inr (Finset.mem_filter.mp hx).2))
    have hne : π x ≠ π r := fun heq => hxr (h.trans ((congrArg exit heq).trans hr))
    exact ⟨π x, by simp [hne], h.symm⟩

theorem exists_best_blockTree (v : Fin N)
    (h : Nonempty (InducedInTree G (block π (π v)) v)) (d : Fin N × Fin N → ℝ) :
    ∃ L : InducedInTree G (block π (π v)) v, ∀ T : InducedInTree G (block π (π v)) v,
      blockTreeScore π T d ≤ blockTreeScore π L d := by
  classical
  let B := InducedInTree G (block π (π v)) v
  have : Finite B := Finite.of_injective (fun T : B => T.parent) (by
    intro T U h
    cases T
    cases U
    cases h
    rfl)
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨L, _, hL⟩ := Finset.exists_max_image (Finset.univ : Finset B)
    (fun T => blockTreeScore π T d) ⟨h.some, Finset.mem_univ _⟩
  exact ⟨L, fun T => hL T (Finset.mem_univ _)⟩

theorem quotient_has_potential {G' : Fin K → Fin K → Prop} [DecidableRel G']
    (hConn : ∀ a b, ReflTransGen G' a b)
    (S : Finset (Fin K)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G' S) (hCard : S.card ≤ 2)
    (d : Fin K × Fin K → ℝ) :
    ∃ α : Profile G', Strict G' α ∧ ∃ ψ, BinaryCutPotential G' S d α ψ := by
  by_cases h : S.card = 2
  · exact bipartite_minSideTwo_potential hConn S hG (Or.inl h) d
  have hOne : S.card = 1 := by have := Finset.card_pos.mpr hS; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hOne
  have hH (x y : ↥S) : ReflTransGen (VoronoiArc G' S d) x y := by
    have hx : x.val ∈ ({a} : Finset (Fin K)) := by simpa only [← ha] using x.property
    have hy : y.val ∈ ({a} : Finset (Fin K)) := by simpa only [← ha] using y.property
    have he : x = y := Subtype.ext ((Finset.mem_singleton.mp hx).trans
      (Finset.mem_singleton.mp hy).symm)
    subst y
    exact .refl
  obtain ⟨α, hα, hψ, _⟩ := bipartite_voronoiSC_conjectureC_all_N hConn S hS hSc hG d hH
  exact ⟨α, hα, hψ⟩

set_option maxHeartbeats 1200000 in
/-- Lift a certified quotient family after choosing an extremal representative
for each quotient arc. Internal block scores are charged to the exit arc,
except in the block of the root. -/
theorem lift_contracted_potential [DecidableRel G]
    (hπ : Surjective π) (hConn : ∀ x y, ReflTransGen G x y)
    (S' : Finset (Fin K))
    (hQuot : ∀ d' : Fin K × Fin K → ℝ, ∃ α' : Profile (ContractedArc π G),
      Strict (ContractedArc π G) α' ∧
        ∃ ψ', BinaryCutPotential (ContractedArc π G) S' d' α' ψ')
    (hLocal : ∀ v, Nonempty (InducedInTree G (block π (π v)) v))
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ,
      BinaryCutPotential G (Finset.univ.filter fun x => π x ∈ S') d α ψ := by
  classical
  let S := Finset.univ.filter fun x => π x ∈ S'
  let G' := ContractedArc π G
  choose L hL using (fun v => exists_best_blockTree π v (hLocal v) d)
  let cost (v : Fin N) := blockTreeScore π (L v) d
  let data (e : Fin N × Fin N) := d e + cost e.1
  have hSelect (i j : Fin K) :
      ∃ e : Fin N × Fin N, G' i j →
        G e.1 e.2 ∧ π e.1 = i ∧ π e.2 = j ∧
          ∀ f : Fin N × Fin N, G f.1 f.2 → π f.1 = i → π f.2 = j →
            (cutIndicator S' i - cutIndicator S' j) * data e ≤
              (cutIndicator S' i - cutIndicator S' j) * data f := by
    by_cases he : G' i j
    · let U := Finset.univ.filter (fun f : Fin N × Fin N =>
        G f.1 f.2 ∧ π f.1 = i ∧ π f.2 = j)
      let s (f : Fin N × Fin N) := (cutIndicator S' i - cutIndicator S' j) * data f
      obtain ⟨_, x, y, hxy, hx, hy⟩ := he
      obtain ⟨e, hm, hmin⟩ := Finset.exists_min_image U s ⟨(x, y), by simp [U, hxy, hx, hy]⟩
      obtain ⟨hev, hes, het⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨e, fun _ => ⟨hev, hes, het, fun f hf hfs hft => hmin f (by simp [U, hf, hfs, hft])⟩⟩
    · obtain ⟨x, _⟩ := hπ i
      exact ⟨(x, x), fun h => (he h).elim⟩
  choose Z hZ using hSelect
  let d' (e : Fin K × Fin K) := data (Z e.1 e.2)
  obtain ⟨α', hDom', ψ', hψ'⟩ := hQuot d'
  obtain ⟨W, hW, hWopt⟩ := hDom'
  let w (e : Fin K × Fin K) := Real.log (W e.1 e.2)
  have hLog (i : Fin K) (T : Row G' i) (h : T ≠ α' i) :
      score T w < score (α' i) w := by
    have hw (U : Row G' i) : Real.exp (score U w) = rowMass W U := by
      rw [rowMass, Exchange.productScore]
      change Real.exp (∑ x ∈ Finset.univ.erase i, Real.log (W x (U.parent x))) = _
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun x hx =>
        Real.exp_log (hW _ _ (U.valid_edge x (Finset.mem_erase.mp hx).1))
    rw [← Real.exp_lt_exp, hw T, hw (α' i)]
    exact hWopt i T h
  -- First minimize exits, then expose the quotient tree and its selected
  -- representatives. The final level optimizes the internal tree scores
  -- with the exit vertices fixed.
  let B (e : Fin N × Fin N) : ℝ :=
    if π e.1 = π e.2 then 0 else
      w (π e.1, π e.2) - if e = Z (π e.1) (π e.2) then 0 else 1
  let D := internalCost π d
  have hB (x y : Fin N) (he : π x = π y) : B (x, y) = 0 := by simp [B, he]
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) (blockPenalty π) B D
  have hFactor (r : Fin N) : totalData d α r = cost r + totalData d' α' (π r) := by
    let Q := α' (π r)
    let X (i : Fin K) := if i = π r then r else (Z i (Q.parent i)).1
    let Y (i : Fin K) := if i = π r then r else (Z i (Q.parent i)).2
    have hX (i : Fin K) : π (X i) = i := by
      by_cases hi : i = π r
      · simp [X, hi]
      · simpa [X, hi] using (hZ _ _ (Q.valid_edge i hi)).2.1
    have hXr : X (π r) = r := by simp [X]
    have hY (i : Fin K) (hi : i ≠ π r) : G (X i) (Y i) ∧ π (Y i) = Q.parent i := by
      have he := hZ _ _ (Q.valid_edge i hi)
      simpa [X, Y, hi] using And.intro he.1 he.2.2.1
    let V := expandTree π Q X Y hX hXr hY L
    have hXinj : Injective X := fun i j he => (hX i).symm.trans ((congrArg π he).trans (hX j))
    have hVMarks : blockMarks π V = Finset.univ.image X := expandTree_marks π Q X Y hX hXr hY L
    have hVC : (blockMarks π V).card = K := by
      rw [hVMarks, Finset.card_image_of_injective _ hXinj, Finset.card_univ, Fintype.card_fin]
    have hVmem (x : Fin N) : x ∈ blockMarks π V ↔ x = X (π x) := by
      rw [hVMarks]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => by rw [← hi, hX], fun h => ⟨π x, h.symm⟩⟩
    have hVexit (i : Fin K) (hi : i ≠ π r) : V.parent (X i) = Y i := by
      have hx : X i ≠ r := fun he => hi ((hX i).symm.trans (congrArg π he))
      rw [expandTree_parent, ite_eq_right hx, hX, ite_eq_left rfl]
    have hAC : (blockMarks π (α r)).card = K := by
      have hh := (hopt r V).1
      change score V (blockPenalty π) ≤ score (α r) (blockPenalty π) at hh
      rw [score_blockPenalty, score_blockPenalty, hVC] at hh
      exact le_antisymm (by exact_mod_cast (by linarith only [hh] : ((blockMarks π (α r)).card : ℝ) ≤ K))
        (blockMarks_card_ge π (α r) hπ)
    have hA : score V (blockPenalty π) = score (α r) (blockPenalty π) := by
      rw [score_blockPenalty, score_blockPenalty, hVC, hAC]
    obtain ⟨exit, he, hr, hm⟩ := exact_blockMarks π (α r) hπ hAC
    let U := compressTree π (α r) exit he hr hm
    let e (i : Fin K) := (exit i, (α r).parent (exit i))
    let penalty (i : Fin K) : ℝ := if e i = Z i (U.parent i) then 0 else 1
    have hE (i : Fin K) : π (e i).1 = i ∧ π (e i).2 = U.parent i := ⟨he i, rfl⟩
    have hVB : score V B = score Q w := by
      rw [score_by_exits π V X hX hXr hVmem B hB]
      apply Finset.sum_congr rfl
      intro i hi
      have hir := (Finset.mem_erase.mp hi).1
      have hv := (Q.valid_edge i hir).1
      have hYi := (hY i hir).2
      have hProj (e : Fin N × Fin N) : (e.1, e.2) = e := rfl
      rw [hVexit i hir]
      simp only [B, hX, hYi, ite_eq_right hv]
      rw [show (X i, Y i) = Z i (Q.parent i) by simp only [X, Y, ite_eq_right hir, hProj]]
      simp
    have hUB : score (α r) B = score U w - ∑ i ∈ Finset.univ.erase (π r), penalty i := by
      rw [score_by_exits π (α r) exit he hr hm B hB]
      change _ = (∑ i ∈ Finset.univ.erase (π r), w (i, U.parent i)) - _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hir := (Finset.mem_erase.mp hi).1
      have hu := (U.valid_edge i hir).1
      change B (e i) = _
      simp only [B, (hE i).1, (hE i).2, ite_eq_right hu, penalty]
    have hBopt := (hopt r V).2.1 hA
    change score V B ≤ score (α r) B at hBopt
    rw [hVB, hUB] at hBopt
    have hNonneg (i : Fin K) : 0 ≤ penalty i := by by_cases h : e i = Z i (U.parent i) <;> simp [penalty, h]
    have hSumNonneg := Finset.sum_nonneg (s := Finset.univ.erase (π r)) (fun i _ => hNonneg i)
    have hUQ : U = Q := by
      by_contra h
      have hlt := hLog _ U h
      linarith only [hBopt, hlt, hSumNonneg]
    have hSumZero : ∑ i ∈ Finset.univ.erase (π r), penalty i = 0 := by
      rw [hUQ] at hBopt
      linarith only [hBopt, hSumNonneg]
    have hEZ (i : Fin K) (hi : i ≠ π r) : e i = Z i (Q.parent i) := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hNonneg i)).mp hSumZero i (by simp [hi])
      by_contra hn
      have he : e i ≠ Z i (U.parent i) := by simpa [hUQ] using hn
      simp [penalty, he] at h
    have hEqualB : score V B = score (α r) B := by
      rw [hVB, hUB, hSumZero, sub_zero, hUQ]
    have hExitEqual (i : Fin K) : exit i = X i := by
      by_cases hi : i = π r
      · subst i
        exact hr.trans hXr.symm
      · simpa [e, X, hi] using congrArg Prod.fst (hEZ i hi)
    have hVD : score V D = ∑ i, cost (X i) := by
      rw [score_by_blocks π V X hX hXr hVmem d]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ x ∈ (block π (π (X i))).erase (X i),
        d (x, (extractBlockTree π V X hX hXr hVmem i).parent x)) = _
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxX, hxm⟩ := Finset.mem_erase.mp hx
      have hxi := ((mem_block _ _ _).mp hxm).trans (hX i)
      have hxr : x ≠ r := by
        intro h
        subst x
        exact hxX (hXr.symm.trans (congrArg X hxi))
      have heq : x ≠ X (π x) := fun heq => hxX (heq.trans (congrArg X hxi))
      simp only [extractBlockTree, update_of_ne hxX]
      rw [show V.parent x = _ from expandTree_parent π Q X Y hX hXr hY L x,
        ite_eq_right hxr, ite_eq_right heq]
      exact congrArg (fun j => d (x, (L (X j)).parent x)) hxi
    have hAD : score (α r) D = ∑ i, cost (exit i) := by
      have h₁ := (hopt r V).2.2 hA hEqualB
      change score V D ≤ score (α r) D at h₁
      rw [hVD, ← funext hExitEqual] at h₁
      refine le_antisymm ?_ h₁
      rw [score_by_blocks π (α r) exit he hr hm d]
      exact Finset.sum_le_sum fun i _ => hL (exit i) _
    let E (f : Fin N × Fin N) := if π f.1 = π f.2 then 0 else d f
    have hED : score (α r) d = score (α r) D + score (α r) E := by
      change (∑ x ∈ Finset.univ.erase r, d (x, (α r).parent x)) = _
      show _ = (∑ x ∈ Finset.univ.erase r, D (x, (α r).parent x)) +
        ∑ x ∈ Finset.univ.erase r, E (x, (α r).parent x)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hx : π x = π ((α r).parent x) <;> simp [D, E, internalCost, hx]
    have hExt : score (α r) E = ∑ i ∈ Finset.univ.erase (π r), d (e i) := by
      rw [score_by_exits π (α r) exit he hr hm E (fun x y h => by simp [E, h])]
      apply Finset.sum_congr rfl
      intro i hi
      have hn := (U.valid_edge i (Finset.mem_erase.mp hi).1).1
      change E (e i) = _
      simp [E, (hE i).1, (hE i).2, hn]
    have hsum := Finset.sum_erase_add Finset.univ (fun i => cost (exit i)) (Finset.mem_univ (π r))
    rw [hr] at hsum
    have hs : score Q d' = ∑ i ∈ Finset.univ.erase (π r), (d (e i) + cost (exit i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      change data (Z i (Q.parent i)) = _
      rw [← hEZ i (Finset.mem_erase.mp hi).1]
    rw [Finset.sum_add_distrib] at hs
    rw [factor_eq_score, factor_eq_score]
    change score (α r) d = cost r + score Q d'
    linarith only [hED, hAD, hExt, hsum, hs]
  let ψ (x : Fin N) := ψ' (π x)
  refine ⟨α, hα, ψ, fun a b hab => ?_⟩
  have hInd (x : Fin N) : cutIndicator S x = cutIndicator S' (π x) := by simp [S, cutIndicator]
  change ψ' (π a) - ψ' (π b) ≤ (cutIndicator S a - cutIndicator S b) * _
  rw [hInd, hInd]
  by_cases he : π a = π b
  · simp [he]
  have hArc : G' (π a) (π b) := ⟨he, a, b, hab, rfl, rfl⟩
  refine (hψ' (π a) (π b) hArc).trans ?_
  have hh := (hZ _ _ hArc).2.2.2 (a, b) hab rfl rfl
  rw [hFactor]
  change _ ≤ (cutIndicator S' (π a) - cutIndicator S' (π b)) *
    (cost a + totalData d' α' (π a) + d (a, b))
  change (cutIndicator S' (π a) - cutIndicator S' (π b)) * d' (π a, π b) ≤
    (cutIndicator S' (π a) - cutIndicator S' (π b)) * (d (a, b) + cost a) at hh
  simp only [mul_add] at hh ⊢
  linarith only [hh]

end Contraction

def MonoArc (H : Fin N → Fin N → Prop) (S : Finset (Fin N)) :=
  fun a b => H a b ∧ (a ∈ S ↔ b ∈ S)
def componentSetoid (S : Finset (Fin N)) (hSym : ∀ ⦃x y⦄, G x y → G y x) : Setoid (Fin N) :=
  ⟨ReflTransGen (MonoArc G S),fun _ => .refl,fun h => by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.head ⟨hSym he.1,he.2.symm⟩,fun h k => h.trans k⟩

theorem mono_mem_iff {S : Finset (Fin N)} {x y : Fin N}
    (h : ReflTransGen (MonoArc G S) x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans he.2

theorem induced_mono_path {S A : Finset (Fin N)} {r x : Fin N}
    (A' : InducedInTree G A r) (hA : A ⊆ S) (hx : x ∈ A) :
    ReflTransGen (MonoArc G S) x r :=
  induced_path A' hx fun y hy hyr =>
    ⟨(A'.valid_edge y hy hyr).1, iff_of_true (hA hy) (hA (A'.valid_edge y hy hyr).2)⟩

/-- One connected induced component, or a disjoint cover by two strongly
connected induced subgraphs. -/

def CutAtMostTwoComponents (H : Fin N → Fin N → Prop) (S : Finset (Fin N)) :=
  (∀ i ∈ S, Nonempty (InducedInTree H S i)) ∨
  ∃ A B : Finset (Fin N), S = A ∪ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ i ∈ A, Nonempty (InducedInTree H A i)) ∧ (∀ i ∈ B, Nonempty (InducedInTree H B i))

theorem singleton_induced (a r : Fin N) (hr : r ∈ ({a} : Finset (Fin N))) :
    Nonempty (InducedInTree G {a} r) := by
  refine ⟨⟨fun _ => r, rfl, ?_, fun _ _ => ⟨1, rfl⟩⟩⟩
  intro x hx hxr
  exact (hxr ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hr).symm)).elim

theorem component_cover {S : Finset (Fin N)} (hS : S.Nonempty)
    (hSide : CutAtMostTwoComponents G S) :
    ∃ a b, ∀ x ∈ S, ReflTransGen (MonoArc G S) x a ∨ ReflTransGen (MonoArc G S) x b := by
  rcases hSide with h | ⟨A, B, he, ⟨a, ha⟩, ⟨b, hb⟩, _, hA, hB⟩
  · obtain ⟨a, ha⟩ := hS
    obtain ⟨T⟩ := h a ha
    exact ⟨a, a, fun x hx => Or.inl (induced_mono_path T (fun _ h => h) hx)⟩
  · obtain ⟨T⟩ := hA a ha
    obtain ⟨U⟩ := hB b hb
    refine ⟨a, b, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (he ▸ hx) with hx | hx
    · exact Or.inl (induced_mono_path T (he.symm ▸ Finset.subset_union_left) hx)
    · exact Or.inr (induced_mono_path U (he.symm ▸ Finset.subset_union_right) hx)

set_option maxHeartbeats 500000 in
theorem bidirected_twoComponent_potential [DecidableRel G]
    (hSym : ∀ ⦃x y⦄, G x y → G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : CutAtMostTwoComponents G S) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  let Q := Quotient (componentSetoid S hSym)
  let : Fintype Q := Fintype.ofFinite Q
  let equiv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let π (x : Fin N) := equiv (Quotient.mk (componentSetoid S hSym) x)
  have hπ : Surjective π := equiv.surjective.comp Quotient.mk_surjective
  have hπeq (x y : Fin N) : π x = π y ↔ ReflTransGen (MonoArc G S) x y :=
    ⟨fun h => Quotient.exact (equiv.injective h), fun h => congrArg equiv (Quotient.sound h)⟩
  let S' := S.image π
  have hmem (x : Fin N) : π x ∈ S' ↔ x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      exact (mono_mem_iff ((hπeq y x).mp he)).mp hy
    · exact fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hS' : S'.Nonempty := hS.image π
  have hSc' : S'ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hSc
    exact ⟨π x, Finset.mem_compl.mpr (mt (hmem x).mp (Finset.mem_compl.mp hx))⟩
  have hG' : PureBipartite (ContractedArc π G) S' := by
    rintro i j ⟨hne, x, y, hxy, rfl, rfl⟩
    rw [hmem, hmem]
    have h : ¬ (x ∈ S ↔ y ∈ S) := fun he => hne ((hπeq x y).mpr (.single ⟨hxy, he⟩))
    tauto
  obtain ⟨a, b, hab⟩ := component_cover hS hSide
  have hCard : S'.card ≤ 2 := by
    have hsub : S' ⊆ {π a, π b} := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      rcases hab x hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl ((hπeq x a).mpr h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((hπeq x b).mpr h)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hLocal (r : Fin N) : Nonempty (InducedInTree G (block π (π r)) r) := by
    let R (x y : Fin N) :=
      if π x = π r then G x y ∧ π y = π r else y = r
    have hReach (x : Fin N) : ReflTransGen R x r := by
      by_cases hx : π x = π r
      · have hpath := (hπeq x r).mp hx
        induction hpath using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head x y hxy _ ih =>
          have hSame := (hπeq x y).mpr (.single hxy)
          have hy := hSame.symm.trans hx
          exact (ih hy).head (by simpa [R, hx] using And.intro hxy.1 hy)
      · exact .single (by simp [R, hx])
    obtain ⟨T⟩ := tree_of_reachable hReach
    refine ⟨⟨T.parent, (T.root_fixed), fun x hx hn => ?_, fun x _ => ⟨N, T.reaches_root x⟩⟩⟩
    have he := (mem_block _ _ _).mp hx
    have hT : G x (T.parent x) ∧ π (T.parent x) = π r := by
      simpa [R, he] using T.valid_edge x hn
    exact ⟨hT.1, (mem_block _ _ _).mpr hT.2⟩
  have he : (Finset.univ.filter fun x => π x ∈ S') = S := by ext x; simp [hmem]
  simpa only [he] using lift_contracted_potential π hπ hConn S'
    (quotient_has_potential (contracted_connected π hπ hConn) S' hS' hSc' hG' hCard) hLocal d

/-- A binary cut of a strongly connected bidirected graph has a uniform
dominant-family bound when one induced side has at most two components. -/
theorem bidirected_twoComponent_binaryCut_all_N [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : CutAtMostTwoComponents G S ∨ CutAtMostTwoComponents G Sᶜ)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ BinaryCutBound G S d α := by
  rcases hSide with h | h
  · obtain ⟨α, hα, ψ, hψ⟩ := bidirected_twoComponent_potential (by intro a b h; exact (hSym a b).mp h) hConn S hS hSc h d
    exact ⟨α, hα, binaryCutBound_of_potential hα hψ⟩
  · obtain ⟨α, hα, ψ, hψ⟩ := bidirected_twoComponent_potential (by intro a b h; exact (hSym a b).mp h) hConn Sᶜ hSc
      (by simpa using hS) h (fun e => -d e)
    exact ⟨α, hα, binaryCutBound_of_potential hα (potential_compl_neg hψ)⟩

theorem cutAtMostTwo_of_card {S : Finset (Fin N)}
    (hS : S.Nonempty) (hcard : S.card ≤ 2) : CutAtMostTwoComponents G S := by
  by_cases h : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    refine Or.inr ⟨{a}, {b}, by ext x; simp, by simp, by simp, by simpa using hab, ?_, ?_⟩
    · exact fun x hx => singleton_induced a x hx
    · exact fun x hx => singleton_induced b x hx
  have he : S.card = 1 := by have := Finset.card_pos.mpr hS; omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp he
  exact Or.inl (fun x hx => singleton_induced a x hx)

/-- A cut with at most two vertices on either side satisfies the
uniform binary-cut bound on any strongly connected bidirected graph. -/
theorem bidirected_cardTwo_binaryCut_all_N [DecidableRel G]
    (hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcard : S.card ≤ 2 ∨ Sᶜ.card ≤ 2) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ BinaryCutBound G S d α :=
  bidirected_twoComponent_binaryCut_all_N hLoopless hSym hConn S hS hSc
    (hcard.imp (cutAtMostTwo_of_card hS) (cutAtMostTwo_of_card hSc)) d

/-- Every nontrivial binary cut of a strongly connected bidirected graph with
at most five vertices has a dominant family simultaneously for all rates. -/
theorem bidirected_allCuts_N_le_five [DecidableRel G]
    (hN : N ≤ 5) (hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x)
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ BinaryCutBound G S d α := by
  have hcard : S.card + Sᶜ.card = N := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le]
    simpa using Finset.card_le_univ S
  exact bidirected_cardTwo_binaryCut_all_N hLoopless hSym hConn S hS hSc (by omega) d

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
