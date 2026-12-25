module

public import Mathlib.Combinatorics.Colex
public import FormalChemResearch.FancherHorowitz.MatrixFlow
public import FormalChemResearch.FancherHorowitz.RowBridge

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}
structure InducedInTree (H : Fin N → Fin N → Prop) (S : Finset (Fin N)) (r : Fin N) where
  parent : Fin N → Fin N
  root_fixed : parent r = r
  valid_edge (v : Fin N) : v ∈ S → v ≠ r → H v (parent v) ∧ parent v ∈ S
  reaches_root (v : Fin N) : v ∈ S → Exchange.Reach parent v r

def cutIndicator (S : Finset (Fin N)) := fun i => if i ∈ S then (1 : ℝ) else 0
def cutCost (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) (A : Profile G) :=
  fun i j => (cutIndicator S i - cutIndicator S j) * (totalData d A i + d (i,j))
def BinaryCutPotential (H : Fin N → Fin N → Prop) (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ) (A : Profile H) (p : Fin N → ℝ) :=
  ∀ i j, H i j → p i - p j ≤ (cutIndicator S i - cutIndicator S j) * (totalData d A i + d (i,j))
def PureBipartite (H : Fin N → Fin N → Prop) (S : Finset (Fin N)) :=
  ∀ i j, H i j → (i ∈ S ↔ j ∉ S)

theorem parentData_add {r : Fin N} (T : Row G r)
    (A B : Fin N × Fin N → ℝ) (t : ℝ) :
    parentData T (fun e => A e + t * B e) = parentData T A + t * parentData T B := by
  simp only [parentData, Finset.sum_add_distrib, Finset.mul_sum]

/-- A finite collection of strict score comparisons survives a positive perturbation. -/
theorem finite_perturbation {I : Type*} [Fintype I] (A B : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, A i < A j → A i + t * B i < A j + t * B j := by
  classical
  let bound : Option (I × I) → ℝ := fun x => x.elim 1 fun (i, j) =>
    if A i < A j then (A j - A i) / (|B i - B j| + 1) else 1
  have hpos (x) : 0 < bound x := by
    rcases x with _ | ⟨i, j⟩
    · norm_num [bound]
    · by_cases h : A i < A j
      · simpa [bound, h] using div_pos (sub_pos.mpr h)
          (show 0 < |B i - B j| + 1 by positivity)
      · simp [bound, h]
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ bound ⟨none, Finset.mem_univ _⟩
  refine ⟨bound x, hpos x, fun i j hij => ?_⟩
  have hle : bound x ≤ (A j - A i) / (|B i - B j| + 1) := by
    simpa [bound, hij] using hx (some (i, j)) (Finset.mem_univ _)
  have hmul := (le_div_iff₀ (show 0 < |B i - B j| + 1 by positivity)).mp hle
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (B i - B j)) (hpos x).le
  nlinarith only [hmul, habs, hpos x]

def cutEdgeIndex (n : ℕ) : Fin n × Fin n ↪ ℕ :=
  ⟨fun a => (finProdFinEquiv a).val,fun _ _ h => finProdFinEquiv.injective (Fin.ext h)⟩
def cutBinaryData := fun a : Fin N × Fin N => (2 : ℝ) ^ (cutEdgeIndex N a)

theorem cutBinaryScore_injective {r : Fin N} :
    Injective (fun T : Row G r => parentData T cutBinaryData) := by
  intro T U h
  let edges (V : Row G r) := (Finset.univ.erase r).map
    (⟨fun x => (x, V.parent x), fun _ _ hh => congrArg Prod.fst hh⟩ :
      Fin N ↪ Fin N × Fin N)
  have he : edges T = edges U := by
    apply Finset.map_injective (cutEdgeIndex N)
    apply Finset.geomSum_injective (n := 2) le_rfl
    simp only [edges, Finset.sum_map]
    change parentData T cutBinaryData = parentData U cutBinaryData at h
    simp only [parentData, cutBinaryData] at h
    exact_mod_cast h
  apply Row.ext
  funext x
  by_cases hx : x = r
  · subst x
    rw [T.root_fixed, U.root_fixed]
  · have hm : (x, T.parent x) ∈ edges U := he ▸
      Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm
    change (y, U.parent y) = (x, T.parent x) at hy
    have hyx := congrArg Prod.fst hy
    change y = x at hyx
    subst y
    exact (congrArg Prod.snd hy).symm

theorem lexicographic_dominance [DecidableRel G]
    (hTree : ∀ r, Nonempty (Row G r)) (A B D : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∀ r (T : Row G r),
      parentData T A ≤ parentData (α r) A ∧
      (parentData T A = parentData (α r) A →
        parentData T B ≤ parentData (α r) B) ∧
      (parentData T A = parentData (α r) A →
        parentData T B = parentData (α r) B →
        parentData T D ≤ parentData (α r) D) := by
  classical
  let I := Σ r, Row G r
  let a (i : I) := parentData i.2 A
  let b (i : I) := parentData i.2 B
  let d (i : I) := parentData i.2 D
  let z (i : I) := parentData i.2 cutBinaryData
  obtain ⟨t, ht, h₁⟩ := finite_perturbation a b
  let first (i : I) := a i + t * b i
  obtain ⟨u, hu, h₂⟩ := finite_perturbation first d
  let second (i : I) := first i + u * d i
  obtain ⟨v, hv, h₃⟩ := finite_perturbation second z
  let score (i : I) := second i + v * z i
  let x (e : Fin N × Fin N) := ((A e + t * B e) + u * D e) + v * cutBinaryData e
  have hx (r) (T : Row G r) : parentData T x = score ⟨r, T⟩ := by
    simp only [x, score, second, first, a, b, d, z, parentData_add]
  have first_lt {i j} (h : first i < first j) : score i < score j := h₃ _ _ (h₂ _ _ h)
  have second_lt {i j} (h : second i < second j) : score i < score j := h₃ _ _ h
  have hinj (r) : Injective (fun T : Row G r => score ⟨r, T⟩) := by
    intro T U h
    have he : second ⟨r, T⟩ = second ⟨r, U⟩ := le_antisymm
      (le_of_not_gt fun hh => (second_lt hh).ne h.symm)
      (le_of_not_gt fun hh => (second_lt hh).ne h)
    apply cutBinaryScore_injective
    change z ⟨r, T⟩ = z ⟨r, U⟩
    simpa only [score, he, add_right_inj, mul_right_inj' hv.ne'] using h
  have hmax (r) : ∃ T : Row G r, ∀ U : Row G r, score ⟨r, U⟩ ≤ score ⟨r, T⟩ := by
    obtain ⟨T⟩ := hTree r
    obtain ⟨U, _, hU⟩ := Finset.exists_max_image Finset.univ
      (fun V : Row G r => score ⟨r, V⟩) ⟨T, Finset.mem_univ _⟩
    exact ⟨U, fun V => hU V (Finset.mem_univ _)⟩
  choose α hα using hmax
  refine ⟨α, ⟨fun x₁ x₂ => Real.exp (x (x₁, x₂)), fun _ _ _ => Real.exp_pos _, ?_⟩, ?_⟩
  · intro r T hne
    simp only [rowMass, Exchange.productScore, ← Real.exp_sum, Real.exp_lt_exp]
    change parentData T x < parentData (α r) x
    rw [hx, hx]
    exact lt_of_le_of_ne (hα r T) (fun h => hne (hinj r h))
  · intro r T
    have hb : first ⟨r, T⟩ ≤ first ⟨r, α r⟩ :=
      le_of_not_gt fun h => (not_lt_of_ge (hα r T)) (first_lt h)
    have hd : second ⟨r, T⟩ ≤ second ⟨r, α r⟩ :=
      le_of_not_gt fun h => (not_lt_of_ge (hα r T)) (second_lt h)
    refine ⟨le_of_not_gt (fun h => (not_lt_of_ge hb) (h₁ _ _ h)), ?_, ?_⟩
    · intro he
      change a ⟨r, T⟩ = a ⟨r, α r⟩ at he
      simpa only [first, he, add_le_add_iff_left, mul_le_mul_iff_right₀ ht] using hb
    · intro ha' hb'
      change a ⟨r, T⟩ = a ⟨r, α r⟩ at ha'
      change b ⟨r, T⟩ = b ⟨r, α r⟩ at hb'
      simpa only [second, first, ha', hb', add_le_add_iff_left, mul_le_mul_iff_right₀ hu] using hd

def cutExits (S : Finset (Fin N)) {i : Fin N} (t : Row G i) :=
  Finset.filter (fun j => t.parent j ∉ S) (S.erase i)
def exitPenalty (S : Finset (Fin N)) :=
  fun a : Fin N × Fin N => if a.fst ∈ S ∧ a.snd ∉ S then (-1 : ℝ) else 0

theorem exitPenalty_score (S : Finset (Fin N)) {r : Fin N} (T : Row G r) :
    parentData T (exitPenalty S) = -(cutExits S T).card := by
  have hf : cutExits S T = (Finset.univ.erase r).filter
      (fun x => x ∈ S ∧ T.parent x ∉ S) := by
    ext x
    simp [cutExits, and_assoc]
  rw [hf, ← Finset.sum_boole (R := ℝ), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ S ∧ T.parent x ∉ S <;> simp [exitPenalty, h]

def tailData (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :=
  fun a : Fin N × Fin N => if a.fst ∈ S then d a else 0

theorem parentData_split (S : Finset (Fin N)) {r : Fin N}
    (T : Row G r) (d : Fin N × Fin N → ℝ) :
    parentData T d = parentData T (tailData S d) + parentData T (tailData Sᶜ d) := by
  simp only [parentData, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [tailData, hx]

theorem tailScore_eq_of_agree (S : Finset (Fin N)) {r : Fin N}
    (T U : Row G r) (d : Fin N × Fin N → ℝ)
    (h : ∀ x ∈ S, x ≠ r → T.parent x = U.parent x) :
    parentData T (tailData S d) = parentData U (tailData S d) := by
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hs : x ∈ S
  · rw [h x hs (Finset.mem_erase.mp hx).1]
  · simp [tailData, hs]

theorem tailScore_changeRoot (S : Finset (Fin N)) {a c : Fin N}
    (T : Row G a) (U : Row G c) (d : Fin N × Fin N → ℝ)
    (ha : a ∈ S) (hc : c ∉ S) (h : ∀ x ∈ S, x ≠ a → T.parent x = U.parent x) :
    parentData U (tailData S d) = parentData T (tailData S d) + d (a, U.parent a) := by
  have hs (r : Fin N) (V : Row G r) :
      parentData V (tailData S d) = ∑ x ∈ S.erase r, d (x, V.parent x) := by
    rw [parentData, show S.erase r = (Finset.univ.erase r).filter (· ∈ S) by ext; simp,
      Finset.sum_filter]
    rfl
  rw [hs, hs, Finset.erase_eq_of_notMem hc, ← Finset.sum_erase_add _ _ ha]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by
    rw [h x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1]

theorem iterate_reaches_of_agree {p p' : Fin N → Fin N} {x r : Fin N} {k : ℕ} {S : Finset (Fin N)}
    (hxS : x ∈ S) (hk : (p^[k]) x = r)
    (h : ∀ y ∈ S, y ≠ r → p' y = p y ∧ p y ∈ S) :
    ∃ j, (p'^[j]) x = r := by
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    · obtain ⟨j, hj⟩ := ih (h x hxS hx).2 (by simpa only [iterate_succ_apply] using hk)
      exact ⟨j + 1, by rwa [iterate_succ_apply, (h x hxS hx).1]⟩

/-- Only reachability to the desired root is needed when prescribing tree arcs. -/
theorem tree_of_reaches_root {R : Fin N → Fin N → Prop} {r : Fin N}
    (hR : ∀ v, ReflTransGen R v r) : Nonempty (Row R r) := by
  classical
  let R' (x y : Fin N) := R x y ∨ x = r
  have hConn (x y : Fin N) : ReflTransGen R' x y :=
    (ReflTransGen.mono (p := R') (fun _ _ h => Or.inl h) x r (hR x)).tail (Or.inr rfl)
  obtain ⟨T⟩ := trees_of_strongly_connected hConn r
  exact ⟨⟨T.parent, T.legal.1, fun v hv => (T.valid_edge v hv).resolve_right hv⟩⟩

abbrev OutsideArc (H : Fin N → Fin N → Prop) (S : Finset (Fin N)) :=
  fun i j => i ∉ S ∧ j ∉ S ∧ H i j

theorem last_exit {S : Finset (Fin N)} {a c : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (h : ReflTransGen G a c) :
    ∃ u ∈ S, ∃ b ∉ S, G u b ∧ ReflTransGen (OutsideArc G S) b c := by
  have aux (v) (h : ReflTransGen G a v) : v ∈ S ∨
      ∃ u ∈ S, ∃ b ∉ S, G u b ∧ ReflTransGen (OutsideArc G S) b v := by
    induction h with
    | refl => exact Or.inl ha
    | @tail x y _ hxy ih =>
      by_cases hy : y ∈ S
      · exact Or.inl hy
      · obtain hx | ⟨u, hu, b, hb, hub, hp⟩ := ih
        · exact Or.inr ⟨x, hx, y, hy, hxy, .refl⟩
        · by_cases hx : x ∈ S
          · exact Or.inr ⟨x, hx, y, hy, hxy, .refl⟩
          · exact Or.inr ⟨u, hu, b, hb, hub, hp.tail ⟨hx, hy, hxy⟩⟩
  exact (aux c h).resolve_left hc

theorem induced_path {S : Finset (Fin N)} {a x : Fin N}
    (A : InducedInTree G S a) (hx : x ∈ S) {R : Fin N → Fin N → Prop}
    (h : ∀ v ∈ S, v ≠ a → R v (A.parent v)) : ReflTransGen R x a := by
  obtain ⟨k, hk⟩ := A.reaches_root x hx
  induction k generalizing x with
  | zero =>
    change x = a at hk
    subst x
    exact .refl
  | succ k ih =>
    by_cases he : x = a
    · subst x
      exact .refl
    · exact (ih (A.valid_edge x hx he).2 (by simpa only [iterate_succ_apply] using hk)).head
        (h x hx he)

theorem prescribe_inside {S : Finset (Fin N)} {a c : Fin N}
    (hConn : ∀ x y, ReflTransGen G x y) (A : InducedInTree G S a)
    (p : Fin N → Fin N)
    (hAgree : ∀ x ∈ S, x ≠ a → A.parent x = p x)
    (hFrom : ReflTransGen (fun x y => G x y ∧ (x ∈ S → y = p x)) a c) :
    ∃ T : Row G c, ∀ x ∈ S, x ≠ c → T.parent x = p x := by
  let R (x y : Fin N) := G x y ∧ (x ∈ S → y = p x)
  have hS (x) (hx : x ∈ S) : ReflTransGen R x c :=
    (induced_path A hx (fun v hv hne => ⟨(A.valid_edge v hv hne).1, fun _ => hAgree v hv hne⟩)).trans hFrom
  have hReach (x) : ReflTransGen R x c := by
    induction hConn x a using ReflTransGen.head_induction_on with
    | refl => exact hFrom
    | @head v u he _ ih =>
      by_cases hv : v ∈ S
      · exact hS v hv
      · exact ih.head ⟨he, fun h => (hv h).elim⟩
  obtain ⟨T⟩ := tree_of_reaches_root hReach
  exact ⟨⟨T.parent, T.legal.1, fun x hx => (T.valid_edge x hx).1⟩,
    fun x hx hxc => (T.valid_edge x hxc).2 hx⟩

theorem outsideTree_with_exit {S : Finset (Fin N)} {a b c : Fin N}
    (hConn : ∀ x y, ReflTransGen G x y)
    (ha : a ∈ S) (hc : c ∉ S) (he : G a b)
    (hPath : ReflTransGen (OutsideArc G S) b c) (A : InducedInTree G S a) :
    ∃ T : Row G c, T.parent a = b ∧
      ∀ x ∈ S, x ≠ a → T.parent x = A.parent x := by
  let p := update A.parent a b
  have hFrom : ReflTransGen (fun x y => G x y ∧ (x ∈ S → y = p x)) a c :=
    (ReflTransGen.mono (p := fun x y => G x y ∧ (x ∈ S → y = p x))
      (fun _ _ (h : OutsideArc G S _ _) => ⟨h.2.2, fun hx => (h.1 hx).elim⟩) b c hPath).head
      ⟨he, fun _ => (update_self a b A.parent).symm⟩
  obtain ⟨T, hT⟩ := prescribe_inside hConn A p
    (fun _ _ hx => (update_of_ne hx _ _).symm) hFrom
  exact ⟨T, (hT a ha (ne_of_mem_of_not_mem ha hc)).trans (update_self _ _ _),
    fun x hx hxa => (hT x hx (ne_of_mem_of_not_mem hx hc)).trans (update_of_ne hxa _ _)⟩

theorem cutExits_nonempty {S : Finset (Fin N)} {c : Fin N}
    (ha : S.Nonempty) (hc : c ∉ S) (T : Row G c) : (cutExits S T).Nonempty := by
  obtain ⟨a, ha⟩ := ha
  have h (k : ℕ) (u : Fin N) (hu : u ∈ S) (hk : (T.parent^[k]) u = c) :
      (cutExits S T).Nonempty := by
    induction k generalizing u with
    | zero => exact (hc (hk ▸ hu)).elim
    | succ k ih =>
      by_cases hp : T.parent u ∈ S
      · exact ih (T.parent u) hp (by simpa only [iterate_succ_apply] using hk)
      · exact ⟨u, by simp [cutExits, hu, hp, ne_of_mem_of_not_mem hu hc]⟩
  exact h N a ha (T.reaches_root a)

theorem cutExits_eq_singleton {S : Finset (Fin N)} {a b c : Fin N}
    (ha : a ∈ S) (hb : b ∉ S) (hc : c ∉ S)
    (T : Row G c) (hpa : T.parent a = b)
    (hStay : ∀ x ∈ S, x ≠ a → T.parent x ∈ S) :
    cutExits S T = {a} := by
  ext x
  by_cases hx : x = a
  · subst x
    simp [cutExits, ha, hb, hpa, ne_of_mem_of_not_mem ha hc]
  · by_cases hs : x ∈ S
    · simp [cutExits, hx, hs, hStay x hs hx]
    · simp [cutExits, hx, hs]

theorem zero_or_one_exit {S : Finset (Fin N)}
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a)) (r : Fin N) :
    ∃ T : Row G r, (cutExits S T).card = if r ∈ S then 0 else 1 := by
  by_cases hr : r ∈ S
  · obtain ⟨A⟩ := hTree r hr
    obtain ⟨T, hT⟩ := prescribe_inside hConn A A.parent (fun _ _ _ => rfl) .refl
    refine ⟨T, ?_⟩
    rw [ite_eq_left hr, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxr, hxS, hxp⟩ : x ≠ r ∧ x ∈ S ∧ T.parent x ∉ S := by
      simpa [cutExits, and_assoc] using hx
    exact hxp (hT x hxS hxr ▸ (A.valid_edge x hxS hxr).2)
  · obtain ⟨v, hv⟩ := hS
    obtain ⟨a, ha, b, hb, he, hp⟩ := last_exit hv hr (hConn v r)
    obtain ⟨A⟩ := hTree a ha
    obtain ⟨T, hpa, hrest⟩ := outsideTree_with_exit hConn ha hr he hp A
    refine ⟨T, ?_⟩
    rw [ite_eq_right hr, cutExits_eq_singleton ha hb hr T hpa, Finset.card_singleton]
    intro x hx hxa
    rw [hrest x hx hxa]
    exact (A.valid_edge x hx hxa).2

def induced_of_no_exit {S : Finset (Fin N)} {r : Fin N} (T : Row G r)
    (hT : cutExits S T = ∅) : InducedInTree G S r :=
  ⟨T.parent,T.root_fixed,fun x hx hxr => ⟨T.valid_edge x hxr,by

    by_contra hp
    have : x ∈ cutExits S T := by simp [cutExits, hxr, hx, hp]
    simp [hT] at this
    ⟩,fun x _ => T.legal.1.path x⟩

def rerootInside {S : Finset (Fin N)} {a c y : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (hy : y ∈ S) (he : G c y)
    (A : InducedInTree G S a) (B : Row G c) : Row G a := by
  let p := fun x => if x ∈ S then A.parent x else update B.parent c y x

  have hroot : p a = a := by simp [p, ha, A.root_fixed]
  have hinside (x : Fin N) (hx : x ∈ S) : ∃ k, (p^[k]) x = a := by
    obtain ⟨k, hk⟩ := A.reaches_root x hx
    exact iterate_reaches_of_agree hx hk fun v hv hva =>
      ⟨ite_eq_left hv, (A.valid_edge v hv hva).2⟩
  have hcstep : p c = y := by simp [p, hc]
  have hentry : ∃ k, (p^[k]) c = a := by
    obtain ⟨k, hk⟩ := hinside y hy
    exact ⟨k + 1, by rwa [iterate_succ_apply, hcstep]⟩
  have hreach (k : ℕ) (x : Fin N) (hk : (B.parent^[k]) x = c) :
      ∃ j, (p^[j]) x = a := by
    induction k generalizing x with
    | zero => exact (show x = c from hk).symm ▸ hentry
    | succ k ih =>
      by_cases hx : x ∈ S
      · exact hinside x hx
      · by_cases hxc : x = c
        · exact hxc.symm ▸ hentry
        · obtain ⟨j, hj⟩ := ih (B.parent x) (by simpa only [iterate_succ_apply] using hk)
          exact ⟨j + 1, by rwa [iterate_succ_apply, show p x = B.parent x by simp [p, hx, hxc]]⟩

  refine ⟨p,⟨hroot,fun x => hreach N x (B.reaches_root x)⟩,?_⟩

  intro x hxa
  by_cases hx : x ∈ S
  · simpa [p, hx] using (A.valid_edge x hx hxa).1
  · by_cases hxc : x = c
    · subst x
      simpa only [hcstep] using he
    · simpa [p, hx, hxc] using B.valid_edge x hxc

theorem parentData_neg {r : Fin N} (T : Row G r) (d : Fin N × Fin N → ℝ) :
    parentData T (fun e => -d e) = -parentData T d :=
  Finset.sum_neg_distrib _

theorem connectedSide_excursion [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a))
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧
      ∀ {a b c y}, a ∈ S → b ∉ S → c ∉ S → y ∈ S → G a b → G c y →
        ReflTransGen (OutsideArc G S) b c →
        totalData d α c + d (c, y) ≤ totalData d α a + d (a, b) := by
  let inner := tailData S d
  let outer := tailData Sᶜ d
  -- Per root, minimizing exits maximizes the count of internal arcs.
  -- Then minimize the data of the internal tree plus its exit, and maximize outside data.
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance (trees_of_strongly_connected hConn)
    (exitPenalty S) (fun e => -inner e) outer
  have hexits (r) : (cutExits S (α r)).card = if r ∈ S then 0 else 1 := by
    obtain ⟨T, hT⟩ := zero_or_one_exit hS hConn hTree r
    have h := (hopt r T).1
    rw [exitPenalty_score, exitPenalty_score, neg_le_neg_iff] at h
    have hle : (cutExits S (α r)).card ≤ (cutExits S T).card := by exact_mod_cast h
    rw [hT] at hle
    by_cases hr : r ∈ S
    · rw [ite_eq_left hr] at *
      omega
    · rw [ite_eq_right hr] at *
      have hpos := Finset.card_pos.mpr (cutExits_nonempty hS hr (α r))
      omega
  refine ⟨α, hα, fun {a b c y} ha hb hc hy he hf hp => ?_⟩
  have hzero : cutExits S (α a) = ∅ := Finset.card_eq_zero.mp (by simpa [ha] using hexits a)
  let A := induced_of_no_exit (α a) hzero
  obtain ⟨U, hU, hUrest⟩ := outsideTree_with_exit hConn ha hc he hp A
  have hUc : (cutExits S U).card = 1 := by
    rw [cutExits_eq_singleton ha hb hc U hU, Finset.card_singleton]
    exact fun x hx hxa => hUrest x hx hxa ▸ (A.valid_edge x hx hxa).2
  have hin := (hopt c U).2.1 (by
    rw [exitPenalty_score, exitPenalty_score, hexits, ite_eq_right hc, hUc])
  rw [parentData_neg, parentData_neg, neg_le_neg_iff] at hin
  have hUdata := tailScore_changeRoot S (α a) U d ha hc (fun x hx hxa => (hUrest x hx hxa).symm)
  change parentData U inner = parentData (α a) inner + d (a, U.parent a) at hUdata
  rw [hUdata, hU] at hin
  let V := rerootInside ha hc hy hf A (α c)
  have hVeq (x) (hx : x ∈ S) : V.parent x = (α a).parent x := by
    change (if x ∈ S then (α a).parent x else update (α c).parent c y x) = _
    rw [ite_eq_left hx]
  have hVexit : cutExits S V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxa, hxS, hxp⟩ : x ≠ a ∧ x ∈ S ∧ V.parent x ∉ S := by
      simpa [cutExits, and_assoc] using hx
    exact hxp (hVeq x hxS ▸ (A.valid_edge x hxS hxa).2)
  have hVinner : parentData V inner = parentData (α a) inner :=
    tailScore_eq_of_agree S V (α a) d (fun x hx _ => hVeq x hx)
  have hout := (hopt a V).2.2 (by simp [exitPenalty_score, hVexit, hzero])
    (by rw [parentData_neg, parentData_neg, hVinner])
  have hVout := tailScore_changeRoot Sᶜ (α c) V d
    (Finset.mem_compl.mpr hc) (by simpa using ha) (by
      intro x hx hxc
      change (α c).parent x = (if x ∈ S then (α a).parent x else update (α c).parent c y x)
      rw [ite_eq_right (Finset.mem_compl.mp hx), update_of_ne hxc])
  have hVc : V.parent c = y := by
    change (if c ∈ S then (α a).parent c else update (α c).parent c y c) = _
    simp [hc]
  change parentData V outer = parentData (α c) outer + d (c, V.parent c) at hVout
  rw [hVout, hVc] at hout
  rw [totalData_parent, totalData_parent,
    parentData_split S (α c) d, parentData_split S (α a) d]
  change parentData (α c) inner + parentData (α c) outer + d (c, y) ≤
    parentData (α a) inner + parentData (α a) outer + d (a, b)
  linarith only [hin, hout]

theorem cut_potential_of_connectedSide [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a)) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤ cutCost S d α a b := by
  classical
  obtain ⟨α, hα, hex⟩ := connectedSide_excursion S hS hConn hTree d
  let returns (x : Fin N) := Finset.univ.filter fun e : Fin N × Fin N =>
    e.1 ∉ S ∧ e.2 ∈ S ∧ G e.1 e.2 ∧ ReflTransGen (OutsideArc G S) x e.1
  let g (e : Fin N × Fin N) := totalData d α e.1 + d e
  have hreturns (x) (hx : x ∉ S) : (returns x).Nonempty := by
    obtain ⟨a, ha⟩ := hS
    have firstEntry (u : Fin N) (p : ReflTransGen G u a) : u ∈ S ∨
        ∃ e : Fin N × Fin N, e.1 ∉ S ∧ e.2 ∈ S ∧ G e.1 e.2 ∧
          ReflTransGen (OutsideArc G S) u e.1 := by
      induction p using ReflTransGen.head_induction_on with
      | refl => exact Or.inl ha
      | @head z v he _ ih =>
        by_cases hz : z ∈ S
        · exact Or.inl hz
        · by_cases hv : v ∈ S
          · exact Or.inr ⟨(z, v), hz, hv, he, .refl⟩
          · obtain ⟨e, hs, ht, he', hp⟩ := ih.resolve_left hv
            exact Or.inr ⟨e, hs, ht, he', hp.head ⟨hz, hv, he⟩⟩
    obtain ⟨e, h⟩ := (firstEntry x (hConn x a)).resolve_left hx
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  -- The potential records the best reachable return along the outside subgraph.
  let φ (x : Fin N) : ℝ := if hx : x ∉ S then -(returns x).sup' (hreturns x hx) g else 0
  refine ⟨α, hα, φ, fun a b he => ?_⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [φ, cutCost, cutIndicator, ha, hb]
  · have hsup : (returns b).sup' (hreturns b hb) g ≤ g (a, b) := by
      apply Finset.sup'_le
      intro e hm
      obtain ⟨hc, hy, hf, hp⟩ := (Finset.mem_filter.mp hm).2
      exact hex ha hb hc hy he hf hp
    simpa [φ, cutCost, cutIndicator, ha, hb, g] using hsup
  · have hm : (a, b) ∈ returns a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, he, .refl⟩
    have hsup := Finset.le_sup' g hm
    simpa only [φ, dite_eq_left ha, dite_eq_right (not_not_intro hb), cutCost,
      cutIndicator, ite_eq_right ha, ite_eq_left hb, zero_sub, sub_zero, neg_one_mul, g] using
      neg_le_neg hsup
  · have hsup : (returns b).sup' (hreturns b hb) g ≤ (returns a).sup' (hreturns a ha) g := by
      apply Finset.sup'_le
      intro e hm
      obtain ⟨hc, hy, hf, hp⟩ := (Finset.mem_filter.mp hm).2
      exact Finset.le_sup' g (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc, hy, hf, hp.head ⟨ha, hb, he⟩⟩ : e ∈ returns a)
    simpa [φ, cutCost, cutIndicator, ha, hb, sub_nonpos] using hsup

theorem cutCost_compl_neg (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ)
    (α : Profile G) (a b : Fin N) :
    cutCost Sᶜ (fun e => -d e) α a b = cutCost S d α a b := by
  have hneg : totalData (fun e => -d e) α a = -totalData d α a := by
    simp only [totalData, mul_neg, Finset.sum_neg_distrib]
  rw [cutCost, hneg]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [cutCost, cutIndicator, ha, hb, add_comm]

theorem cut_potential [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ a))) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤ cutCost S d α a b := by
  rcases hSide with h | h
  · exact cut_potential_of_connectedSide S hS hConn h d
  · obtain ⟨α, hα, φ, hφ⟩ := cut_potential_of_connectedSide Sᶜ hSc hConn h (fun e => -d e)
    exact ⟨α, hα, φ, fun a b he => cutCost_compl_neg S d α a b ▸ hφ a b he⟩

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
