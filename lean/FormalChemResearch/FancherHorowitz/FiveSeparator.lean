module

public import FormalChemResearch.FancherHorowitz.Minor
public import FormalChemResearch.FancherHorowitz.Pendant

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Five
noncomputable section
abbrev Vertex := Fin 5
abbrev Parents := Vertex → Vertex
def outgoingChoice (i : Vertex) (b : Bool) : Vertex := (if b then ![2,3,4,4,1] else ![1,2,4,0,1]) i
theorem alternatives : ∀ i j, wheel i j ↔ j = outgoingChoice i false ∨ j = outgoingChoice i true := by decide +kernel

theorem G_n5_loopless : ∀ u, ¬ wheel u u := by decide +kernel

def rate (i j : Vertex) : ℕ := if (i,j) ∈ [(0,1),(1,2),(3,4)] then 2 else 1
def W_n5 := fun i j => (rate i j : ℝ)

private theorem rate_pos_on_edges : ∀ u v, wheel u v → 0 < rate u v := by decide +kernel

theorem W_n5_pos_on_edges (u v : Fin 5) (h : wheel u v) : 0 < W_n5 u v := by
  change (0 : ℝ) < (rate u v : ℝ)
  exact_mod_cast rate_pos_on_edges u v h

def parentLists : Vertex → List Parents := ![
  [![0, 3, 4, 0, 1]],
  [![1, 1, 4, 0, 1],![1, 1, 4, 4, 1],![2, 1, 4, 0, 1],![2, 1, 4, 4, 1]],
  [![1, 2, 2, 0, 1],![1, 2, 2, 4, 1],![2, 2, 2, 0, 1],![2, 2, 2, 4, 1],![2, 3, 2, 0, 1]],
  [![1, 3, 4, 3, 1],![2, 3, 4, 3, 1]],
  [![1, 2, 4, 0, 4],![1, 2, 4, 4, 4],![1, 3, 4, 4, 4],![2, 2, 4, 0, 4],![2, 2, 4, 4, 4],![2, 3, 4, 0, 4],![2, 3, 4, 4, 4]]
  ]
abbrev TreeIndex (i : Vertex) := Fin (List.length (parentLists i))
def listedParents (i : Vertex) := fun k : TreeIndex i => (parentLists i)[k.val]
abbrev ReachesRoot (r : Vertex) (p : Parents) := ∀ j, p^[5] j = r
def checkRoot (i : Vertex) (p : Parents) := decide (p i = i ∧ ReachesRoot i p)
theorem checkRoot_iff (i : Vertex) (p : Parents) :
    checkRoot i p = true ↔ p i = i ∧ ReachesRoot i p := decide_eq_true_iff

private theorem listedParents_checked : ∀ r (i : TreeIndex r),
    checkRoot r (listedParents r i) = true ∧
    (∀ v, v ≠ r → wheel v (listedParents r i v)) := by decide +kernel

theorem listedParents_valid : ∀ r (i : TreeIndex r),
    listedParents r i r = r ∧
    (∀ v, v ≠ r → wheel v (listedParents r i v)) ∧
    ReachesRoot r (listedParents r i) := by
  intro r i
  obtain ⟨hroot, hreach⟩ := (checkRoot_iff r _).mp (listedParents_checked r i).1
  exact ⟨hroot, (listedParents_checked r i).2, hreach⟩

def listedTree (i : Vertex) (k : TreeIndex i) : Row wheel i :=
  let h := listedParents_valid i k
  Row.ofSteps _ h.1 h.2.1 h.2.2
def candidate (r : Vertex) (a b d : Bool) :=
  fun v => if v = r then r else outgoingChoice v (![a,b,false,d,false] v)

private theorem outgoingChoice_eq {r : Vertex} (v : Vertex) (T : Row wheel r) (hv : v ≠ r) :
    outgoingChoice v (decide (T.parent v = outgoingChoice v true)) = T.parent v := by
  have he := T.valid_edge v hv
  rw [alternatives] at he
  by_cases hp : T.parent v = outgoingChoice v true
  · rw [decide_eq_true hp]
    exact hp.symm
  · rw [decide_eq_false hp]
    exact (he.resolve_right hp).symm

private theorem candidate_eq (r : Vertex) (T : Row wheel r) :
    candidate r
      (decide (T.parent 0 = outgoingChoice 0 true))
      (decide (T.parent 1 = outgoingChoice 1 true))
      (decide (T.parent 3 = outgoingChoice 3 true)) = T.parent := by
  funext v
  by_cases hv : v = r
  · subst v
    simpa [candidate] using T.root_fixed.symm
  have hchoice := outgoingChoice_eq v T hv
  rw [candidate, ite_eq_right hv]
  have he := T.valid_edge v hv
  rw [alternatives] at he
  fin_cases v
  · exact hchoice
  · exact hchoice
  · exact he.elim Eq.symm Eq.symm
  · exact hchoice
  · exact he.elim Eq.symm Eq.symm

def sameParents (p q : Parents) := decide (∀ i, p i = q i)
theorem sameParents_iff (p q : Parents) : sameParents p q = true ↔ p = q :=
  decide_eq_true_iff.trans funext_iff.symm

private theorem candidate_listed : ∀ (r : Vertex) (a b d : Bool),
    checkRoot r (candidate r a b d) = true →
    ∃ i : TreeIndex r, sameParents (listedParents r i) (candidate r a b d) = true := by
  decide +kernel

private theorem listedTree_surjective (r : Vertex) : Function.Surjective (listedTree r) := by
  intro T
  have h := candidate_eq r T
  have hcheck := (checkRoot_iff r T.parent).mpr ⟨T.root_fixed, T.reaches_root⟩
  obtain ⟨i, hi⟩ := candidate_listed r _ _ _ (h.symm ▸ hcheck)
  exact ⟨i, Row.ext (((sameParents_iff _ _).mp hi).trans h)⟩

private theorem listedParents_distinct : ∀ r (i j : TreeIndex r),
    sameParents (listedParents r i) (listedParents r j) = true → i = j := by decide +kernel

private theorem listedTree_injective (r : Vertex) : Function.Injective (listedTree r) :=
  fun i j h => listedParents_distinct r i j ((sameParents_iff _ _).mpr
    (congrArg Row.parent h))

private theorem listedTree_bijective (r : Vertex) : Function.Bijective (listedTree r) :=
  ⟨listedTree_injective r, listedTree_surjective r⟩

private theorem tree_reaches (r : Vertex) (T : Row wheel r) (n : ℕ) (v : Vertex)
    (h : (T.parent^[n]) v = r) : Relation.ReflTransGen wheel v r := by
  induction n generalizing v with
  | zero =>
    change v = r at h
    exact h ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    by_cases hv : v = r
    · exact hv ▸ Relation.ReflTransGen.refl
    · rw [Function.iterate_succ_apply] at h
      exact (ih (T.parent v) h).head (T.valid_edge v hv)

theorem G_n5_strongly_connected (u v : Fin 5) : Relation.ReflTransGen wheel u v := by
  have h : ∀ r : Vertex, 0 < (parentLists r).length := by decide +kernel
  let T := listedTree v ⟨0, h v⟩
  exact tree_reaches v T 5 u (T.reaches_root u)

def weight (r : Vertex) (k : TreeIndex r) :=
  Finset.prod (Finset.univ.erase r) fun i => rate i (listedParents r k i)
def treeWeightTotals_G_n5 : Vertex → ℕ := ![1,9,19,3,25]

private theorem weight_sum_checked : ∀ r, (∑ i : TreeIndex r, weight r i) = treeWeightTotals_G_n5 r := by
  decide +kernel

theorem treeSum_G_n5_eq (r : Fin 5) : partition wheel W_n5 r = (treeWeightTotals_G_n5 r : ℝ) := by
  unfold partition
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => rowMass W_n5 (listedTree r i)) (rowMass W_n5) (fun _ => rfl)]
  rw [← weight_sum_checked r, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowMass, Exchange.productScore, weight, Nat.cast_prod]
  rfl

theorem treeSum_G_n5_pos (r : Fin 5) : 0 < partition wheel W_n5 r := by
  have h : ∀ r, 0 < treeWeightTotals_G_n5 r := by decide +kernel
  rw [treeSum_G_n5_eq]
  exact_mod_cast h r

def L_n5 (X : Vertex → Vertex × Vertex → ℝ) :=
  -X 1 (0,2) + (X 1 (3,4) - X 0 (3,4)) + (X 2 (1,2) - X 0 (1,2)) +
    (X 2 (3,0) - X 0 (3,0)) + X 4 (0,2)
def edgeWeightSum (r : Vertex) (e : Vertex × Vertex) :=
  Finset.sum Finset.univ fun k : TreeIndex r =>
    if e.fst ≠ r ∧ listedParents r k e.fst = e.snd then weight r k else 0

private theorem P_mat_G_n5_eq (r : Vertex) (e : Vertex × Vertex) :
    prob wheel W_n5 r e = (edgeWeightSum r e : ℝ) / treeWeightTotals_G_n5 r := by
  unfold prob
  rw [treeSum_G_n5_eq]
  congr 1
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => if (listedTree r i).usesEdge e then rowMass W_n5 (listedTree r i) else 0)
    (fun T => if T.usesEdge e then rowMass W_n5 T else 0) (fun _ => rfl)]
  simp only [edgeWeightSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e.1 ≠ r ∧ listedParents r i e.1 = e.2 <;>
    simp [Row.usesEdge, listedTree, Row.ofSteps, rowMass, Exchange.productScore, weight, Nat.cast_prod, W_n5, h]

theorem L_n5_P_mat_G_n5 : L_n5 (prob wheel W_n5) = 1438 / 1425 := by
  have h₁ : edgeWeightSum 1 (0, 2) = 3 := by decide +kernel
  have h₂ : edgeWeightSum 1 (3, 4) = 6 := by decide +kernel
  have h₃ : edgeWeightSum 0 (3, 4) = 0 := by decide +kernel
  have h₄ : edgeWeightSum 2 (1, 2) = 18 := by decide +kernel
  have h₅ : edgeWeightSum 0 (1, 2) = 0 := by decide +kernel
  have h₆ : edgeWeightSum 2 (3, 0) = 7 := by decide +kernel
  have h₇ : edgeWeightSum 0 (3, 0) = 1 := by decide +kernel
  have h₈ : edgeWeightSum 4 (0, 2) = 9 := by decide +kernel
  simp only [L_n5, P_mat_G_n5_eq, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  norm_num [treeWeightTotals_G_n5]

theorem L_n5_separation_gap : (L_n5 (prob wheel W_n5) - 1) / 5 = 13 / 7125 := by
  rw [L_n5_P_mat_G_n5]
  norm_num

abbrev FamilyIndex := Fin 4 × Fin 5 × Fin 2 × Fin 7
def rootZeroIndex : TreeIndex 0 := ⟨0,by decide⟩
def indexedFamily (i : FamilyIndex) : Profile wheel :=
  fun r => listedTree r (Fin.cases (motive := TreeIndex) rootZeroIndex
    (Fin.cases (motive := fun j => TreeIndex j.succ) i.1
      (Fin.cases (motive := fun j => TreeIndex j.succ.succ) i.2.1
        (Fin.cases (motive := fun j => TreeIndex j.succ.succ.succ) i.2.2.1
          (Fin.cases (motive := fun j => TreeIndex j.succ.succ.succ.succ) i.2.2.2 (fun z => Fin.elim0 z))))) r)

private theorem indexedFamily_bijective : Function.Bijective indexedFamily := by
  constructor
  · intro i j h
    exact Prod.ext (listedTree_injective 1 (congrFun h 1))
      (Prod.ext (listedTree_injective 2 (congrFun h 2))
        (Prod.ext (listedTree_injective 3 (congrFun h 3))
          (listedTree_injective 4 (congrFun h 4))))
  · intro σ
    obtain ⟨i, hi⟩ := listedTree_surjective 0 (σ 0)
    obtain ⟨j, hj⟩ := listedTree_surjective 1 (σ 1)
    obtain ⟨k, hk⟩ := listedTree_surjective 2 (σ 2)
    obtain ⟨l, hl⟩ := listedTree_surjective 3 (σ 3)
    obtain ⟨m, hm⟩ := listedTree_surjective 4 (σ 4)
    have h0 : i = rootZeroIndex := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [h0] at hi
    refine ⟨(j, k, l, m), funext fun r => ?_⟩
    fin_cases r
    · exact hi
    · exact hj
    · exact hk
    · exact hl
    · exact hm

theorem treeFamilies_G_n5_card : Fintype.card (Profile wheel) = 280 := by
  rw [← Fintype.card_congr (Equiv.ofBijective indexedFamily indexedFamily_bijective)]
  simp [Fintype.card_prod]

def value (i : FamilyIndex) : ℤ :=
  let d := fun r a b => if (indexedFamily i r).parent a = b then (1 : ℤ) else 0;
  -d 1 0 2 + (d 1 3 4 - d 0 3 4) + (d 2 1 2 - d 0 1 2) +
    (d 2 3 0 - d 0 3 0) + d 4 0 2
def replacement (i : FamilyIndex) : FamilyIndex :=
  if i = (0, 0, 0, 3) then (0, 0, 1, 0) else
  if i = (0, 0, 0, 4) then (0, 0, 1, 1) else
  if i = (0, 0, 0, 5) then (0, 4, 0, 0) else
  if i = (0, 0, 0, 6) then (0, 0, 1, 2) else
  if i = (0, 0, 1, 3) then (0, 2, 0, 3) else
  if i = (0, 0, 1, 4) then (0, 1, 1, 3) else
  if i = (0, 0, 1, 5) then (0, 2, 0, 5) else
  if i = (0, 0, 1, 6) then (0, 1, 1, 5) else
  if i = (0, 2, 0, 3) then (0, 0, 1, 3) else
  if i = (0, 2, 0, 4) then (0, 0, 1, 4) else
  if i = (0, 2, 0, 5) then (0, 0, 1, 5) else
  if i = (0, 2, 0, 6) then (0, 0, 1, 6) else
  if i = (0, 2, 1, 3) then (2, 0, 1, 3) else
  if i = (0, 2, 1, 4) then (0, 3, 1, 3) else
  if i = (0, 2, 1, 5) then (0, 4, 1, 3) else
  if i = (0, 2, 1, 6) then (0, 3, 1, 5) else
  if i = (1, 0, 0, 0) then (0, 0, 0, 1) else
  if i = (1, 0, 0, 1) then (0, 1, 0, 1) else
  if i = (1, 0, 0, 2) then (0, 1, 0, 2) else
  if i = (1, 0, 0, 3) then (0, 0, 0, 4) else
  if i = (1, 0, 0, 4) then (0, 1, 0, 4) else
  if i = (1, 0, 0, 5) then (0, 0, 0, 6) else
  if i = (1, 0, 0, 6) then (0, 1, 0, 6) else
  if i = (1, 0, 1, 0) then (0, 0, 0, 4) else
  if i = (1, 0, 1, 1) then (0, 1, 0, 4) else
  if i = (1, 0, 1, 2) then (0, 1, 0, 6) else
  if i = (1, 0, 1, 3) then (0, 0, 1, 4) else
  if i = (1, 0, 1, 4) then (0, 1, 1, 4) else
  if i = (1, 0, 1, 5) then (0, 0, 1, 6) else
  if i = (1, 0, 1, 6) then (0, 1, 1, 6) else
  if i = (1, 1, 0, 3) then (0, 1, 0, 4) else
  if i = (1, 1, 0, 4) then (1, 1, 1, 1) else
  if i = (1, 1, 0, 5) then (0, 1, 0, 6) else
  if i = (1, 1, 0, 6) then (1, 1, 1, 2) else
  if i = (1, 1, 1, 3) then (0, 1, 1, 4) else
  if i = (1, 1, 1, 4) then (1, 3, 0, 4) else
  if i = (1, 1, 1, 5) then (0, 1, 1, 6) else
  if i = (1, 1, 1, 6) then (1, 3, 0, 6) else
  if i = (1, 2, 0, 0) then (0, 0, 0, 4) else
  if i = (1, 2, 0, 1) then (0, 1, 0, 4) else
  if i = (1, 2, 0, 2) then (0, 1, 0, 6) else
  if i = (1, 2, 0, 3) then (0, 0, 1, 4) else
  if i = (1, 2, 0, 4) then (0, 1, 1, 4) else
  if i = (1, 2, 0, 5) then (0, 0, 1, 6) else
  if i = (1, 2, 0, 6) then (0, 1, 1, 6) else
  if i = (1, 2, 1, 0) then (0, 0, 1, 4) else
  if i = (1, 2, 1, 1) then (0, 1, 1, 4) else
  if i = (1, 2, 1, 2) then (0, 1, 1, 6) else
  if i = (1, 2, 1, 3) then (0, 2, 1, 4) else
  if i = (1, 2, 1, 4) then (0, 3, 1, 4) else
  if i = (1, 2, 1, 5) then (0, 2, 1, 6) else
  if i = (1, 2, 1, 6) then (0, 3, 1, 6) else
  if i = (1, 3, 0, 3) then (0, 1, 1, 4) else
  if i = (1, 3, 0, 4) then (1, 1, 1, 4) else
  if i = (1, 3, 0, 5) then (0, 1, 1, 6) else
  if i = (1, 3, 0, 6) then (1, 1, 1, 6) else
  if i = (1, 3, 1, 3) then (0, 3, 1, 4) else
  if i = (1, 3, 1, 4) then (3, 1, 1, 4) else
  if i = (1, 3, 1, 5) then (0, 3, 1, 6) else
  if i = (1, 3, 1, 6) then (3, 1, 1, 6) else
  if i = (1, 4, 0, 3) then (0, 0, 1, 6) else
  if i = (1, 4, 0, 4) then (0, 1, 1, 6) else
  if i = (1, 4, 0, 5) then (0, 4, 0, 6) else
  if i = (1, 4, 0, 6) then (1, 4, 1, 2) else
  if i = (1, 4, 1, 3) then (0, 2, 1, 6) else
  if i = (1, 4, 1, 4) then (0, 3, 1, 6) else
  if i = (1, 4, 1, 5) then (0, 4, 1, 6) else
  if i = (1, 4, 1, 6) then (3, 4, 0, 6) else
  if i = (3, 0, 0, 3) then (0, 0, 1, 4) else
  if i = (3, 0, 0, 4) then (0, 1, 1, 4) else
  if i = (3, 0, 0, 5) then (0, 0, 1, 6) else
  if i = (3, 0, 0, 6) then (0, 1, 1, 6) else
  if i = (3, 0, 1, 3) then (0, 2, 1, 4) else
  if i = (3, 0, 1, 4) then (0, 3, 1, 4) else
  if i = (3, 0, 1, 5) then (0, 2, 1, 6) else
  if i = (3, 0, 1, 6) then (0, 3, 1, 6) else
  if i = (3, 2, 0, 3) then (0, 2, 1, 4) else
  if i = (3, 2, 0, 4) then (0, 3, 1, 4) else
  if i = (3, 2, 0, 5) then (0, 2, 1, 6) else
  if i = (3, 2, 0, 6) then (0, 3, 1, 6) else
  if i = (3, 2, 1, 3) then (2, 2, 1, 4) else
  if i = (3, 2, 1, 4) then (2, 3, 1, 4) else
  if i = (3, 2, 1, 5) then (2, 2, 1, 6) else
  if i = (3, 2, 1, 6) then (2, 3, 1, 6) else
  i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem collision : ∀ i, value i ≤ 1 ∨ (replacement i ≠ i ∧
    ∀ u v, edgeMultiset (indexedFamily (replacement i)) (u,v) =
      edgeMultiset (indexedFamily i) (u,v)) := by decide +kernel

theorem L_n5_M_mat_le_one (α : Profile wheel) (hα : Identifiable wheel α) :
    L_n5 (entry α) ≤ 1 := by
  obtain ⟨i,rfl⟩ := indexedFamily_bijective.2 α
  have h : value i ≤ 1 := (collision i).resolve_right fun ⟨hne,he⟩ =>
    hne (indexedFamily_bijective.1 (hα _ (funext fun e => he e.1 e.2)))
  have eq : L_n5 (entry (indexedFamily i)) = (value i : ℝ) := by
    norm_num [L_n5,entry,Row.usesEdge,value,Int.cast_ite]
  rw [eq]
  exact_mod_cast h

theorem not_conjectureA_G_n5 : ¬ Hull wheel W_n5 := by
  classical
  rintro ⟨θ, ⟨hθ_nonneg, hθ_support, hθ_sum⟩, hP⟩
  have hlin : L_n5 (prob wheel W_n5) = ∑ σ, θ σ * L_n5 (entry σ) := by
    simp only [L_n5, hP, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hle : (∑ σ, θ σ * L_n5 (entry σ)) ≤ ∑ σ, θ σ := by
    apply Finset.sum_le_sum
    intro σ _
    by_cases hσ : Identifiable wheel σ
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (L_n5_M_mat_le_one σ hσ) (hθ_nonneg σ)
    · simp [hθ_support σ hσ]
  rw [← hlin, hθ_sum, L_n5_P_mat_G_n5] at hle
  norm_num at hle

theorem not_conjectureB_G_n5 : ¬ CenteredHull wheel W_n5 :=
  fun h => not_conjectureA_G_n5 ((conjectureA_iff_conjectureB treeSum_G_n5_pos).mpr h)

def separatorCoefficient (r : Vertex) (e : Vertex × Vertex) :=
  let atom := fun i a => if r = i ∧ e = a then (1 : ℝ) else 0
  atom 4 (0,2) - atom 1 (0,2) + atom 1 (3,4) - atom 0 (3,4) +
    atom 2 (1,2) - atom 0 (1,2) + atom 2 (3,0) - atom 0 (3,0)

private theorem incidenceFunctional_separator (X : Fin 5 → (Fin 5 × Fin 5) → ℝ) :
    incidenceFunctional separatorCoefficient X = L_n5 X := by
  simp only [incidenceFunctional, separatorCoefficient, L_n5, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp
  ring

/-- Extend the five-state separator to every complete loopless digraph of
order at least five. The returned rates are positive on every edge and give
a common counterexample to Conjectures A and B. -/
theorem not_conjectureB_completeGraph_all_ge_five (N : ℕ) (hN : 5 ≤ N) :
    ∃ W : Fin N → Fin N → ℝ, (∀ u v, completeDigraph N u v → 0 < W u v) ∧
      (∀ r, 0 < partition (completeDigraph N) W r) ∧
      ¬Hull (completeDigraph N) W ∧ ¬CenteredHull (completeDigraph N) W := by
  apply exists_not_conjectureB_completeGraph_of_witness (by decide) hN G_n5_loopless
    W_n5 W_n5_pos_on_edges treeSum_G_n5_pos separatorCoefficient 1
  · rw [incidenceFunctional_separator, L_n5_P_mat_G_n5]
    norm_num
  · simpa only [incidenceFunctional_separator] using L_n5_M_mat_le_one

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Five
