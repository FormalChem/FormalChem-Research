module

public import FormalChemResearch.ZZUnimodality.Analysis.Moments
public import FormalChemResearch.ZZUnimodality.Certificates.Signed
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis
open Polynomial

def atRank (P : ℕ[X]) (i : ℤ) : ℝ := if 0 ≤ i then P.coeff i.toNat else 0

theorem rank_nonneg (P : ℕ[X]) (i : ℤ) : 0 ≤ atRank P i := by
  unfold atRank; split <;> positivity

theorem rankCoeff_nat (P : ℕ[X]) (i : ℕ) : atRank P i = P.coeff i := by simp [atRank]

theorem rankCoeff_add (P Q : ℕ[X]) (i : ℤ) :
    atRank (P+Q) i = atRank P i + atRank Q i := by
  unfold atRank; split <;> simp

theorem rankCoeff_X_mul (P : ℕ[X]) (i : ℤ) :
    atRank (X*P) i = atRank P (i-1) := by
  cases i with
  | ofNat n => cases n <;> simp [atRank, coeff_X_mul]; omega
  | negSucc n => simp [atRank]

theorem rankCoeff_natCast_mul (m : ℕ) (P : ℕ[X]) (i : ℤ) :
    atRank (m*P) i = m * atRank P i := by
  change atRank (C m*P) i = _
  unfold atRank; split <;> simp

theorem rankCoeff_sum {α : Type*} (s : Finset α) (f : α → ℕ[X]) (i : ℤ) :
    atRank (∑ x ∈ s, f x) i = ∑ x ∈ s, atRank (f x) i := by
  classical
  simp only [atRank, finsetSum_coeff, Nat.cast_sum]
  split <;> simp

def RankInequality (P : ℕ[X]) : Prop := ∀ i j : ℤ, i ≤ j →
  atRank P (i-1)*atRank P (j+1) ≤ atRank P i * atRank P j

noncomputable def cliqueFactor (m : ℕ) : ℕ[X] := 1 + (m:ℕ[X])*(1+X)

theorem factor_update (m : ℕ) (P : ℕ[X]) (i : ℤ) :
    atRank (cliqueFactor m*P) i = (1+(m:ℝ))*atRank P i + m*atRank P (i-1) := by
  have eq : cliqueFactor m*P = ((1+m:ℕ):ℕ[X])*P + (m:ℕ[X])*(X*P) := by
    unfold cliqueFactor; push_cast; ring
  rw [eq,rankCoeff_add,rankCoeff_natCast_mul,rankCoeff_natCast_mul,rankCoeff_X_mul,Nat.cast_add,Nat.cast_one]

theorem linearFactor_logConcave {P : ℕ[X]} (h : RankInequality P) (m : ℕ) :
    RankInequality (cliqueFactor m*P) := by
  intro i j hij
  simp only [factor_update, add_sub_cancel_right]
  have e₁ := h i j hij
  have e₂ := h (i-1) (j-1) (by omega)
  have e₃ := h (i-1) j (by omega)
  simp only [sub_add_cancel] at e₂
  have e₄ : atRank P (i-1)*atRank P j ≤ atRank P i * atRank P (j-1) := by
    rcases hij.eq_or_lt with rfl|hlt
    · rw [mul_comm]
    · simpa only [sub_add_cancel] using h i (j-1) (by omega)
  have em : (0:ℝ) ≤ m := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left e₁ (sq_nonneg (1+(m:ℝ))),
    mul_le_mul_of_nonneg_left e₂ (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left (e₃.trans e₄) (mul_nonneg (by positivity : (0:ℝ) ≤ 1+m) em)]

theorem product_logConcave (ms : List ℕ) : RankInequality ((ms.map cliqueFactor).prod) := by
  induction ms with
  | nil =>
    intro i j hij
    simp only [List.map_nil, List.prod_nil]
    by_cases hi : i = 1
    · subst i
      have hj : 0 ≤ j+1 := by omega
      have hn : (j+1).toNat ≠ 0 := by omega
      simp [atRank, hj, coeff_one, hn]
    · have zero : atRank (1:ℕ[X]) (i-1) = 0 := by
        unfold atRank; split
        next h => simp [coeff_one]; omega
        next => rfl
      rw [zero,zero_mul]; exact mul_nonneg (rank_nonneg ..) (rank_nonneg ..)
  | cons m ms ih => exact linearFactor_logConcave ih m

/-- Last-coordinate coupling in cross-product form. A and B are the
unmarked and marked fibers, with respective multiplicities a and b. -/
theorem fiber_ratio_step {vp v vn a0 ap bm b0 a b : ℝ}
    (hv : 0 < v) (hn : 0 ≤ vn) (hp : 0 ≤ vp) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lc : vp*vn ≤ v*v)
    (ra : ap*v ≤ a0*vn) (rb : b0*vp ≤ bm*v)
    (order : a*b0 ≤ b*a0) :
    (ap+b0)*(a*v+b*vp) ≤ (a0+bm)*(a*vn+b*v) := by
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [mul_le_mul_of_nonneg_right ra (mul_nonneg ha hv.le),
    mul_le_mul_of_nonneg_right rb (mul_nonneg hb hv.le),
    mul_le_mul_of_nonneg_right ra (mul_nonneg hb hp),
    mul_le_mul_of_nonneg_right rb (mul_nonneg ha hn),
    mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr lc)]

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open Polynomial
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- Partial configurations on R, in the presence of previously selected vertices U. -/
noncomputable def conditioned (G : SimpleGraph V) (R U : Finset V) : ℕ[X] :=
  ∑ s ∈ R.powerset, if G.IsIndepSet (↑(U ∪ s) : Set V) then (1+X)^s.card else 0

theorem partialPoly_univ [Fintype V] (G : SimpleGraph V) :
    conditioned G Finset.univ ∅ = (FormalChemResearch.ZZ.independencePoly G).comp (X+1) := by
  classical
  simp [conditioned,FormalChemResearch.ZZ.independencePoly,FormalChemResearch.ZZ.independentSets,
    SimpleGraph.IsIndepSet, sum_comp, Finset.sum_filter, add_comm]
  apply Finset.sum_congr rfl; intro i _; split <;> simp

private theorem split_subsets (D R : Finset V) (h : Disjoint D R) (f : Finset V → ℕ[X]) :
    ∑ s ∈ (D ∪ R).powerset, f s = ∑ a ∈ D.powerset, ∑ b ∈ R.powerset, f (a ∪ b) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp
  | @insert v D hv ih =>
    have dis := Finset.disjoint_insert_left.mp h
    rw [Finset.insert_union, Finset.sum_powerset_insert (by simpa using And.intro hv dis.1),
      Finset.sum_powerset_insert hv, ih dis.2, ih dis.2]
    simp [Finset.insert_union]

private theorem clique_subset_sum (G : SimpleGraph V) (D : Finset V) (cl : G.IsClique ↑D)
    (T U : Finset V) :
    let f (a : Finset V) := if G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) then
        (1+X : ℕ[X])^(a.card+T.card) else 0
    ∑ a ∈ D.powerset, f a = f ∅ + ∑ x ∈ D, f {x} := by
  intro f
  let singles := D.image (fun x => ({x} : Finset V))
  have sub : insert ∅ singles ⊆ D.powerset := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      simpa using hx
  rw [← Finset.sum_subset sub]
  · rw [Finset.sum_insert (by simp [singles]), Finset.sum_image (by simp [Set.InjOn])]
  · intro a ha outside
    have ne : a ≠ ∅ := fun e => outside (e ▸ Finset.mem_insert_self ..)
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    have notone : a ≠ {x} := fun e => outside (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x, Finset.mem_powerset.mp ha hx, e.symm⟩))
    obtain ⟨y,hy,hyx⟩ : ∃ y ∈ a, y ≠ x := by
      by_contra! bad
      exact notone (Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (bad y hy))
        (Finset.singleton_subset_iff.mpr hx))
    have no : ¬ G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) := by
      intro ind
      exact ind (Finset.mem_union_right _ (Finset.mem_union_left _ hy))
        (Finset.mem_union_right _ (Finset.mem_union_left _ hx)) hyx
        (cl (Finset.mem_powerset.mp ha hy) (Finset.mem_powerset.mp ha hx) hyx)
    exact ite_eq_right no

theorem partialPoly_clique (G : SimpleGraph V) (D R U : Finset V) (cl : G.IsClique ↑D)
    (dis : Disjoint D R) :
    conditioned G (D ∪ R) U = conditioned G R U +
      (1+X) * ∑ v ∈ D, conditioned G R (insert v U) := by
  unfold conditioned
  rw [split_subsets _ _ dis, Finset.sum_comm]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := D) (t := R.powerset), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro T hT
  have subset := Finset.mem_powerset.mp hT
  calc
    _ = ∑ a ∈ D.powerset, if G.IsIndepSet (↑(U ∪ (a ∪ T)) : Set V) then
        (1+X : ℕ[X])^(a.card+T.card) else 0 := by
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.card_union_of_disjoint (dis.mono (Finset.mem_powerset.mp ha) subset)]
    _ = _ := by
      rw [clique_subset_sum G D cl T U]
      simp [Finset.insert_union, Finset.union_insert, pow_add, mul_ite]

theorem partialPoly_mono (G : SimpleGraph V) (R : Finset V) {S T : Finset V}
    (sub : S ⊆ T) (i : ℕ) : (conditioned G R T).coeff i ≤ (conditioned G R S).coeff i := by
  simp only [conditioned,finsetSum_coeff]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : G.IsIndepSet (↑(T ∪ a) : Set V)
  · have h' := h.mono (show (↑(S ∪ a) : Set V) ⊆ ↑(T ∪ a) from Finset.union_subset_union_left sub)
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]; simp

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open Polynomial
variable {V : Type*} [DecidableEq V]

inductive CliqueCover (G : SimpleGraph V) : List (Finset V) → Finset V → Prop
  | nil : CliqueCover G [] ∅
  | cons {ds R} (D : Finset V) (cl : G.IsClique ↑D) (dis : Disjoint D R)
      (tail : CliqueCover G ds R) : CliqueCover G (D::ds) (D ∪ R)

noncomputable def cliqueProduct (ds : List (Finset V)) :=
  ((ds.map Finset.card).map cliqueFactor).prod

private theorem partial_ratio {G : SimpleGraph V} {ds R} (cover : CliqueCover G ds R)
    (U : Finset V) (i : ℤ) :
    let v := atRank (cliqueProduct ds)
    let b := atRank (conditioned G R U)
    b i ≤ v i ∧ b (i+1)*v i ≤ b i*v (i+1) := by
  classical
  induction cover generalizing i U with
  | nil =>
    simp only [conditioned, Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty,
      Finset.card_empty,pow_zero,cliqueProduct,List.map_nil,List.prod_nil]
    split
    · exact ⟨le_rfl,by rw [mul_comm]⟩
    · simp [atRank]; split <;> simp
  | @cons ds R D cl dis _ ih =>
    let v := atRank (cliqueProduct ds)
    let f := atRank (conditioned G R U)
    let Q := ∑ x ∈ D, conditioned G R (insert x U)
    let g := atRank Q
    let m : ℝ := D.card
    have gsum j : g j = ∑ x ∈ D, atRank (conditioned G R (insert x U)) j := rankCoeff_sum ..
    have vpos j : 0 ≤ v j := rank_nonneg ..
    have gpos j : 0 ≤ g j := rank_nonneg ..
    have mpos : 0 ≤ m := by dsimp [m]; positivity
    have fj j : f j ≤ v j := (ih U j).1
    have gj j : g j ≤ m*f j := by
      rw [gsum]
      calc
        _ ≤ ∑ _x ∈ D, f j := by
          apply Finset.sum_le_sum; intro x _
          unfold atRank; dsimp only [f,atRank]; split
          · exact_mod_cast partialPoly_mono G R (Finset.subset_insert x U) j.toNat
          · rfl
        _ = _ := by simp [m]
    have gd j : g j ≤ m*v j := (gj j).trans (mul_le_mul_of_nonneg_left (fj j) mpos)
    have fr j : f (j+1)*v j ≤ f j*v (j+1) := (ih U j).2
    have gr j : g (j+1)*v j ≤ g j*v (j+1) := by
      simp only [gsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => (ih (insert x U) j).2
    have nu j : atRank (conditioned G (D ∪ R) U) j = f j+g j+g (j-1) := by
      rw [partialPoly_clique G D R U cl dis]
      change atRank (conditioned G R U+(1+X)*Q) j = _
      rw [add_mul,one_mul,rankCoeff_add,rankCoeff_add,rankCoeff_X_mul,← add_assoc]
    have de j : atRank (cliqueProduct (D::ds)) j = (1+m)*v j+m*v (j-1) :=
      factor_update D.card (cliqueProduct ds) j
    simp only [nu,de,add_sub_cancel_right]
    constructor
    · linarith only [fj i, gd i, gd (i-1)]
    · have lc := product_logConcave (ds.map Finset.card) i i le_rfl
      change v (i-1)*v (i+1) ≤ v i*v i at lc
      have prev : g i*v (i-1) ≤ g (i-1)*v i := by simpa only [sub_add_cancel] using gr (i-1)
      rcases (vpos i).eq_or_lt with h|h
      · have ze : v i = 0 := h.symm
        have gz : g i = 0 := le_antisymm (by simpa [ze] using gd i) (gpos i)
        have fz : f i = 0 := le_antisymm (by simpa [ze] using fj i) (rank_nonneg ..)
        rw [ze,mul_zero] at lc
        rcases eq_zero_or_eq_zero_of_mul_eq_zero (le_antisymm lc (mul_nonneg (vpos _) (vpos _))) with z|z
        · simp only [ze,gz,fz,z,mul_zero,add_zero,zero_add]
          exact mul_nonneg (gpos _) (mul_nonneg (by positivity) (vpos _))
        · have gp : g (i+1) = 0 := le_antisymm (by simpa [z] using gd (i+1)) (gpos _)
          have fp : f (i+1) = 0 := le_antisymm (by simpa [z] using fj (i+1)) (rank_nonneg ..)
          simp [ze,gz,fp,gp,z]
      · apply fiber_ratio_step h (vpos _) (vpos _) (by positivity) mpos lc _ prev
        · linarith only [gj i]
        · linarith only [fr i,gr i]

theorem clique_partition_rank_ratio [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliqueCover G ds Finset.univ) (k : ℕ) :
    let b := ((FormalChemResearch.ZZ.independencePoly G).comp (X+1)).coeff
    let v := (cliqueProduct ds).coeff
    b k ≤ v k ∧ b (k+1)*v k ≤ b k*v (k+1) := by
  have h := partial_ratio cover ∅ (k:ℤ)
  rw [partialPoly_univ] at h
  simpa only [← Nat.cast_one (R := ℤ), ← Nat.cast_add,rankCoeff_nat,← Nat.cast_mul,
    Nat.cast_le] using h

theorem clique_partition_mode_tail [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliqueCover G ds Finset.univ) (h : ℕ)
    (mode : ∀ j, (cliqueProduct ds).coeff j ≤ (cliqueProduct ds).coeff h)
    (k : ℕ) (hk : h ≤ k) :
    let b := ((FormalChemResearch.ZZ.independencePoly G).comp (X+1)).coeff
    b (k+1) ≤ b k := by
  let v := (cliqueProduct ds).coeff
  let b := ((FormalChemResearch.ZZ.independencePoly G).comp (X+1)).coeff
  change b (k+1) ≤ b k
  have rel := clique_partition_rank_ratio G cover k
  have next := (clique_partition_rank_ratio G cover (k+1)).1
  change b (k+1) ≤ v (k+1) at next
  change _ ∧ b (k+1)*v k ≤ b k*v (k+1) at rel
  by_cases he : h=k
  · subst k
    by_cases z : v h = 0
    · have := mode (h+1); change v (h+1) ≤ v h at this; omega
    · exact Nat.le_of_mul_le_mul_right (rel.2.trans (Nat.mul_le_mul_left _ (mode _))) (by omega)
  have lc := product_logConcave (ds.map Finset.card) ((h:ℤ)+1) k (by omega)
  rw [add_sub_cancel_right] at lc
  change atRank (cliqueProduct ds) _ * _ ≤ _ * _ at lc
  simp only [← Nat.cast_one (R := ℤ), ← Nat.cast_add, rankCoeff_nat, ← Nat.cast_mul, Nat.cast_le] at lc
  change v h*v (k+1) ≤ v (h+1)*v k at lc
  have htop := mode (h+1)
  change v (h+1) ≤ v h at htop
  by_cases hz : v h = 0
  · have := mode (k+1); change v (k+1) ≤ v h at this; omega
  have tail := Nat.le_of_mul_le_mul_left (lc.trans (Nat.mul_le_mul_right _ htop)) (by omega)
  by_cases zk : v k = 0
  · omega
  exact Nat.le_of_mul_le_mul_right (rel.2.trans (Nat.mul_le_mul_left _ tail)) (by omega)

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
noncomputable section
open Finset

open FormalChemResearch.ZZ.Enclosure
def price {V : Type*} (ds : List (Finset V)) := (ds.map (fun d => cliqueCost d.card)).sum

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem part_subset {G : SimpleGraph V} {R ds} (p : CliqueCover G ds R)
    {C : Finset V} (hc : C ∈ ds) : C ⊆ R := by
  induction p with
  | nil => contradiction
  | cons D _ _ _ ih =>
    rcases List.mem_cons.mp hc with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem price_finset {G : SimpleGraph V} {R ds} (p : CliqueCover G ds R) :
    price ds = ∑ C ∈ ds.toFinset, cliqueCost C.card := by
  induction p with
  | nil => simp [price]
  | @cons ds R D _ dis tail ih =>
    simp only [price,List.map_cons,List.sum_cons,List.toFinset_cons] at ih ⊢
    by_cases h : D ∈ ds
    · have ee : D = ∅ := dis.eq_bot_of_le (part_subset tail h)
      simp [ee,cliqueCost] at h ⊢
      simpa [price,cliqueCost,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)] using ih
    · simp [h,ih]

theorem clique_partition_exists (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliqueCover G ds R := by
  induction R using Finset.induction_on with
  | empty => exact ⟨[],.nil⟩
  | @insert x R hx ih =>
    obtain ⟨ds,h⟩ := ih
    have cl : G.IsClique ↑({x} : Finset V) := by simp
    exact ⟨{x}::ds,by simpa using CliqueCover.cons {x} cl (by simpa using hx : Disjoint {x} R) h⟩

theorem cheapest_partition [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliqueCover G ds R ∧ ∀ es, CliqueCover G es R → price ds ≤ price es := by
  classical
  let families := (univ : Finset (Finset (Finset V))).filter (fun f =>
    ∃ ds, CliqueCover G ds R ∧ ds.toFinset = f)
  have mem (ds) (h : CliqueCover G ds R) : ds.toFinset ∈ families := by
    exact mem_filter.mpr ⟨mem_univ _,ds,h,rfl⟩
  obtain ⟨ds,h⟩ := clique_partition_exists G R
  obtain ⟨f,hf,hmin⟩ := families.exists_min_image (fun f => ∑ C ∈ f, cliqueCost C.card) ⟨_,mem ds h⟩
  obtain ⟨xs,hx,rfl⟩ := (mem_filter.mp hf).2
  exact ⟨xs,hx,fun es he => by rw [price_finset hx,price_finset he]; exact hmin _ (mem es he)⟩

def leastPrice [Fintype V] (G : SimpleGraph V) (R : Finset V) :=
  price (cheapest_partition G R).choose

theorem minCost_attained [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliqueCover G ds R ∧ price ds = leastPrice G R :=
  ⟨_,(cheapest_partition G R).choose_spec.1,rfl⟩

theorem minCost_le [Fintype V] {G : SimpleGraph V} {R ds}
    (p : CliqueCover G ds R) : leastPrice G R ≤ price ds :=
  (cheapest_partition G R).choose_spec.2 _ p

private theorem append_partition {G : SimpleGraph V} {R S ds es}
    (p : CliqueCover G ds R) (q : CliqueCover G es S) (d : Disjoint R S) :
    CliqueCover G (ds++es) (R∪S) := by
  induction p with
  | nil => simpa using q
  | cons C cl dis _ ih =>
    rw [union_assoc]
    exact .cons _ cl (Finset.disjoint_union_right.mpr ⟨dis,(Finset.disjoint_union_left.mp d).1⟩)
      (ih (Finset.disjoint_union_left.mp d).2)

theorem minCost_union_le [Fintype V] (G : SimpleGraph V) {R S : Finset V}
    (d : Disjoint R S) : leastPrice G (R∪S) ≤ leastPrice G R+leastPrice G S := by
  obtain ⟨ds,h,eq⟩ := minCost_attained G R
  obtain ⟨es,k,ee⟩ := minCost_attained G S
  simpa [← eq,← ee,price] using minCost_le (append_partition h k d)

theorem minCost_clique_le [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (cl : G.IsClique ↑D) : leastPrice G D ≤ cliqueCost D.card := by
  have part : CliqueCover G [D] D := by
    simpa using CliqueCover.cons D cl (Finset.disjoint_empty_right D) (.nil (G := G))
  simpa [price] using minCost_le part

theorem minCost_map_le [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : V ↪ W) (edge : ∀ {x y}, G.Adj x y → K.Adj (e x) (e y)) (R : Finset V) :
    leastPrice K (R.map e) ≤ leastPrice G R := by
  obtain ⟨ds,h,eq⟩ := minCost_attained G R
  have mapPart : CliqueCover K (ds.map (Finset.map e)) (R.map e) := by
    clear eq
    induction h with
    | nil => simpa using (CliqueCover.nil (G := K))
    | cons D cl dis _ ih =>
      rw [Finset.map_union]
      refine .cons _ ?_ ((Finset.disjoint_map e).mpr dis) ih
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      exact edge (cl hu hv (fun h => ne (congrArg e h)))
  simpa [← eq,price,List.map_map,Function.comp_def] using minCost_le mapPart

theorem minCost_map [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : V ↪ W) (edge : ∀ x y, K.Adj (e x) (e y) ↔ G.Adj x y) (R : Finset V) :
    leastPrice K (R.map e) = leastPrice G R := by
  apply le_antisymm (minCost_map_le e (fun h => (edge ..).mpr h) R)
  classical
  let pre (T : Finset W) := univ.filter (fun x => e x ∈ T)
  have split {T : Finset W} {ds} (p : CliqueCover K ds T) (sub : T ⊆ univ.map e) :
      ∃ es, CliqueCover G es (pre T) ∧ price es = price ds := by
    induction p with
    | nil => exact ⟨[], by simpa [pre] using (CliqueCover.nil (G := G)),rfl⟩
    | @cons ds T D cl dis tail ih =>
      obtain ⟨es,he,eq⟩ := ih ((subset_union_right).trans sub)
      have c : G.IsClique ↑(pre D) := by
        intro a ha b hb ne
        exact (edge ..).mp (cl (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => ne (e.injective h)))
      have di : Disjoint (pre D) (pre T) := Finset.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp dis (mem_filter.mp hx).2 (mem_filter.mp hy).2
      have card : (pre D).map e = D := by
        ext w; constructor
        · intro hw; obtain ⟨x,h,rfl⟩ := mem_map.mp hw; exact (mem_filter.mp h).2
        · intro hw; obtain ⟨x,_,rfl⟩ := mem_map.mp (sub (mem_union_left _ hw))
          exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
      have cp : (pre D).card = D.card := by simpa only [card_map] using congrArg Finset.card card
      exact ⟨pre D::es,by simpa [pre,Finset.filter_or] using CliqueCover.cons (pre D) c di he,
        by simpa [price,cp] using congrArg (cliqueCost D.card + ·) eq⟩
  obtain ⟨ds,part,eq⟩ := minCost_attained K (R.map e)
  obtain ⟨es,pp,ee⟩ := split part (map_subset_map.mpr (subset_univ _))
  have rr : pre (R.map e) = R := by ext; simp [pre]
  rw [rr] at pp
  exact (minCost_le pp).trans_eq (ee.trans eq)

theorem minCost_separated [Fintype V] (G : SimpleGraph V) {R S : Finset V}
    (d : Disjoint R S) (no : ∀ x ∈ R, ∀ y ∈ S, ¬G.Adj x y) :
    leastPrice G (R∪S) = leastPrice G R+leastPrice G S := by
  apply le_antisymm (minCost_union_le G d)
  have split {ds T} (p : CliqueCover G ds T) :
      leastPrice G (T∩R)+leastPrice G (T∩S) ≤ price ds := by
    induction p with
    | nil =>
      have z : leastPrice G ∅ ≤ 0 := minCost_le (CliqueCover.nil (G := G))
      simpa [price] using add_le_add z z
    | @cons ds T D cl dis tail ih =>
      have bound (B : Finset V) :
          leastPrice G ((D∪T)∩B) ≤ cliqueCost (D∩B).card+leastPrice G (T∩B) := by
        rw [union_inter_distrib_right]
        exact (minCost_union_le G (dis.mono inter_subset_left inter_subset_left)).trans
          (add_le_add_left (minCost_clique_le (D := D∩B) (cl.subset (by exact inter_subset_left))) _)
      have empty : D∩R = ∅ ∨ D∩S = ∅ := by
        by_contra! bad
        obtain ⟨x,hx⟩ := bad.1
        obtain ⟨y,hy⟩ := bad.2
        obtain ⟨xd,xr⟩ := mem_inter.mp hx
        obtain ⟨yd,ys⟩ := mem_inter.mp hy
        exact no x xr y ys (cl xd yd (fun e => Finset.disjoint_left.mp d xr (e ▸ ys)))
      have wmono {i j : ℕ} (h : i ≤ j) : cliqueCost i ≤ cliqueCost j := by
        unfold cliqueCost; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have co : (i:ℝ) ≤ j := by exact_mod_cast h
        linarith
      have cost : cliqueCost (D∩R).card+cliqueCost (D∩S).card ≤ cliqueCost D.card := by
        rcases empty with h|h <;> rw [h] <;> simpa [cliqueCost] using
          (wmono (card_le_card (inter_subset_left (s₂ := _))) )
      change _ ≤ cliqueCost D.card+price ds
      linarith only [bound R,bound S,ih,cost]
  obtain ⟨ds,p,eq⟩ := minCost_attained G (R∪S)
  simpa [eq] using split p

end
end FormalChemResearch.ZZ.Analysis
