module

public import FormalChemResearch.ZZUnimodality.Analysis.Cliques
public import FormalChemResearch.ZZUnimodality.Blocks.Identity

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis
open FormalChemResearch.ZZ.Enclosure
open Polynomial FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ.Tilt
noncomputable section

def allSets (s : Shape) := (s.transfer X).1+(s.transfer X).2
def unexposed (s : Shape) := (s.transfer X).1
def occupation (t : ℝ) (s : Shape) := 1-partition t (unexposed s)/partition t (allSets s)
def meanGain (t : ℝ) (s : Shape) := expectation t (allSets s)-expectation t (unexposed s)

theorem total_graph (s : Shape) : allSets s = FormalChemResearch.ZZ.independencePoly s.graph := by
  simpa [allSets] using (s.graph_profile X).2.symm.trans (avoiding_comp _ _)

theorem exposed_positive (s : Shape) {t : ℝ} (ht : 0 < t) :
    0 < partition t (unexposed s) ∧ 0 < partition t (allSets s) := by
  have nn (P : ℕ[X]) : 0 ≤ partition t P := by
    rw [partition_sum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg ht.le _)
  have vu : 0 < partition t (unexposed s) := by
    induction s with
    | leaf => simp [unexposed, Shape.transfer]
    | angular s ih =>
      change 0 < partition t ((s.transfer X).1+(s.transfer X).2)
      rw [map_add]; exact add_pos_of_pos_of_nonneg ih (nn _)
    | straight s ih => exact ih
    | fork s r ih jh =>
      change 0 < partition t (((s.transfer X).1+(s.transfer X).2)*((r.transfer X).1+(r.transfer X).2))
      rw [map_mul,map_add,map_add]
      exact mul_pos (add_pos_of_pos_of_nonneg ih (nn _)) (add_pos_of_pos_of_nonneg jh (nn _))
  exact ⟨vu, by unfold allSets; rw [map_add]; exact add_pos_of_pos_of_nonneg vu (nn _)⟩

theorem straight_polynomials (s : Shape) (L : ℕ) :
    unexposed (Shape.straight^[L] s) = unexposed s ∧
    allSets (Shape.straight^[L] s) = allSets s + (L:ℕ[X])*X*unexposed s := by
  simp only [allSets,unexposed,Shape.straight_iterate, add_assoc,and_self]

private theorem step_raw (P U : ℕ[X]) (L : ℕ) (t : ℝ) :
    let N := P+(L:ℕ[X])*X*U
    let l := (L:ℝ)*t
    partition t N = partition t P + l*partition t U ∧
    first t N = first t P+l*(first t U+partition t U) ∧
    rawSecond t N = rawSecond t P+l*(rawSecond t U+2*first t U+partition t U) := by
  dsimp only
  simp [first,rawSecond,derivative_mul,partition]
  constructor <;> ring

private theorem step_mix (P U : ℕ[X]) (L : ℕ) {t : ℝ} (ht : 0 < t)
    (hP : 0 < partition t P) (hU : 0 < partition t U) :
    let N := P+(L:ℕ[X])*X*U
    let u := L*t*partition t U/partition t N
    expectation t N = (1-u)*expectation t P+u*(1+expectation t U) ∧
    dispersion t N = (1-u)*dispersion t P+u*dispersion t U+u*(1-u)*(1+expectation t U-expectation t P)^2 := by
  obtain ⟨z,one,two⟩ := step_raw P U L t
  dsimp only
  have hn : 0 < partition t P+L*t*partition t U := add_pos_of_pos_of_nonneg hP (by positivity)
  simp only [dispersion,expectation,z,one,two]
  constructor <;> field_simp [hP.ne',hU.ne',hn.ne'] <;> ring

theorem straight_state (s : Shape) (L : ℕ) {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let n := Shape.straight^[L] s
    let p := occupation t s
    let χ := meanGain t s
    let u := L*t*(1-p)/(1+L*t*(1-p))
    occupation t n = p+(1-p)*u ∧ meanGain t n = χ+(1-χ)*u ∧
    expectation t (allSets n) = expectation t (allSets s)+u*(1-χ) ∧
    dispersion t (allSets n) = (1-u)*dispersion t (allSets s)+u*dispersion t (unexposed s)+u*(1-u)*(1-χ)^2 ∧
    margin t A (unexposed n) = margin t A (unexposed s) ∧
    margin t A (allSets n) = (1-u)*margin t A (allSets s)+u*(A+margin t A (unexposed s))-u*(1-u)*(1-χ)^2 := by
  obtain ⟨vpos,tpos⟩ := exposed_positive s ht
  obtain ⟨same,upd⟩ := straight_polynomials s L
  let N := allSets s+(L:ℕ[X])*X*unexposed s
  let u := L*t*partition t (unexposed s)/partition t N
  obtain ⟨mix,var⟩ := step_mix (allSets s) (unexposed s) L ht tpos vpos
  have z := (step_raw (allSets s) (unexposed s) L t).1
  have denom : 0 < partition t (allSets s) + L*t*partition t (unexposed s) := add_pos_of_pos_of_nonneg tpos (by positivity)
  have ueq : L*t*(1-occupation t s)/(1+L*t*(1-occupation t s)) = u := by
    unfold occupation u N
    rw [sub_sub_cancel,z]
    field_simp [tpos.ne',denom.ne']
  have ratio : 1-partition t (unexposed s)/partition t N = occupation t s+(1-occupation t s)*u := by
    unfold u N occupation
    rw [z]; field_simp [tpos.ne',denom.ne']; ring
  dsimp only
  rw [ueq]
  unfold occupation meanGain margin
  rw [same,upd]
  change expectation t N = (1-u)*expectation t (allSets s)+u*(1+expectation t (unexposed s)) at mix
  change dispersion t N = (1-u)*_+u*_+u*(1-u)*_ at var
  rw [show allSets s+(L:ℕ[X])*X*unexposed s = N from rfl]
  refine ⟨ratio,?_,?_,?_,rfl,?_⟩
  · linear_combination mix
  · linear_combination mix
  · rw [var]; ring
  · rw [mix,var]; ring

def AngularProfile (s : Shape) (cs : List Shape) : Prop :=
  unexposed s = (cs.map allSets).prod ∧ allSets s = (cs.map allSets).prod+X*(cs.map unexposed).prod

theorem angular_profiles :
    AngularProfile .leaf [] ∧ (∀ s, AngularProfile (.angular s) [s]) ∧
    ∀ s r, AngularProfile (.fork s r) [s,r] := by
  simp [AngularProfile,allSets,unexposed,Shape.transfer]

private theorem prod_moments (cs : List Shape) (f : Shape → ℕ[X]) (t : ℝ)
    (positive : ∀ s, 0 < partition t (f s)) :
    let p := (cs.map f).prod
    0 < partition t p ∧ expectation t p = (cs.map (fun s => expectation t (f s))).sum ∧
      dispersion t p = (cs.map (fun s => dispersion t (f s))).sum := by
  induction cs with
  | nil => simp [expectation,first,dispersion,rawSecond]
  | cons s cs ih => exact ⟨by simpa using mul_pos (positive s) ih.1, by
      simpa [ih.2.1] using mean_mul (positive s).ne' ih.1.ne', by
      simpa [ih.2.2] using variance_mul (positive s).ne' ih.1.ne'⟩

theorem angular_state (s : Shape) (cs : List Shape) (node : AngularProfile s cs)
    {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let odds := t*(cs.map (fun c => 1-occupation t c)).prod
    let p := odds/(1+odds)
    let δ := 1-(cs.map (meanGain t)).sum
    let H := (cs.map (fun c => margin t A (allSets c))).sum
    let J := (cs.map (fun c => margin t A (unexposed c))).sum
    occupation t s = p ∧ meanGain t s = p*δ ∧
      expectation t (allSets s) = (cs.map (fun c => expectation t (allSets c))).sum + p*δ ∧
      dispersion t (allSets s) = (1-p)*(cs.map (fun c => dispersion t (allSets c))).sum +
        p*(cs.map (fun c => dispersion t (unexposed c))).sum + p*(1-p)*δ^2 ∧
      margin t A (unexposed s) = H ∧ margin t A (allSets s) = (1-p)*H+p*(A+J)-p*(1-p)*δ^2 := by
  let P := (cs.map allSets).prod
  let U := (cs.map unexposed).prod
  obtain ⟨hP,mP,vP⟩ := prod_moments cs allSets t (fun c => (exposed_positive c ht).2)
  obtain ⟨hU,mU,vU⟩ := prod_moments cs unexposed t (fun c => (exposed_positive c ht).1)
  have divide : (cs.map (fun c => 1-occupation t c)).prod = partition t U/partition t P := by
    dsimp [P,U,occupation]
    simp only [sub_sub_cancel]
    generalize cs = ys
    induction ys with
    | nil => simp
    | cons c ys ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,ih]; rw [div_mul_div_comm]
  have sumχ : (cs.map (meanGain t)).sum = expectation t P-expectation t U := by
    rw [mP,mU]; generalize cs = ys; induction ys with
    | nil => simp
    | cons c cs ih => simp [meanGain] at ih ⊢; linarith
  have sumR (f : Shape → ℕ[X]) :
      (cs.map (fun c => margin t A (f c))).sum =
      A*(cs.map (fun c => expectation t (f c))).sum-(cs.map (fun c => dispersion t (f c))).sum := by
    generalize cs = ys
    induction ys with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; unfold margin; ring
  have zn : partition t (allSets s) = partition t P+t*partition t U := by rw [node.2,map_add,map_mul]; simp [partition,P,U]
  have den : 0 < partition t P+t*partition t U := add_pos hP (mul_pos ht hU)
  let p := t*partition t U/partition t (allSets s)
  have pe : t*(cs.map (fun c => 1-occupation t c)).prod/
      (1+t*(cs.map (fun c => 1-occupation t c)).prod) = p := by
    unfold p; rw [divide,zn]
    have zp : partition t P ≠ 0 := hP.ne'
    rw [← mul_div_assoc, one_add_div zp, div_div_div_cancel_right₀ zp]
  have occ : occupation t s = p := by
    unfold occupation p; rw [zn,node.1]; change 1-partition t P/_=_; field_simp [den.ne']; ring
  have N : P+X*U = allSets s := node.2.symm
  obtain ⟨mix,var⟩ := step_mix P U 1 ht hP hU
  simp only [Nat.cast_one,one_mul,N] at mix var
  change expectation t (allSets s) = (1-p)*expectation t P+p*(1+expectation t U) at mix
  change dispersion t (allSets s) = (1-p)*_+p*_+p*(1-p)*_ at var
  dsimp only
  rw [pe,sumχ,sumR,sumR,← mP,← mU,← vP,← vU]
  unfold meanGain margin; rw [node.1]
  refine ⟨occ,?_,?_,?_,rfl,?_⟩
  · linear_combination mix
  · linear_combination mix
  · rw [var]; ring
  · rw [mix,var]; ring


end
end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open FormalChemResearch.ZZ.Enclosure
open FormalChemResearch.ZZ.Blocks Finset Function
open scoped Classical SimpleGraph
noncomputable section
local instance (priority := 2000) {α : Type*} : DecidableEq (Option α) := Classical.decEq _
local instance (priority := 2000) {α β : Type*} : DecidableEq (Sum α β) := Classical.decEq _

def treeCost (s : Shape) := leastPrice s.graph univ
def cutCost (s : Shape) := leastPrice s.graph (univ \ s.boundary)
def extendBy (s : Shape) : ℕ → Shape
  | 0 => s
  | n+1 => .straight (extendBy s n)

theorem grow_eq_iterate (s : Shape) (n : ℕ) : extendBy s n = Shape.straight^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extendBy,Function.iterate_succ_apply',ih]

private def liftNode (s : Shape) : (n : ℕ) → s.Node ↪ (extendBy s n).Node
  | 0 => Embedding.refl _
  | n+1 => (liftNode s n).trans Embedding.some

private def fresh (s : Shape) : (n : ℕ) → Finset (extendBy s n).Node
  | 0 => ∅
  | n+1 => insertNone (fresh s n)

private theorem insertNone_union_image {V W : Type*} (A : Finset W) (C : Finset V) (e : V ↪ W) :
    insertNone (A ∪ C.map e) = insertNone A ∪ C.map (e.trans Embedding.some) := by
  ext (_|x) <;> simp [Finset.mem_map]

private theorem grow_sets (s : Shape) (L : ℕ) :
    let e := liftNode s L
    let f := fresh s L
    let n := extendBy s L
    (∀ x y, n.graph.Adj (e x) (e y) ↔ s.graph.Adj x y) ∧
    f.card = L ∧ Disjoint f (univ.map e) ∧
    n.boundary = f ∪ s.boundary.map e ∧ (univ : Finset n.Node) = f ∪ univ.map e := by
  induction L with
  | zero =>
    refine ⟨fun _ _ => Iff.rfl,rfl,Finset.disjoint_empty_left _,?_,?_⟩
    · change s.boundary = ∅ ∪ s.boundary.map (Embedding.refl _)
      rw [map_refl,empty_union]
    · change (univ : Finset s.Node) = ∅ ∪ univ.map (Embedding.refl _)
      rw [map_refl,empty_union]
  | succ L ih =>
    dsimp only at ih ⊢
    obtain ⟨edge,card,dis,ex,all⟩ := ih
    refine ⟨edge,(card_insertNone _).trans (congrArg (·+1) card),?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hm
      obtain ⟨v,_,rfl⟩ := mem_map.mp hm
      exact disjoint_left.mp dis (some_mem_insertNone.mp hx) (mem_map_of_mem _ (mem_univ v))
    · change insertNone (extendBy s L).boundary =
        insertNone (fresh s L) ∪ s.boundary.map ((liftNode s L).trans Embedding.some)
      rw [ex,insertNone_union_image]
    · change (univ : Finset (Option (extendBy s L).Node)) =
        insertNone (fresh s L) ∪ univ.map ((liftNode s L).trans Embedding.some)
      rw [← insertNone_union_image,← all]
      ext (_|x) <;> simp

theorem grow_costs (s : Shape) (L : ℕ) :
    (extendBy s L).boundary.card = s.boundary.card+L ∧ cutCost (extendBy s L) = cutCost s ∧
    treeCost (extendBy s L) ≤ cliqueCost (s.boundary.card+L)+cutCost s ∧
    treeCost (extendBy s L) ≤ cliqueCost L+treeCost s := by
  obtain ⟨edge,card,dis,ex,all⟩ := grow_sets s L
  let e := liftNode s L
  let n := extendBy s L
  have out : (univ \ n.boundary) = (univ \ s.boundary).map e := by
    ext x
    rw [all,ex,Finset.map_sdiff]
    simp only [mem_sdiff,mem_union]
    constructor
    · tauto
    · rintro ⟨h₁,h₂⟩
      exact ⟨Or.inr h₁,fun h => h.elim (fun hf => disjoint_left.mp dis hf h₁) h₂⟩
  have ca : n.boundary.card = s.boundary.card+L := by
    rw [ex,card_union_of_disjoint (dis.mono_right (map_subset_map.mpr (subset_univ _))),card_map,card]
    exact Nat.add_comm ..
  have away : cutCost n = cutCost s := by
    unfold cutCost; rw [out]; exact minCost_map _ edge _
  refine ⟨ca,away,?_,?_⟩
  · have d : Disjoint n.boundary (univ \ n.boundary) := disjoint_sdiff
    have u : n.boundary ∪ (univ \ n.boundary) = univ := by ext; simp
    have bound := (minCost_union_le n.graph d).trans (add_le_add_left (minCost_clique_le n.boundary_clique) _)
    rw [u,ca] at bound
    exact bound.trans_eq (congrArg (_+·) away)
  · have cl := n.boundary_clique.subset (show (↑(fresh s L):Set n.Node) ⊆ n.boundary from ex ▸ subset_union_left)
    have bound := (minCost_union_le n.graph dis).trans (add_le_add (minCost_clique_le cl)
      (minCost_map_le e (fun h => (edge ..).mpr h) univ))
    rw [← all,card] at bound
    exact bound

private theorem option_away {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    leastPrice (extendRoot G D) (univ \ {none}) = leastPrice G univ := by
  have eq : (univ \ {none} : Finset (Option V)) = univ.map Embedding.some := by ext (_|x) <;> simp
  rw [eq]
  exact minCost_map _ (fun _ _ => Iff.rfl) _

private theorem option_merge {V : Type*} [Fintype V] (G : SimpleGraph V) {D C : Finset V}
    (cl : G.IsClique ↑C) (sub : C ⊆ D) :
    leastPrice (extendRoot G D) univ ≤ cliqueCost (C.card+1)+leastPrice G (univ \ C) := by
  let rest := (univ \ C).map Embedding.some
  have cc : (extendRoot G D).IsClique ↑(insertNone C) := by
    rintro (_|x) hx (_|y) hy ne
    · exact (ne rfl).elim
    · exact sub (some_mem_insertNone.mp hy)
    · exact sub (some_mem_insertNone.mp hx)
    · exact cl (some_mem_insertNone.mp hx) (some_mem_insertNone.mp hy) (fun e => ne (congrArg some e))
  have dis : Disjoint (insertNone C) rest := by
    apply disjoint_left.mpr; rintro (_|x) hx hr <;> simp_all [rest]
  have all : insertNone C ∪ rest = univ := by ext (_|x) <;> simp [rest]; tauto
  have bound := (minCost_union_le (extendRoot G D) dis).trans (add_le_add (minCost_clique_le cc)
    (minCost_map_le (G := G) Embedding.some (fun h => h) (univ \ C)))
  simpa only [all,card_insertNone] using bound

private theorem sum_cost {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (K : SimpleGraph W) (A : Finset V) (B : Finset W) :
    leastPrice (G ⊕g K) (A.disjSum B) = leastPrice G A + leastPrice K B := by
  have split : A.disjSum B = A.map Embedding.inl ∪ B.map Embedding.inr := by ext (_|_) <;> simp
  rw [split,minCost_separated _ (disjoint_map_inl_map_inr ..)]
  · congr 1
    · exact minCost_map _ (fun _ _ => by simp) _
    · exact minCost_map _ (fun _ _ => by simp) _
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    simp

theorem leaf_away_cost : cutCost .leaf = 0 := by
  have zero : leastPrice Shape.leaf.graph ∅ = 0 := by
    obtain ⟨ds,h,eq⟩ := minCost_attained Shape.leaf.graph ∅
    rw [← eq,price_finset h]
    apply Finset.sum_eq_zero; intro C hc
    have em : C = ∅ := Finset.subset_empty.mp (part_subset h (List.mem_toFinset.mp hc))
    simp [em,cliqueCost]
  apply Eq.trans _ zero
  unfold cutCost
  congr 1
  ext ⟨⟩; simp [Shape.boundary]

theorem unary_costs (s : Shape) :
    cutCost (.angular s) = treeCost s ∧
    treeCost (.angular s) ≤ cliqueCost (s.boundary.card+1)+cutCost s :=
  ⟨option_away s.graph s.boundary,option_merge s.graph s.boundary_clique Subset.rfl⟩

theorem binary_costs (s r : Shape) :
    cutCost (.fork s r) = treeCost s+treeCost r ∧
    treeCost (.fork s r) ≤ cliqueCost (s.boundary.card+1)+cutCost s+treeCost r ∧
    treeCost (.fork s r) ≤ cliqueCost (r.boundary.card+1)+treeCost s+cutCost r := by
  let G := s.graph ⊕g r.graph
  let D := s.boundary.disjSum r.boundary
  have all : (univ:Finset (s.Node ⊕ r.Node)) = univ.disjSum univ := by ext (_|_) <;> simp
  refine ⟨(option_away G D).trans (all ▸ sum_cost s.graph r.graph univ univ),?_,?_⟩
  · let C := s.boundary.map (Embedding.inl : s.Node ↪ s.Node ⊕ r.Node)
    have cl : G.IsClique ↑C := by
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact (show G.Adj (.inl u) (.inl v) from by simpa [G] using s.boundary_clique hu hv (fun e => ne (congrArg Sum.inl e)))
    have sub : C ⊆ D := by intro x hx; obtain ⟨u,hu,rfl⟩ := mem_map.mp hx; exact inl_mem_disjSum.mpr hu
    have comp : univ \ C = (univ \ s.boundary).disjSum univ := by ext (_|_) <;> simp [C]
    have bound := option_merge G cl sub
    rw [comp,sum_cost] at bound
    simpa [G,D,C,Shape.graph,treeCost,cutCost,add_assoc] using bound
  · let C := r.boundary.map (Embedding.inr : r.Node ↪ s.Node ⊕ r.Node)
    have cl : G.IsClique ↑C := by
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact (show G.Adj (.inr u) (.inr v) from by simpa [G] using r.boundary_clique hu hv (fun e => ne (congrArg Sum.inr e)))
    have sub : C ⊆ D := by intro x hx; obtain ⟨u,hu,rfl⟩ := mem_map.mp hx; exact inr_mem_disjSum.mpr hu
    have comp : univ \ C = univ.disjSum (univ \ r.boundary) := by ext (_|_) <;> simp [C]
    have bound := option_merge G cl sub
    rw [comp,sum_cost] at bound
    simpa [G,D,C,Shape.graph,treeCost,cutCost,add_assoc] using bound

end
end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open FormalChemResearch.ZZ.Enclosure
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ.Tilt
noncomputable section

inductive AngularNode : Shape → List Shape → Prop
  | leaf : AngularNode .leaf []
  | unary (c : Shape) : AngularNode (.angular c) [c]
  | binary (c d : Shape) : AngularNode (.fork c d) [c,d]

theorem node_profile {s cs} (h : AngularNode s cs) : AngularProfile s cs := by
  cases h with
  | leaf => exact angular_profiles.1
  | unary _ => exact angular_profiles.2.1 _
  | binary _ _ => exact angular_profiles.2.2 _ _

theorem node_costs {s cs} (h : AngularNode s cs) (L : ℕ) :
    (extendBy s L).boundary.card = L+1 ∧ cutCost (extendBy s L) = (cs.map treeCost).sum ∧
    treeCost (extendBy s L) ≤ cliqueCost (L+1)+(cs.map treeCost).sum ∧
    ∀ a ∈ cs, treeCost (extendBy s L) ≤ cliqueCost L+cliqueCost (a.boundary.card+1)+
      (cs.map treeCost).sum-treeCost a+cutCost a := by
  obtain ⟨sz,aw,direct,alt⟩ := grow_costs s L
  have one : s.boundary.card = 1 := by cases h <;> simp [Shape.boundary]
  have away : cutCost s = (cs.map treeCost).sum := by
    cases h with
    | leaf => exact leaf_away_cost
    | unary c => simpa using (unary_costs c).1
    | binary c d => simpa using (binary_costs c d).1
  rw [one,Nat.add_comm 1] at sz direct
  refine ⟨sz,aw.trans away,by rwa [← away],?_⟩
  intro a mem
  apply alt.trans
  cases h with
  | leaf => contradiction
  | unary c =>
    obtain rfl : a = c := by simpa using mem
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    linarith only [(unary_costs a).2]
  | binary c d =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rcases mem with rfl|rfl
    · linarith only [(binary_costs a d).2.1]
    · linarith only [(binary_costs c a).2.2]

def treeSlack (t : ℝ) (s : Shape) := expectation t (allSets s)-(10/7)*treeCost s
def cutSlack (t : ℝ) (s : Shape) := expectation t (unexposed s)-(10/7)*cutCost s

private theorem vacant_mean {s cs} (h : AngularNode s cs) {t : ℝ} (ht : 0 < t) (L : ℕ) :
    expectation t (unexposed (extendBy s L)) = (cs.map (fun c => expectation t (allSets c))).sum := by
  rw [grow_eq_iterate,(straight_polynomials s L).1,(node_profile h).1]
  generalize cs = xs
  induction xs with
  | nil => simp [expectation,first]
  | cons c xs ih =>
    have hpos (ys : List Shape) : 0 < partition t (ys.map allSets).prod := by
      induction ys with
      | nil => simp
      | cons d ds ih => simpa using mul_pos (exposed_positive d ht).2 ih
    simp only [List.map_cons,List.sum_cons,List.prod_cons,mean_mul (exposed_positive c ht).2.ne' (hpos xs).ne']
    rw [ih]

theorem tail_merge {s cs} (h : AngularNode s cs) {t : ℝ} (ht : 0 < t) (L : ℕ) :
    let n := extendBy s L
    let f := (cs.map (treeSlack t)).sum
    let χ := meanGain t n
    cutSlack t n = f ∧
    f+χ-(10/7)*cliqueCost (L+1) ≤ treeSlack t n ∧
    ∀ a ∈ cs, f-treeSlack t a+cutSlack t a+meanGain t a+χ-
      (10/7)*(cliqueCost (a.boundary.card+1)+cliqueCost L) ≤ treeSlack t n := by
  obtain ⟨_,aw,direct,alt⟩ := node_costs h L
  have vm := vacant_mean h ht L
  have fs : (cs.map (treeSlack t)).sum = (cs.map (fun c => expectation t (allSets c))).sum -
      (10/7)*(cs.map treeCost).sum := by
    generalize cs = xs
    induction xs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons,List.sum_cons]; rw [ih]; unfold treeSlack; ring
  dsimp only
  unfold cutSlack treeSlack meanGain
  rw [show (cs.map (fun s => expectation t (allSets s)-(10/7)*treeCost s)).sum = _ from fs,aw,vm]
  refine ⟨rfl,by linarith only [direct],?_⟩
  intro a ha
  linarith only [alt a ha]

theorem angular_induction {P : Shape → Prop}
    (step : ∀ s cs, AngularNode s cs → (∀ c ∈ cs, P c) → ∀ L, P (extendBy s L)) (s : Shape) : P s := by
  suffices h : ∀ L, P (extendBy s L) from h 0
  induction s with
  | leaf => exact step .leaf [] .leaf (by simp)
  | angular s ih => exact step _ _ (.unary s) (by simpa [extendBy] using ih 0)
  | fork s r ih jh =>
    apply step _ _ (.binary s r)
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact ih 0
    · exact jh 0
  | straight s ih =>
    intro L
    have eq : extendBy (.straight s) L = extendBy s (L+1) := by
      induction L with
      | zero => rfl
      | succ n h => exact congrArg Shape.straight h
    exact eq ▸ ih (L+1)

end
end FormalChemResearch.ZZ.Analysis
