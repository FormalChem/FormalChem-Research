module

public import FormalChemResearch.FancherHorowitz.Blocks
public import FormalChemResearch.FancherHorowitz.Reversible

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Finset Relation Gibbs OrderFive
open scoped Classical

variable {n : ℕ} {G H : Fin n → Fin n → Prop}

def AllHulls (R : Fin n → Fin n → Prop) [DecidableRel R] (W : Fin n → Fin n → ℝ) :=
  StrictHull R W ∧ Hull R W ∧ CenteredHull R W ∧ ∀ d, ClassBound R W d

theorem allHulls_minorFree [DecidableRel G] (hl : ∀ a, ¬ G a a) (hc : ∀ a b, ReflTransGen G a b)
    (hm : NoK4Minor (underlyingUndir G)) (W : Fin n → Fin n → ℝ)
    (hp : ∀ a b, G a b → 0 < W a b) : AllHulls G W := by
  have hd := conjectureADom_noK4Minor hl hc hm W hp
  have ha := hd.toConjectureA
  refine ⟨hd,ha,(conjectureA_iff_conjectureB (treeSum_pos_of_connected hc hp)).mp ha,?_⟩
  intro d
  obtain ⟨p,hp,he⟩ := ha
  have h (i) : mean G W d i = ∑ A, p A * totalData d A i := by
    simp only [mean,he,Finset.sum_mul,totalData,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  exact ⟨p,hp,fun i j => by simp only [h,mul_sub,Finset.sum_sub_distrib]⟩

theorem conjectureADom_singleBranching [DecidableRel G] (hl : ∀ a, ¬ G a a)
    (hc : ∀ a b, ReflTransGen G a b) (s : Fin n) (hd : ∀ x, x ≠ s → (exits G {x}).card ≤ 1)
    (W : Fin n → Fin n → ℝ) (hp : ∀ a b, G a b → 0 < W a b) : StrictHull G W :=
  conjectureADom_noK4Minor hl hc (singleBranching_minorFree hc s hd) W hp

/-- Blocks may live on proper subsets of the ambient labels. Each gluing
identifies at most one vertex. This also permits arbitrary relabellings. -/
inductive BlockForest : (Fin n → Fin n → Prop) → Prop
  | block (R : Fin n → Fin n → Prop) (sym : ∀ ⦃x y⦄, R x y → R y x)
      (deg : ∀ x, (exits R {x}).card ≤ 2) : BlockForest R
  | join {L R : Fin n → Fin n → Prop} (s : Fin n) (P : Fin n → Prop)
      (hl : ∀ ⦃x y⦄, L x y → (x = s ∨ P x) ∧ (y = s ∨ P y))
      (hr : ∀ ⦃x y⦄, R x y → (x = s ∨ ¬ P x) ∧ (y = s ∨ ¬ P y))
      (left : BlockForest L) (right : BlockForest R) :
      BlockForest (fun x y => L x y ∨ R x y)

theorem cactus_minorFree (h : BlockForest H) : NoK4Minor (underlyingUndir H) := by
  induction h with
  | block R hs hd =>
    intro hm
    obtain ⟨x,_⟩ := hm.choose_spec.1 0
    exact noMinor_twoPoles x x hs (fun y _ _ => hd y) hm
  | join s P hl hr _ _ ml mr =>
    apply noK4Minor_of_subgraph (glue_minorFree s P (L := _) (R := _) ?_ ?_ ml mr)
    · rintro x y ⟨h,(g|g)|(g|g)⟩
      · exact .inl ⟨h,.inl g⟩
      · exact .inr ⟨h,.inl g⟩
      · exact .inl ⟨h,.inr g⟩
      exact .inr ⟨h,.inr g⟩
    · rintro x y ⟨_,g|g⟩
      · exact hl g
      exact (hl g).symm
    · rintro x y ⟨_,g|g⟩
      · exact hr g
      exact (hr g).symm

theorem conjectures_cactus_spanning_subgraph [DecidableRel G] (h : BlockForest H)
    (sub : ∀ i j, G i j → H i j) (hl : ∀ i, ¬ G i i) (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin n → Fin n → ℝ) (hp : ∀ i j, G i j → 0 < W i j) : AllHulls G W :=
  allHulls_minorFree hl hc (noK4Minor_of_subgraph (cactus_minorFree h)
    (fun i j g => ⟨g.1,g.2.imp (sub i j) (sub j i)⟩)) W hp

theorem conjectureADom_of_blockForest [DecidableRel G] (h : BlockForest G)
    (hl : ∀ i, ¬ G i i) (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin n → Fin n → ℝ) (hp : ∀ i j, G i j → 0 < W i j) : StrictHull G W :=
  (conjectures_cactus_spanning_subgraph h (fun _ _ => id) hl hc W hp).1

end FormalChemResearch.FancherHorowitz.FiniteGraph

namespace FormalChemResearch.FancherHorowitz
open FiniteGraph Chemlib.Foundations.MatrixTree Finset
open scoped Classical
variable {n : ℕ} {E : Type} [Fintype E] (G : Graph (Fin n) E)
  (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)

include hs hl in
theorem multiConjectures_singleBranching (s : Fin n)
    (hd : ∀ x, x ≠ s → (exits (Arc G) {x}).card ≤ 1)
    (w : E → ℝ) (hp : ∀ e, 0 < w e) :
    ∃ θ : Family G → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      RatesA G w θ ∧ (∀ z, RatesB G w θ z) ∧ ∀ d, FixedC G w d :=
  multigraph_threshold G hs hl (.inr (singleBranching_minorFree
    ((strong_iff_reachable G).mp hs) s hd)) w hp

include hs hl in
theorem multiConjectures_bicyclic (hn : 2 ≤ n) (bound : Fintype.card E ≤ n + 1)
    (w : E → ℝ) (hp : ∀ e, 0 < w e) :
    ∃ θ : Family G → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      RatesA G w θ ∧ (∀ z, RatesB G w θ z) ∧ ∀ d, FixedC G w d := by
  let out (i : Fin n) := univ.filter fun e => G.tail e = i
  have pos (i) : 1 ≤ (out i).card := by
    obtain ⟨j,hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1,hn⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
      exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩
    obtain ⟨a,ha,_,_,e,he,_⟩ := edge_out ((strong_iff_reachable G).mp hs i j)
      (mem_singleton_self i) (mt mem_singleton.mp hj)
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he.trans (mem_singleton.mp ha)⟩⟩
  let excess (i : Fin n) := (out i).card - 1
  have sum : ∑ i, excess i ≤ 1 := by
    have eq : Fintype.card E = ∑ i, (out i).card :=
      card_eq_sum_card_fiberwise (f := G.tail) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    have h : ∑ i, (out i).card = (∑ i, excess i) + n := by
      conv_lhs => arg 2; ext i; rw [← Nat.sub_add_cancel (pos i)]
      simp [sum_add_distrib,excess]
    omega
  obtain ⟨s,hs'⟩ : ∃ s, ∀ i, i ≠ s → excess i = 0 := by
    by_cases h : ∃ s, excess s ≠ 0
    · obtain ⟨s,h⟩ := h
      refine ⟨s,fun i hi => ?_⟩
      have he := sum_le_sum_of_subset (f := excess) (subset_univ {i,s})
      rw [sum_pair hi] at he
      omega
    exact ⟨⟨0,by omega⟩,fun i _ =>  not_not.mp fun h' => h ⟨i,h'⟩⟩
  apply multiConjectures_singleBranching G hs hl s _ w hp
  intro i hi
  have sub : exits (Arc G) {i} ⊆ (out i).image G.head := by
    intro j hj
    obtain ⟨_,a,ha,e,h,g⟩ := mem_exits.mp hj
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h.trans (mem_singleton.mp ha)⟩,g⟩
  have he := hs' i hi
  unfold excess at he
  exact (card_le_card sub).trans (card_image_le.trans (by omega))
end FormalChemResearch.FancherHorowitz
