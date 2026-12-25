module

public import FormalChemResearch.FancherHorowitz.StrongSupport
public import FormalChemResearch.FancherHorowitz.MatrixFlow

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset Matrix Relation Chemlib.Foundations.MatrixTree
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] (G : Graph (Fin n) E)

def pair (e : E) := (G.tail e,G.head e)
def picture (q : E → ℝ) := (support q).image (pair G)
def relation (q : E → ℝ) := fun i j => (i,j) ∈ picture G q

omit [Fintype E] in
theorem same_pair {e f : E} (he : pair G e = pair G f) :
    G.tail e = G.tail f ∧ G.head e = G.head f := Prod.mk.inj he

variable {q : E → ℝ} {v : Fin n → ℝ}

theorem simple_support (hi : Independent G v q) :
    Set.InjOn (pair G) ↑(support q) := by
  intro e he f hf h
  obtain ⟨ht,hh⟩ := same_pair G h
  let z := fun a : E => (if a = e then (1 : ℝ) else 0) - if a = f then 1 else 0
  have eq : z = 0 := by
    apply hi
    · intro a ha
      simp [z,show a ≠ e from fun he' => ha (he'.symm ▸ he),
        show a ≠ f from fun hf' => ha (hf'.symm ▸ hf)]
    constructor <;> intro b <;>
      simp [z,obs,dotProduct,dropAcross,sub_mul,ite_mul,sum_sub_distrib,ht,hh]
  by_contra hn
  simpa [z,hn] using congrFun eq e

def asData (q d : E → ℝ) (a : Fin n × Fin n) :=
  if h : a ∈ picture G q then d (mem_image.mp h).choose else 0

theorem asData_pair (hi : Independent G v q) (d : E → ℝ) (e : E) (he : e ∈ support q) :
    asData G q d (pair G e) = d e := by
  have h : pair G e ∈ picture G q := mem_image_of_mem (pair G) he
  rw [asData,dite_eq_left h]
  exact congrArg d (simple_support G hi (mem_image.mp h).choose_spec.1 he
    (mem_image.mp h).choose_spec.2)

def matrix (q : E → ℝ) := Function.curry (asData G q q)

theorem matrix_pos (hi : Independent G v q) (i j : Fin n) :
    0 < matrix G q i j ↔ relation G q i j := by
  change 0 < asData G q q (i,j) ↔ (i,j) ∈ picture G q
  by_cases h : (i,j) ∈ picture G q
  · obtain ⟨e,he,he'⟩ := mem_image.mp h
    rw [← he',asData_pair G hi q e he]
    exact iff_of_true (mem_filter.mp he).2 (mem_image_of_mem _ he)
  simp [asData,h]

theorem matrix_zero (i j : Fin n) (h : ¬ relation G q i j) : matrix G q i j = 0 :=
  dite_eq_right h

theorem push_sum (hi : Independent G v q) (hq : Circulation G q)
    (f : Fin n × Fin n → ℝ) :
    (∑ i, ∑ j, matrix G q i j * f (i,j)) = ∑ e, q e * f (pair G e) := by
  let g (a : Fin n × Fin n) := asData G q q a * f a
  rw [← Fintype.sum_prod_type' (fun i j => matrix G q i j * f (i,j))]
  change (∑ a, g a) = _
  rw [← sum_subset (subset_univ (picture G q)) (fun a _ ha => by simp [g,asData,ha]),
    picture,sum_image (simple_support G hi)]
  refine Eq.trans ?_ (sum_subset (subset_univ (support q)) ?_)
  · exact sum_congr rfl fun e he => congrArg (· * f (pair G e)) (asData_pair G hi q e he)
  intro e _ he
  have hz : q e = 0 := le_antisymm (le_of_not_gt fun hp => he (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hq.1 e)
  rw [hz,zero_mul]

theorem matrix_balanced (hi : Independent G v q) (hq : Circulation G q) :
    Balanced (relation G q) (matrix G q) := by
  refine ⟨fun i j => ?_,matrix_zero G,fun i => ?_⟩
  · by_cases h : relation G q i j
    · exact ((matrix_pos G hi i j).mpr h).le
    exact (matrix_zero G i j h).symm.le
  let b := fun j => if j = i then (1 : ℝ) else 0
  have h := (push_sum G hi hq (fun a => b a.1 - b a.2)).trans (hq.2 b)
  simpa [b,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero] using h

theorem pull_sum (hi : Independent G v q) (z : Fin n → Fin n → ℝ)
    (hs : ∀ i j, (i,j) ∉ positivePairs (matrix G q) → z i j = 0)
    (f : Fin n × Fin n → ℝ) :
    (∑ e, (if e ∈ support q then z (G.tail e) (G.head e) else 0) * f (pair G e)) =
      ∑ i, ∑ j, z i j * f (i,j) := by
  let g (a : Fin n × Fin n) := z a.1 a.2 * f a
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [show univ.filter (fun e => e ∈ support q) = support q by ext; simp]
  change (∑ e ∈ support q, g (pair G e)) = _
  rw [← sum_image (simple_support G hi), ← Fintype.sum_prod_type' (fun i j => z i j * f (i,j))]
  apply sum_subset (subset_univ _)
  rintro ⟨i,j⟩ _ h
  exact mul_eq_zero_of_left (hs i j fun he => h ((matrix_pos G hi i j).mp (mem_filter.mp he).2)) _

theorem matrix_independent (hi : Independent G v q) :
    IndependentMatrix v (matrix G q) := by
  intro z hs hb hu
  let w := fun e => if e ∈ support q then z (G.tail e) (G.head e) else 0
  have hw : w = 0 := by
    apply hi w (fun e h => ite_eq_right h)
    constructor
    · intro b
      refine (pull_sum G hi z hs (fun a => b a.1 - b a.2)).trans ?_
      simp only [mul_sub,sum_sub_distrib,sub_eq_zero]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← sum_mul,← sum_mul,hb]
    intro b
    refine (pull_sum G hi z hs (fun a => (v a.1 - v a.2) * b a.1)).trans ?_
    simp only [← mul_assoc,← sum_mul,hu,zero_mul,sum_const_zero]
  funext i j
  by_cases h : (i,j) ∈ positivePairs (matrix G q)
  · obtain ⟨e,he,eq⟩ := mem_image.mp ((matrix_pos G hi i j).mp (mem_filter.mp h).2)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [w,he] using congrFun hw e
  exact hs i j h

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
