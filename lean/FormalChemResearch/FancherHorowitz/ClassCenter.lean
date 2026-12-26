module

public import FormalChemResearch.FancherHorowitz.Gibbs
public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Gibbs
open Finset Matrix OrderFive
open scoped Classical

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
  {W : Fin n → Fin n → ℝ} {d : Fin n × Fin n → ℝ}

/-- Root differences imply the normalized convex-hull statement for every law. -/
theorem ClassBound.toConjectureC (h : ClassBound G W d)
    (π : Fin n → ℝ) (hπ : ∑ i, π i = 1) :
    ConjectureC π (mean G W d) (fun A : {A : Profile G // Identifiable G A} => totalData d A.val) := by
  obtain ⟨p,⟨hn,hz,ht⟩,he⟩ := h
  have restrict (f : Profile G → ℝ) (hf : ∀ A, ¬ Identifiable G A → f A = 0) :
      ∑ A : {A : Profile G // Identifiable G A}, f A.val = ∑ A, f A := by
    have h := Fintype.sum_subtype_add_sum_subtype (Identifiable G) f
    rwa [sum_eq_zero (s := univ) (f := fun A : {A : Profile G // ¬ Identifiable G A} =>
      f A.val) (fun A _ => hf A.val A.property),add_zero] at h
  refine mem_convexHull_of_exists_fintype (fun A : {A : Profile G // Identifiable G A} => p A.val)
    (fun A => center π (totalData d A.val)) (fun A => hn A.val) ((restrict p hz).trans ht)
    (fun A => ⟨A,rfl⟩) ?_
  ext r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [restrict (fun A => p A * center π (totalData d A) r) (fun A ha => by rw [hz A ha,zero_mul])]
  have diff (x : Fin n → ℝ) : center π x r = ∑ i, π i * (x r - x i) := by
    rw [center,dotProduct]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hπ,one_mul]
  simp only [diff,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end FormalChemResearch.FancherHorowitz.FiniteGraph.Gibbs
