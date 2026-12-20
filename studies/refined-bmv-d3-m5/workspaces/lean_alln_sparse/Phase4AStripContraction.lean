import Phase4AStripPoly
import Phase4AAxisSound
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset Polynomial
noncomputable section

structure Atom where
  beta : Axis
  gap : Axis
  eps : Nat
  c : Int

def Atom.term (a : Atom) : Term := ⟨a.beta,a.gap,fun e => (a.c:ℝ)*e^a.eps⟩

def axisNumerator (ax : Axis) (shift k : Nat) : Polynomial ℚ :=
  C (k.factorial:ℚ) * axisPoly (Phase4ARatio.base (Phase4ARatio.encode ax) shift) k ax.degree ax.step

theorem axisNumerator_eval (ax : Axis) (shift k : Nat) (e : ℝ) :
    evalRat (axisNumerator ax shift k) (22*e) = ax.moment shift k e := by
  have ha : ((Phase4ARatio.base (Phase4ARatio.encode ax) shift : ℚ) : ℝ) = ax.base shift := by
    norm_num [Phase4ARatio.base,Phase4ARatio.encode,Axis.base]
  have hs := axis_poly_eval (Phase4ARatio.base (Phase4ARatio.encode ax) shift) k ax.degree ax.step e
  rw [ha] at hs
  change evalRat (C _ * _) _ = _
  simp only [evalRat,map_mul,aeval_C] at *
  change (k.factorial:ℝ) * _ = _
  rw [hs]
  unfold Axis.moment
  field_simp

def weightPoly (a : Atom) := C (a.c:ℚ) * (X*C (1/22:ℚ))^a.eps

private theorem weightPoly_eval (a : Atom) (e : ℝ) :
    evalRat (weightPoly a) (22*e) = a.term.weight e := by
  simp [weightPoly,Atom.term,evalRat]

def projected {ι : Type*} (s : Finset ι) (a : ι → Atom) (rev : Bool)
    (fixedShift order : Nat) (other : Axis) : Polynomial ℚ :=
  ∑ i ∈ s.filter (fun i => (if rev then (a i).beta else (a i).gap) = other),
    weightPoly (a i) * axisNumerator (if rev then (a i).gap else (a i).beta) fixedShift order

theorem beta_projection {ι : Type*} (s : Finset ι) (a : ι → Atom) (A B k l : Nat) (e : ℝ) :
    coeff s (fun i => (a i).term) A B k l e =
      ∑ ax ∈ s.image (fun i => (a i).gap), evalRat (projected s a false A k ax) (22*e) * ax.moment B l e := by
  classical
  let f (i : ι) := (a i).term.moment A B k l e
  rw [coeff, ← sum_fiberwise_of_maps_to (s := s) (t := s.image (fun i => (a i).gap))
    (g := fun i => (a i).gap) (fun i hi => mem_image_of_mem _ hi) f]
  apply sum_congr rfl
  intro ax _
  rw [projected]
  simp only [Bool.false_eq_true,ite_false,evalRat,map_sum,map_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  have ha := (mem_filter.mp hi).2
  change (a i).term.weight e * (a i).beta.moment A k e * (a i).gap.moment B l e =
    evalRat (weightPoly (a i)) (22*e) * evalRat (axisNumerator (a i).beta A k) (22*e) * ax.moment B l e
  rw [weightPoly_eval,axisNumerator_eval,ha]

theorem q_projection {ι : Type*} (s : Finset ι) (a : ι → Atom) (A B k l : Nat) (e : ℝ) :
    coeff s (fun i => (a i).term) A B k l e =
      ∑ ax ∈ s.image (fun i => (a i).beta), evalRat (projected s a true B l ax) (22*e) * ax.moment A k e := by
  classical
  let f (i : ι) := (a i).term.moment A B k l e
  rw [coeff, ← sum_fiberwise_of_maps_to (s := s) (t := s.image (fun i => (a i).beta))
    (g := fun i => (a i).beta) (fun i hi => mem_image_of_mem _ hi) f]
  apply sum_congr rfl
  intro ax _
  rw [projected]
  simp only [ite_true,evalRat,map_sum,map_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  have ha := (mem_filter.mp hi).2
  change (a i).term.weight e * (a i).beta.moment A k e * (a i).gap.moment B l e =
    evalRat (weightPoly (a i)) (22*e) * evalRat (axisNumerator (a i).gap B l) (22*e) * ax.moment A k e
  rw [weightPoly_eval,axisNumerator_eval,ha]
  ring

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
