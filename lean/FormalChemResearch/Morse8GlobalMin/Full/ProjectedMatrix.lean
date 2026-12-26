module

public import FormalChemResearch.Morse8GlobalMin.Full.FastGram
public import FormalChemResearch.Morse8GlobalMin.Full.TensorStress
public import FormalChemResearch.Morse8GlobalMin.Full.Forces
public import FormalChemResearch.Morse8GlobalMin.Full.Retained

@[expose] public section


/-! Quadratic projected-force certificates on the original variables q and γ.
A single direction of differentiation gives the entire mixed block.
The vertex matrix has vanishing row sums, including its diagonal. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1800000

variable {N : ℕ}

abbrev Projection (N : ℕ) := Fin N → Fin N → ℤ

def incidenceRow (v : Fin N → ℤ) (i : Fin N) (e : EdgePair N) : ℤ :=
  (if e.1 = i then v e.2 else 0) + (if e.2 = i then v e.1 else 0)

def forceEntry (P : Projection N) (e f : EdgePair N) : ℤ :=
  let d := fun k => P e.1 k - P e.2 k
  incidenceRow d e.1 f - incidenceRow d e.2 f

private theorem incidence_eval (X : Config 3 N) (v : Fin N → ℤ) (i : Fin N) :
    ∑ f ∈ unorderedPairs N, (incidenceRow v i f:ℝ)*sqDist X f.1 f.2 =
    ∑ k, (v k:ℝ)*sqDist X i k := by
  have he (j k : Fin N) : (if j < k then
      (incidenceRow v i (j,k):ℝ)*sqDist X j k else 0) =
      (if j = i then (if i < k then (v k:ℝ)*sqDist X i k else 0) else 0) +
      (if k = i then (if j < i then (v j:ℝ)*sqDist X i j else 0) else 0) := by
    have hs : sqDist X j i = sqDist X i j := by rw [← dist_sq,dist_eq,dist_sq]
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [incidenceRow,hj,hk,hs]
  rw [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm (f := fun j k => if j = i then
    (if i < k then (v k:ℝ)*sqDist X i k else 0) else 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy i k with h|h|h
  · simp [h,not_lt_of_gt h]
  · simp [h,sqDist]
  · simp [h,not_lt_of_gt h]

noncomputable def projectDirection (P : Projection N) (X : Config 3 N) : Config 3 N :=
  fun i a => ∑ k, (P i k:ℝ)*X k a

private theorem force_row (P : Projection N) (hp : ∀ i, ∑ k, P i k = 0)
    (X : Config 3 N) (e : EdgePair N) :
    ∑ f ∈ unorderedPairs N, (forceEntry P e f:ℝ)*sqDist X f.1 f.2 =
    -2*edgeDot X (projectDirection P X) e.1 e.2 := by
  let d := fun k => P e.1 k - P e.2 k
  have hz : ∑ k, (d k:ℝ) = 0 := by simp [d,Finset.sum_sub_distrib,← Int.cast_sum,hp]
  simp only [forceEntry,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [incidence_eval,incidence_eval]
  have hd (a : Fin 3) : projectDirection P X e.1 a - projectDirection P X e.2 a =
      ∑ k, (d k:ℝ)*X k a := by simp [projectDirection,d,sub_mul,Finset.sum_sub_distrib]
  have he (k : Fin N) (a : Fin 3) : (d k:ℝ)*((X e.1 a-X k a)^2-(X e.2 a-X k a)^2) =
      (d k:ℝ)*(X e.1 a^2-X e.2 a^2) - 2*(X e.1 a-X e.2 a)*((d k:ℝ)*X k a) := by ring
  change (∑ k, (d k:ℝ)*sqDist X e.1 k) - (∑ k, (d k:ℝ)*sqDist X e.2 k) = _
  simp only [← Finset.sum_sub_distrib,← mul_sub,sqDist,Finset.mul_sum,he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hz,zero_mul,zero_sub,
    Finset.sum_neg_distrib,edgeDot,hd,mul_assoc,neg_mul]

theorem force_matrix_zero (P : Projection N) (hp : ∀ i, ∑ k, P i k = 0)
    (X : Config 3 N) (hf : CollisionFree X) (hs : Stationary (morseEnergy 3 3 N) X) :
    ∑ e ∈ unorderedPairs N, ∑ f ∈ unorderedPairs N,
      (forceEntry P e f:ℝ)*gamma X e.1 e.2 * sqDist X f.1 f.2 = 0 := by
  have hv := morse_line X (projectDirection P X) hf
  erw [hs.2] at hv
  change (0:ℝ) = -6 * _ at hv
  have he (e : EdgePair N) : (∑ f ∈ unorderedPairs N,
      (forceEntry P e f:ℝ)*gamma X e.1 e.2 * sqDist X f.1 f.2) =
      -2*(gamma X e.1 e.2 * edgeDot X (projectDirection P X) e.1 e.2) := by
    rw [mul_left_comm,← force_row P hp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he,← Finset.mul_sum]
  linarith only [hv]

structure MarginalCoeffs where
  q : ℤ
  qq : ℤ
  g : ℤ
  gg : ℤ
  gq : ℤ

abbrev Axis (N : ℕ) := Option (Bool × EdgePair N)

def axes (N : ℕ) : Finset (Axis N) :=
  insert none ((Finset.univ ×ˢ unorderedPairs N).image some)

structure ProjectedMatrix (N : ℕ) where
  constant : ℤ
  projection : Projection N
  marginal : EdgePair N → MarginalCoeffs
  factor : Axis N → ℕ
  tensor : TensorPack N := ⟨0, fun _ _ => 0⟩

def ProjectedMatrix.entry (d : ProjectedMatrix N) : Axis N → Axis N → ℤ
  | none, none => d.constant
  | none, some (false,e) | some (false,e), none => (d.marginal e).q
  | none, some (true,e) | some (true,e), none => (d.marginal e).g
  | some (false,e), some (false,f) => if e = f then (d.marginal e).qq else 0
  | some (true,e), some (true,f) => if e = f then (d.marginal e).gg else 0
  | some (true,e), some (false,f) | some (false,f), some (true,e) =>
      forceEntry d.projection e f + if e = f then (d.marginal e).gq else 0

noncomputable def TensorPack.block (t : TensorPack N) : Axis N → Axis N → ℤ
  | some (false,e), some (false,f) => t.entry e f
  | _,_ => 0

noncomputable def ProjectedMatrix.reduced (d : ProjectedMatrix N) (i j : Axis N) :=
  d.entry i j - d.tensor.block i j

noncomputable def ProjectedMatrix.ok (d : ProjectedMatrix N) :=
  decide ((axes N).card ≤ 57 ∧ ∀ i, ∑ k, d.projection i k = 0) &&
  d.tensor.ok && fastApprox (axes N) d.reduced d.factor (axes N).card

end Morse8
