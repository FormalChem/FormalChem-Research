module

public import FormalChemResearch.Morse8GlobalMin.Full.QuadraticProof
public import FormalChemResearch.Morse8GlobalMin.Full.QuadBoxes
public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedDual

@[expose] public section


/-! A quadratic projected dual is a single physical leaf on the entire
root. Its q–γ products are kept in the same matrix as the squared terms,
so no approximation of γ or inherited parent allowance is needed. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1800000

noncomputable def exactForce (p : Projection 8) : ForceTerms where
  n := 0
  projection i k := 2*fp (p i k)
  profile := fun _ => 0
  radius := fun _ => 0
  first := Fin.elim0
  constant := Fin.elim0
  neighbors := Fin.elim0

theorem exact_force_zero {X : Shape} {m : ℕ} (h : Physical m X)
    (p : Projection 8) (z : Pair → ℝ) : (exactForce p).price X z = 0 := by
  have he := joint_projection X h.free h.stationary (exactForce p).projection
    (fun _ => 0) (fun _ => 0) (fun e => 2*z e-1)
  have hj : jointMatrix (exactForce p).projection (fun _ => 0) = fun _ _ => 0 := by
    funext e f
    simp only [jointMatrix,oneChannel,ite_self,sub_zero,mul_zero,Finset.sum_const_zero]
  rw [hj] at he
  simp only [mixed,zero_mul,Finset.sum_const_zero,add_zero] at he
  unfold ForceTerms.price
  dsimp only
  rw [show (exactForce p).radius = fun _ => 0 by rfl,
    show (exactForce p).profile = fun _ => 0 by rfl,hj,he]
  have hn : IsEmpty (Fin (exactForce p).n) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [Fintype.sum_empty,add_zero,errorCost,abs_zero,Finset.sum_const_zero,zero_mul,sub_zero]

noncomputable def QuadProof.dual (d : QuadProof 8) (X : Shape) : ProjectionDual where
  force := exactForce d.matrix.projection
  residual := ⟨-110000000,[]⟩
  denominator := 1000000000000
  virial := 0
  intercept := -fp d.matrix.constant
  parent := ⟨0,fun _ _ => 0⟩
  multiplier := 0
  marginal e := (d.curve e).eval (morseDistance X e.1 e.2)
  block := [E X - (d.total X - fp (d.matrix.constant+110000000))]

theorem QuadProof.leaf_on (d : QuadProof 8) {m : ℕ} {trees : Pair → Cut} {box : Pair → Fixed}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true)
    (hv : d.valid target = true) (X : Shape) (h : Physical m X)
    (inside : ∀ e ∈ unorderedPairs 8, (box e).has (morseDistance X e.1 e.2)) :
    LeafProof X d.bound := by
  have hb := (Bool.and_eq_true_iff.mp hv).1
  have hl := d.local_bounds hc X inside
  have hx := d.matrix_bound hm hb X h.free h.stationary (fun e he => (hl e he).2)
  refine ⟨d.dual X, fun _ => 0, fun e => fp (d.lower e), fun _ => ⟨le_rfl,zero_le_one⟩,
    by change (0:ℕ) < 1000000000000; decide,le_rfl,?_,?_,?_,fun e he => (hl e he).1,?_⟩
  · simp [dual,Allowance.valid,Allowance.total]
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact sub_nonneg.mpr hx
  · unfold ProjectionDual.identity
    simp only [dual,exact_force_zero h,MomentResidual.eval,List.map_nil,List.sum_nil,
      List.sum_cons,zero_mul,add_zero,QuadProof.total,fp,unitZ,E]
    push_cast
    ring
  · rw [d.bound_eq]
    simp only [ProjectionDual.lower,dual,MomentResidual.floor,List.map_nil,List.sum_nil,
      zero_mul,add_zero,fp,unitZ]
    push_cast
    exact le_of_eq (by ring)

theorem QuadProof.root_leaf (d : QuadProof 8) {m : ℕ} {trees : Pair → Cut}
    (hm : d.matrix.ok = true) (hc : d.covers (quadBox8 m) trees = true)
    (hv : d.valid target = true) (X : Shape) (h : Physical m X) : LeafProof X d.bound :=
  d.leaf_on hm hc hv X h (physical_box8 h)

theorem QuadProof.root_excluded (d : QuadProof 8) {m : ℕ} {trees : Pair → Cut}
    (hm : d.matrix.ok = true) (hc : d.covers (quadBox8 m) trees = true)
    (hv : d.valid target = true) (X : Shape) (h : Physical m X) : False := by
  have hl := leaf_physical h (d.root_leaf hm hc hv X h)
  exact (not_lt_of_ge (hl.trans h.cap))
    (Rat.cast_lt.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2))

end Morse8
