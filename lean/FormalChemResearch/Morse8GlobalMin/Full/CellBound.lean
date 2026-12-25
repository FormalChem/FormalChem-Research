module

public import FormalChemResearch.Morse8GlobalMin.Full.ProjectedRoot

@[expose] public section


/-! Directed squared-distance cuts on physical configurations. Every endpoint
of a marginal interval follows from a root interval or an actual cut. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1600000

variable {N : ℕ}

structure Face (N : ℕ) where
  edge : EdgePair N
  lower : Bool
  value : ℚ

def Face.holds (f : Face N) (X : Config 3 N) :=
  if f.lower then (f.value:ℝ) ≤ sqDist X f.edge.1 f.edge.2
  else sqDist X f.edge.1 f.edge.2 ≤ (f.value:ℝ)

noncomputable def faces (X : Config 3 N) : List (Face N) → Prop
  | [] => True
  | f::fs => f.holds X ∧ faces X fs

private theorem face_mem {X : Config 3 N} {f : Face N} {fs : List (Face N)}
    (h : faces X fs) (hf : f ∈ fs) : f.holds X := by
  induction fs with
  | nil => contradiction
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl|ht
    · exact h.1
    · exact ih h.2 ht

def radiusQ (v : ℤ) := (v:ℚ) / unitZ

def enclosed (root box : EdgePair N → Fixed) (fs : List (Face N)) : Bool :=
  decide (∀ e ∈ unorderedPairs N,
    ((box e).lo ≤ (root e).lo ∨
      ∃ f ∈ fs, f.edge = e ∧ f.lower = true ∧ radiusQ (box e).lo ^ 2 ≤ f.value) ∧
    ((root e).hi ≤ (box e).hi ∨
      ∃ f ∈ fs, f.edge = e ∧ f.lower = false ∧ 0 ≤ (box e).hi ∧
        f.value ≤ radiusQ (box e).hi ^ 2))

theorem enclosed_sound {root box : EdgePair N → Fixed} {fs : List (Face N)}
    (ok : enclosed root box fs = true) {X : Config 3 N}
    (hr : ∀ e ∈ unorderedPairs N, (root e).has (morseDistance X e.1 e.2))
    (hf : faces X fs) (e : EdgePair N) (he : e ∈ unorderedPairs N) :
    (box e).has (morseDistance X e.1 e.2) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true ok e he
  have heq (a : ℤ) : (radiusQ a:ℝ) = fp a := by simp [radiusQ,fp]
  constructor
  · rcases hl with hl|⟨f,hf',rfl,hb,hv⟩
    · exact (fp_mono hl).trans (hr e he).1
    have hh := face_mem hf hf'
    rw [Face.holds,hb,ite_eq_left rfl] at hh
    have hq := (Rat.cast_le (K := ℝ)).mpr hv
    rw [Rat.cast_pow,heq] at hq
    exact Real.le_sqrt_of_sq_le (hq.trans hh)
  · rcases hu with hu|⟨f,hf',rfl,hb,hp,hv⟩
    · exact (hr e he).2.trans (fp_mono hu)
    have hh := face_mem hf hf'
    simp only [Face.holds,hb,Bool.false_eq_true,ite_false] at hh
    have hq := (Rat.cast_le (K := ℝ)).mpr hv
    rw [Rat.cast_pow,heq] at hq
    exact Real.sqrt_le_iff.mpr ⟨le_trans (by simp [fp]) (fp_mono hp),hh.trans hq⟩

/-- The parent constraint at the root is the physical energy cap. -/
noncomputable def energyAllowance : Allowance :=
  ⟨target,fun _ q => morsePair 3 (Real.sqrt q)⟩

/-- A positive margin over the cap gives a Farkas multiplier for a requested
terminal level. The marginal estimate itself is checked at d.bound before
using the cap. No coefficient from a numerical parent relaxation is needed. -/
noncomputable def QuadProof.cellDual (d : QuadProof 8) (X : Shape) (k : ℝ) :
    ProjectionDual where
  force := exactForce d.matrix.projection
  residual := ⟨-110000000,[]⟩
  denominator := 1000000000000
  virial := 0
  intercept := -k*fp d.matrix.constant - (k-1)*fp 110000000
  parent := energyAllowance
  multiplier := k-1
  marginal e := k*(d.curve e).eval (morseDistance X e.1 e.2)
  block := [k*(E X - (d.total X - fp (d.matrix.constant+110000000)))]

theorem QuadProof.cell_leaf (d : QuadProof 8) {m : ℕ} {trees : Pair → Cut}
    {box : Pair → Fixed} {fs : List (Face 8)}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true)
    (hv : d.valid target = true) (X : Shape) (h : Physical m X)
    (hb : enclosed (quadBox8 m) box fs = true) (hf : faces X fs) (v : ℚ) :
    LeafProof X v := by
  obtain ⟨hbal,hlow⟩ := Bool.and_eq_true_iff.mp hv
  have hp : (target:ℝ) < d.bound := Rat.cast_lt.mpr (of_decide_eq_true hlow)
  let k := max 1 (((v:ℝ)-target)/((d.bound:ℝ)-target))
  have hk : 1 ≤ k := le_max_left _ _
  have hk' := zero_le_one.trans hk
  have hv' : (v:ℝ)-target ≤ k*((d.bound:ℝ)-target) :=
    (div_le_iff₀ (sub_pos.mpr hp)).mp (le_max_right _ _)
  have hl := d.local_bounds hc X (enclosed_sound hb (physical_box8 h) hf)
  have hx := d.matrix_bound hm hbal X h.free h.stationary (fun e he => (hl e he).2)
  refine ⟨d.cellDual X k, fun _ => 0, fun e => k*fp (d.lower e), fun _ => ⟨le_rfl,zero_le_one⟩,
    by change (0:ℕ) < 1000000000000; decide,sub_nonneg.mpr hk,h.cap,?_,?_,
    fun e he => mul_le_mul_of_nonneg_left (hl e he).1 hk',?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact mul_nonneg hk' (sub_nonneg.mpr hx)
  · unfold ProjectionDual.identity
    rw [show (d.cellDual X k).parent.total X = E X from rfl]
    simp only [cellDual,exact_force_zero h,MomentResidual.eval,List.map_nil,List.sum_nil,
      List.sum_cons,zero_mul,add_zero,QuadProof.total,fp,unitZ,← Finset.mul_sum]
    push_cast
    ring
  · have hbound : (v:ℝ) ≤ k*d.bound - (k-1)*target := by linarith only [hv']
    refine hbound.trans_eq ?_
    rw [d.bound_eq]
    simp only [ProjectionDual.lower,cellDual,energyAllowance,MomentResidual.floor,List.map_nil,
      List.sum_nil,add_zero,← Finset.mul_sum,fp,unitZ]
    push_cast
    ring

end Morse8
