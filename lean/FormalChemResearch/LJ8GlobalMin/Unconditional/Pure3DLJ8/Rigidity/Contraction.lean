module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Seed
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Lipschitz

@[expose] public section
set_option warningAsError false

/-! A scalar preconditioner suffices in the Frobenius norm. The chart
gradient is strongly monotone by the inner square completion. This gives
a uniform contraction on a neighbourhood of the archived gauge box.
We apply the self-map estimate on a much smaller ball at the refined seed. -/

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxHeartbeats 6000000

def Wide (X : Point) : Prop := Gauge X ∧ frobSq (X-seed : Point) ≤ 1/10^14
def Tiny (X : Point) : Prop := Gauge X ∧ frobSq (X-seed : Point) ≤ 1/10^102

theorem seed_tiny : Tiny seed := ⟨seed_gauge,by simp [frobSq]⟩
theorem Tiny.wide {X : Point} (h : Tiny X) : Wide X :=
  ⟨h.1,h.2.trans (by norm_num)⟩

theorem sub_bound (X Y : Point) : frobSq (X-Y : Point) ≤ 2*frobSq X + 2*frobSq Y := by
  simp only [frobSq,mul_sum,← sum_add_distrib,Pi.sub_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => by linarith only [sq_nonneg (X i k+Y i k)]

theorem length_rev (X Y : Point) : frobSq (X-Y : Point) = frobSq (Y-X : Point) := by
  simp only [frobSq,Pi.sub_apply,sub_sq_comm (X _ _) (Y _ _)]

theorem Wide.near {X : Point} (h : Wide X) : Near X := by
  have e := sub_bound (X-seed) (frame-seed)
  rw [sub_sub_sub_cancel_right,length_rev frame seed] at e
  unfold Near
  linarith only [h.2,e,approx]

theorem small_diff {X Y : Point} (h : Wide X) (g : Wide Y) :
    2*frobSq (Y-X : Point) ≤ budget true := by
  have e := sub_bound (Y-seed) (X-seed)
  rw [sub_sub_sub_cancel_right] at e
  norm_num [budget]
  linarith only [h.2,g.2,e]

theorem monotone {X Y : Point} (h : Wide X) (g : Wide Y) :
    frobSq (X-Y : Point)/2 ≤ innerD (reduced X-reduced Y) (X-Y) := by
  have a := strong h.near h.1 g.1 (small_diff h g)
  have b := strong g.near g.1 h.1 (small_diff g h)
  have e : innerD (reduced X-reduced Y) (X-Y) =
      -innerD (reduced X) (Y-X) - innerD (reduced Y) (X-Y) := by
    simp only [innerD,Pi.sub_apply,← sum_neg_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [length_rev Y X] at a
  linarith only [a,b,e]

def stepSize : ℝ := 1/10^18
def newton (X : Point) : Point := X - stepSize • reduced X

theorem length_update (A B : Point) (s : ℝ) :
    frobSq (A-s • B : Point) = frobSq A - 2*s*innerD B A + s^2*frobSq B := by
  simp only [frobSq,innerD,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem contraction {X Y : Point} (h : Wide X) (g : Wide Y) :
    frobSq (newton X-newton Y : Point) ≤ (1-1/10^19)*frobSq (X-Y : Point) := by
  rw [newton,newton,sub_sub_sub_comm,← smul_sub,length_update]
  unfold stepSize
  linarith only [gradient_bound h.near g.near,monotone h g,length_nonneg (X-Y)]

theorem fixed_of_zero {X : Point} (h : reduced X = 0) : newton X = X := by
  simp [newton,h]

theorem unique {X Y : Point} (h : Wide X) (g : Wide Y) (a : newton X = X)
    (b : newton Y = Y) : X = Y := by
  have t := contraction h g
  rw [a,b] at t
  by_contra ne
  linarith only [t,length_pos (sub_ne_zero.mpr ne)]

theorem sum_bound (A B : Point) :
    frobSq (A+B : Point) ≤ (1+1/10^20)*frobSq A + (1+10^20)*frobSq B := by
  simp only [frobSq,mul_sum,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => by
    linarith only [sq_nonneg (A i k-10^20*B i k)]

theorem maps {X : Point} (h : Tiny X) : Tiny (newton X) := by
  constructor
  · rw [gauge_iff]
    intro i k hi
    simp [newton,reduced,not_lt.mpr hi,(gauge_iff X).mp h.1 i k hi]
  · have e := sum_bound (newton X-newton seed) (newton seed-seed)
    rw [sub_add_sub_cancel] at e
    have s : frobSq (newton seed-seed : Point) = stepSize^2*frobSq (reduced seed) := by
      simp only [newton,frobSq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    rw [s,stepSize] at e
    linarith only [e,contraction h.wide seed_tiny.wide,reduced_seed,h.2]

theorem compact : IsCompact {X | Tiny X} := by
  have closed : IsClosed {X | Tiny X} := by
    unfold Tiny Gauge
    simp only [Set.ofPred_and]
    repeat' first
    | apply IsClosed.inter
    | apply isClosed_eq _ continuous_const
    | apply isClosed_le _ continuous_const
    all_goals try simp only [frobSq,Pi.sub_apply]
    all_goals fun_prop
  refine (isCompact_Icc (a := fun i k => seed i k - 1) (b := fun i k => seed i k + 1)).of_isClosed_subset closed ?_
  intro X hx
  have h : Tiny X := hx
  constructor <;> intro i k <;>
    have hi := (coordinate (X-seed) i k).trans h.2 <;>
    simp only [Pi.sub_apply] at hi <;> nlinarith only [hi]

theorem continuous_grad {X : Point} (h : Tiny X) : ContinuousAt reduced X := by
  have hf := near_free h.wide.near
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro k
  simp only [reduced]
  split_ifs
  · unfold grad
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro j _
    by_cases hij : i = j
    · subst j; simp
    change ContinuousAt (fun Z : Point => 2 * Pure3DSubclusters.slope (sqDist Z i j) * (Z i k-Z j k)) X
    have hn : sqDist X i j ≠ 0 := (hf i j hij).ne'
    have hq : ContinuousAt (fun A : Point => sqDist A i j) X := by unfold sqDist; fun_prop
    have hv := hq.inv₀ hn
    unfold Pure3DSubclusters.slope
    fun_prop
  · exact continuousAt_const

theorem exists_fixed : ∃ X, Tiny X ∧ newton X = X := by
  have hc : ContinuousOn (fun X => frobSq (newton X-X : Point)) {X | Tiny X} := by
    intro X hx
    apply ContinuousAt.continuousWithinAt
    have ht : ContinuousAt newton X :=
      continuousAt_id.fun_sub ((continuous_grad hx).const_smul stepSize)
    have hnorm : Continuous (fun D : Point => frobSq D) := by
      simp only [frobSq]
      fun_prop
    exact hnorm.continuousAt.comp (ht.fun_sub continuousAt_id)
  obtain ⟨X,hX,hmin⟩ := compact.exists_isMinOn ⟨seed,seed_tiny⟩ hc
  refine ⟨X,hX,?_⟩
  have h : Tiny X := hX
  have m : frobSq (newton X-X : Point) ≤ frobSq (newton (newton X)-newton X : Point) :=
    hmin (maps h)
  by_contra ne
  linarith only [m,contraction (maps h).wide h.wide,length_pos (sub_ne_zero.mpr ne)]

end
end Pure3DLJ8.Rigidity
