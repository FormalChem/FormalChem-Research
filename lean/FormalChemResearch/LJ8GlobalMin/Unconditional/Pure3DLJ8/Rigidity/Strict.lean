module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Gradient
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.OuterFrame

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxHeartbeats 5000000

theorem column (X : Point) (i : Fin 3) : ∑ a, X a i ^ 2 ≤ frobSq X :=
  sum_le_sum fun a _ => single_le_sum (f := fun j => X a j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem mixed {X : Point} (hx : Near X) (D : Point) (i j : Fin 3) :
    (∑ a, D a i * ((X-frame) a j)) ^ 2 ≤ frobSq D * (1/10^10) :=
  (sum_mul_sq_le_sq_mul_sq _ (fun a => D a i) (fun a => (X-frame) a j)).trans
    (mul_le_mul (column D i) ((column _ j).trans hx)
      (sum_nonneg fun _ _ => sq_nonneg _) (length_nonneg _))

theorem moment_bound {X : Point} (hx : Near X) (D : Point) (i j : Fin 3)
    (h : moment D X i j = 0) : moment D frame i j ^ 2 ≤ frobSq D / 10^9 := by
  let u := ∑ a, D a i * ((X-frame) a j)
  let v := ∑ a, D a j * ((X-frame) a i)
  have hm : moment D frame i j = v-u := by
    rw [← sub_zero (moment D frame i j),← h]
    unfold v u moment
    simp only [← sum_sub_distrib,Pi.sub_apply]
    exact sum_congr rfl fun a _ => by ring
  rw [hm]
  have a : u^2 ≤ frobSq D * (1/10^10) := mixed hx D i j
  have b : v^2 ≤ frobSq D * (1/10^10) := mixed hx D j i
  linarith only [a,b,sq_nonneg (u+v),length_nonneg D]

theorem strict_growth {X : Point} (hx : Near X) (hs : Stationary X)
    (D : Point) (hr : centered D) (h0 : moment D X 1 2 = 0)
    (h1 : moment D X 2 0 = 0) (h2 : moment D X 0 1 = 0)
    (hd : frobNorm D ≤ 1/25) (ne : D ≠ 0) :
    ljEnergy X < ljEnergy (X + D) := by
  have hpen : penalty D < frobSq D / 4 := by
    rw [penalty,hr 0,hr 1,hr 2]
    linarith only [moment_bound hx D _ _ h0,moment_bound hx D _ _ h1,
      moment_bound hx D _ _ h2,length_pos ne]
  have hd' : 2*frobSq D ≤ budget false := by
    have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    rw [Real.sq_sqrt (length_nonneg _)] at b
    norm_num [budget]
    linarith only [b]
  have h := sum_le_sum (s := unorderedPairs 8) fun p hp => support hx false hd' p hp
  rw [sum_add_distrib,sum_add_distrib] at h
  have e : work X D = 0 := (derivative (near_free hx) D).unique (hs D)
  change ljEnergy X + work X D + (∑ p ∈ unorderedPairs 8, form outer D p) ≤ ljEnergy (X+D) at h
  linarith only [outer_frame D,hpen,h,e]

end
end Pure3DLJ8.Rigidity
