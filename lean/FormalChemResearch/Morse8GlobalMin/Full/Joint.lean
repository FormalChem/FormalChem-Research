module

public import FormalChemResearch.Morse8GlobalMin.Full.Physical

@[expose] public section


/-! Joint treatment of projected forces and the force covariance factors.
Products with the same normalized edge are collected before absolute values. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1300000

def chord (i j : Fin 8) : Pair := (min i j,max i j)

noncomputable def mixed (h x : Pair → ℝ) (c : Pair → Pair → ℝ) :=
  ∑ e, ∑ f, c e f*h e*x f

noncomputable def oneChannel (i j k : Fin 8) (r : Pair → ℝ) (e f : Pair) : ℝ :=
  if j = k then 0 else if e = chord i j then
    (if f = chord i k then r f else 0) - (if f = chord j k then r f else 0)
  else 0

private theorem channel_eq (i j k : Fin 8) (r h x : Pair → ℝ) :
    mixed h x (oneChannel i j k r) = h (chord i j) *
      (if j = k then 0 else r (chord i k)*x (chord i k) - r (chord j k)*x (chord j k)) := by
  by_cases hj : j = k
  · simp [mixed,oneChannel,hj]
  · simp [mixed,oneChannel,hj,ite_mul,sub_mul,Finset.sum_sub_distrib]
    ring

noncomputable def jointMatrix (w : Fin 8 → Fin 8 → ℝ) (r : Pair → ℝ) (e f : Pair) :=
  ∑ i, ∑ k, ∑ j, w i k * oneChannel i j k r e f

private theorem mixed_sum {ι : Type} [Fintype ι] (h x : Pair → ℝ) (F : ι → Pair → Pair → ℝ) :
    mixed h x (fun e f => ∑ i, F i e f) = ∑ i, mixed h x (F i) := by
  simp only [mixed,Finset.sum_mul]
  conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem mixed_add (h x : Pair → ℝ) (c d : Pair → Pair → ℝ) :
    mixed h x (fun e f => c e f + d e f) = mixed h x c + mixed h x d := by
  simp only [mixed,add_mul,Finset.sum_add_distrib]

private theorem mixed_mul (h x : Pair → ℝ) (c : Pair → Pair → ℝ) (w : ℝ) :
    mixed h x (fun e f => w*c e f) = w*mixed h x c := by
  simp only [mixed,Finset.mul_sum,mul_assoc]

noncomputable def remainder (X : Shape) (p : Pair → ℝ) (e : Pair) :=
  gamma X e.1 e.2 - p e

noncomputable def changeAlong (i j k : Fin 8) (r x : Pair → ℝ) :=
  if j = k then 0 else r (chord i k)*x (chord i k)-r (chord j k)*x (chord j k)

noncomputable def separatedProjection (X : Shape) (w : Fin 8 → Fin 8 → ℝ) (p r x : Pair → ℝ) :=
  ∑ i, ∑ k, ∑ j, w i k *
    (gamma X i j * (contrast X i j k-changeAlong i j k r x) +
     p (chord i j)*changeAlong i j k r x)

private theorem gamma_chord (X : Shape) (i j : Fin 8) :
    gamma X (chord i j).1 (chord i j).2 = gamma X i j := by
  rcases le_total i j with h|h
  · simp [chord,min_eq_left h,max_eq_right h]
  · have he : sqDist X j i = sqDist X i j := Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    simp [chord,min_eq_right h,max_eq_left h,gamma,MorseSeparationAndTransition.morseDistance,he]

theorem joint_projection (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    (w : Fin 8 → Fin 8 → ℝ) (p r x : Pair → ℝ) :
    separatedProjection X w p r x + mixed (remainder X p) x (jointMatrix w r) = 0 := by
  unfold jointMatrix separatedProjection
  simp only [mixed_sum,mixed_mul,channel_eq,remainder,gamma_chord,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  conv_rhs => rw [← mul_zero (w i k),← projected_force X hf hs i k,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold changeAlong; ring

noncomputable def errorCost (h : Pair → ℝ) (c : Pair → Pair → ℝ) :=
  ∑ e, (∑ f, |c e f|)*|h e|

theorem joint_force_error (h x : Pair → ℝ) (c : Pair → Pair → ℝ)
    (hx : ∀ f, |x f| ≤ 1) : |mixed h x c| ≤ errorCost h c := by
  unfold mixed errorCost
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (hx f)

noncomputable def crossMatrix (a : Pair → ℝ) (c : Pair → Pair → ℝ) (e f : Pair) :=
  -2*a e*c e f

noncomputable def covarianceRest (h x a b : Pair → ℝ) (c : Pair → Pair → ℝ) :=
  ∑ e, (-(a e)^2*(h e)^2 - 2*a e*b e*h e - (b e + ∑ f, c e f*x f)^2)

theorem force_covariance (h x a b : Pair → ℝ) (c : Pair → Pair → ℝ) :
    covarianceRest h x a b c + mixed h x (crossMatrix a c) =
      -∑ e, (a e*h e + b e + ∑ f, c e f*x f)^2 := by
  unfold covarianceRest mixed crossMatrix
  rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : (∑ f, -2*a e*c e f*h e*x f) = (-2*a e*h e)*∑ f, c e f*x f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem joint_floor (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    (w : Fin 8 → Fin 8 → ℝ) (p r x : Pair → ℝ) (hx : ∀ f, |x f| ≤ 1)
    {ι : Type} [Fintype ι] (a b : ι → Pair → ℝ) (c : ι → Pair → Pair → ℝ) :
    separatedProjection X w p r x +
        (∑ k, covarianceRest (remainder X p) x (a k) (b k) (c k)) -
        errorCost (remainder X p) (fun e f =>
          jointMatrix w r e f + ∑ k, crossMatrix (a k) (c k) e f) ≤ 0 := by
  have hj := joint_projection X hf hs w p r x
  have hv := joint_force_error (remainder X p) x (fun e f =>
    jointMatrix w r e f + ∑ k, crossMatrix (a k) (c k) e f) hx
  rw [mixed_add,mixed_sum,abs_le] at hv
  have hh := Finset.sum_nonpos (s := Finset.univ) (fun k _ =>
    (force_covariance (remainder X p) x (a k) (b k) (c k)).trans_le
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rw [Finset.sum_add_distrib] at hh
  linarith only [hh,hj,hv.1]


theorem mixed_permute (h x : Pair → ℝ) (c : Pair → Pair → ℝ) (π : Equiv.Perm Pair) :
    mixed (h ∘ π) (x ∘ π) c = mixed h x (fun e f => c (π.symm e) (π.symm f)) := by
  unfold mixed
  rw [← Equiv.sum_comp π (fun e => ∑ f, c (π.symm e) (π.symm f)*h e*x f)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp π (fun f => c (π.symm (π e)) (π.symm f)*h (π e)*x f)]
  simp

/-- The error matrix is averaged first. Cancellations between different
members of the stabilizer are thus retained in the absolute-value bound. -/
theorem orbit_joint_error {ι : Type} [Fintype ι] [Nonempty ι]
    (π : ι → Equiv.Perm Pair) (h x : Pair → ℝ) (c : Pair → Pair → ℝ)
    (hx : ∀ f, |x f| ≤ 1) :
    |(∑ i, mixed (h ∘ π i) (x ∘ π i) c)/(Fintype.card ι:ℝ)| ≤
    errorCost h (fun e f =>
      (∑ i, c ((π i).symm e) ((π i).symm f))/(Fintype.card ι:ℝ)) := by
  have eq : (∑ i, mixed (h ∘ π i) (x ∘ π i) c)/(Fintype.card ι:ℝ) =
      mixed h x (fun e f => (∑ i, c ((π i).symm e) ((π i).symm f))/(Fintype.card ι:ℝ)) := by
    simp only [mixed_permute,div_eq_inv_mul,mixed_mul,mixed_sum]
  rw [eq]
  exact joint_force_error _ _ _ hx

theorem two_sign_floor {A B h l : ℝ} (hp : l ≤ A+B*h) (hn : l ≤ A-B*h)
    : l ≤ A-B*|h| := by
  rcases le_total 0 h with he|he
  · rwa [abs_of_nonneg he]
  · rw [abs_of_nonpos he]
    linarith only [hp]

end Morse8
