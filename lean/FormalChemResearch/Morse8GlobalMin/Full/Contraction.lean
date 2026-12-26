module

public import FormalChemResearch.Morse8GlobalMin.Full.Orbit

@[expose] public section


/-! A fixed preconditioner on the invariant subspace of the force.
Enclose the entire secant matrix, including off-diagonal terms, before
taking row sums. This gives a contraction in the maximum norm. -/

namespace Morse8
open MorseSeparationAndTransition Metric
open scoped NNReal
set_option maxHeartbeats 1500000

abbrev Profile := Orbit → Radial

noncomputable def profileOK (b : Window) (p : Profile) : Bool :=
  decide (∀ k, (p k).ok (orbitBox b k) = true)

private theorem gamma_bound {b : Window} {p : Profile} {x : Params}
    (hp : profileOK b p = true) (hx : InWindow b x) (k : Orbit) :
    (p k).force.holds (morseGamma 3 (Real.sqrt (orbitQ x k))) := by
  have ok := of_decide_eq_true hp k
  obtain ⟨_,hr,hu⟩ := (p k).encloses ok (orbit_bound hx k)
  exact (p k).force_bound (of_decide_eq_true ok).1 hr hu

theorem profile_free {b : Window} {p : Profile} {x : Params}
    (hp : profileOK b p = true) (hx : InWindow b x) :
    GeneralSoundnessKernel.CollisionFree (model x) := by
  intro i j he
  rw [model_distance x i j he]
  exact ((p _).encloses (of_decide_eq_true hp _) (orbit_bound hx _)).1

private theorem axis_diff (x y : Params) (k : Orbit) (i : Fin 4) :
    axis x k i - axis y k i = ∑ j, (form k i j:ℝ)*(x j-y j) := by
  simp only [axis, mul_sub, Finset.sum_sub_distrib]

private theorem mixed (x y : Params) (k : Orbit) :
    (∑ j, axis x k j * y j) = ∑ j, axis y k j * x j := by
  have sym : ∀ k i j, form k i j = form k j i := by decide +kernel
  simp only [axis, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym k j i]; ring

private theorem orbit_diff (x y : Params) (k : Orbit) :
    orbitQ x k - orbitQ y k =
      ∑ j, (factor k:ℝ)*(axis x k j + axis y k j)*(x j-y j) := by
  simp only [orbitQ,mul_assoc,← Finset.mul_sum,add_mul,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [mixed x y]
  ring

def jacBox (b : Window) (p : Profile) (i j : Fin 4) : Band :=
  bandSum fun k => (p k).force*exactBand (form k i j) +
    (p k).slope*axisBox b k i*(exactBand (factor k)*(axisBox b k j+axisBox b k j))

private theorem force_diff {x y : Params} {b : Window} {p : Profile}
    (hp : profileOK b p = true) (hx : InWindow b x) (hy : InWindow b y) :
    ∃ J : Fin 4 → Fin 4 → ℝ, (∀ i j, (jacBox b p i j).holds (J i j)) ∧
      ∀ i, orbitForce x i - orbitForce y i = ∑ j, J i j * (x j-y j) := by
  choose t ht he using fun k => (p k).secant (of_decide_eq_true hp k) (orbit_bound hx k)
    (orbit_bound hy k)
  let g := fun k => morseGamma 3 (Real.sqrt (orbitQ x k))
  refine ⟨fun i j => ∑ k, (g k*(form k i j:ℝ) + t k*axis y k i*
    ((factor k:ℝ)*(axis x k j+axis y k j))),?_,?_⟩
  · intro i j
    exact sum_holds fun k => ((gamma_bound hp hx k).mul (exact_holds _)).add
      (((ht k).mul (axis_bound hy k i)).mul
        ((exact_holds _).mul ((axis_bound hx k j).add (axis_bound hy k j))))
  intro i
  unfold orbitForce forceSum
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 4))]
  apply Finset.sum_congr rfl
  intro k _
  simp only [add_mul,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum]
  have h := he k
  rw [orbit_diff] at h
  simp only [mul_assoc,← Finset.mul_sum,add_mul,Finset.sum_add_distrib] at h
  rw [← axis_diff]
  unfold g
  linear_combination axis y k i * h

noncomputable def correction (f : Params) (i : Fin 4) : ℝ :=
  (f i - if i = 2 then f 1*(1/3) else 0)*(1/10)

noncomputable def step (x : Params) : Params := fun i => x i + correction (orbitForce x) i

def corrBox (b : Window) (i : Fin 4) : Band :=
  (b i - if i = 2 then b 1*exactBand (1/3) else exactBand 0)*exactBand (1/10)

private theorem correction_bound {f : Params} {b : Window} (h : InWindow b f) (i : Fin 4) :
    (corrBox b i).holds (correction f i) := by
  have he : (if i = 2 then b 1*exactBand (1/3) else exactBand 0).holds
      (if i = 2 then f 1*(1/3) else 0) := by
    split
    · simpa using (h 1).mul (exact_holds (1/3))
    · simpa using exact_holds 0
  simpa [corrBox,correction] using ((h i).sub he).mul (exact_holds (1/10))

def stepBox (b : Window) (p : Profile) (i j : Fin 4) :=
  exactBand (if i = j then 1 else 0) + corrBox (fun k => jacBox b p k j) i

def rowCheck (b : Window) (p : Profile) (i : Fin 4) : Bool :=
  decide ((∑ j, (stepBox b p i j).mag) ≤ 9/10)

private theorem step_lipschitz {x y : Params} {b : Window} {p : Profile}
    (hp : profileOK b p = true) (hr : ∀ i, rowCheck b p i = true)
    (hx : InWindow b x) (hy : InWindow b y) : dist (step x) (step y) ≤ 9/10 * dist x y := by
  obtain ⟨J,hJ,he⟩ := force_diff hp hx hy
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  let v (j : Fin 4) : ℝ := (if i = j then 1 else 0) + correction (fun k => J k j) i
  have eq : step x i - step y i = ∑ j, v j * (x j-y j) := by
    simp only [step,v,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,correction]
    have hi := he i
    have hj := he 1
    simp only [Fin.sum_univ_succ] at hi hj ⊢
    split
    · linear_combination hi / 10 - hj / 30
    · linear_combination hi / 10
  rw [Real.dist_eq,eq]
  have hm : (∑ j, ((stepBox b p i j).mag:ℝ)) ≤ 9/10 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true (hr i))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hm dist_nonneg))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h : (stepBox b p i j).holds (v j) := by
    simpa [stepBox,v,apply_ite (fun a : ℚ => (a:ℝ))] using (exact_holds (if i = j then 1 else 0)).add
      (correction_bound (b := fun k => jacBox b p k j) (f := fun k => J k j) (fun k => hJ k j) i)
  rw [abs_mul]
  have hd := dist_le_pi_dist x y j
  rw [Real.dist_eq] at hd
  exact mul_le_mul h.bound hd (abs_nonneg _) ((abs_nonneg _).trans h.bound)

def around (c : Fin 4 → ℚ) (r : ℚ) : Window := fun i => ⟨c i-r,c i+r⟩

def residualCheck (c : Fin 4 → ℚ) (r : ℚ) (p : Profile) : Bool :=
  let b := around c 0
  let f := fun i => bandSum fun k => (p k).force*axisBox b k i
  decide (∀ i, (corrBox f i).mag ≤ r/10)

private theorem ball_window (c : Fin 4 → ℚ) (r : ℚ) {x : Params}
    (h : x ∈ closedBall (fun i => (c i:ℝ)) (r:ℝ)) : InWindow (around c r) x := by
  intro i
  have hd := (dist_le_pi_dist x (fun j => (c j:ℝ)) i).trans (mem_closedBall.mp h)
  rw [Real.dist_eq,abs_le] at hd
  simp only [around,Band.holds,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith

theorem contraction_root (c : Fin 4 → ℚ) (r : ℚ) (p t : Profile) (hr : 0 ≤ r)
    (hp : profileOK (around c r) p = true) (ht : profileOK (around c 0) t = true)
    (hl : ∀ i, rowCheck (around c r) p i = true) (hf : residualCheck c r t = true) :
    ∃ x, InWindow (around c r) x ∧ orbitForce x = 0 := by
  let z : Params := fun i => c i
  let S := closedBall z (r:ℝ)
  have hr' : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have hz : z ∈ S := mem_closedBall_self hr'
  have h0 : InWindow (around c 0) z := by simp [InWindow,around,z,Band.holds]
  have hb : dist (step z) z ≤ (r:ℝ)/10 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq,step,add_sub_cancel_left]
    let f := fun j => bandSum fun k => (t k).force*axisBox (around c 0) k j
    have hv : InWindow f (orbitForce z) :=
      by
        intro j
        unfold orbitForce forceSum f
        exact sum_holds fun k => (gamma_bound ht h0 k).mul (axis_bound h0 k j)
    exact (correction_bound hv i).bound.trans (by
      simpa using (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hf i))
  have hs : Set.MapsTo step S S := by
    intro x hx
    have h := step_lipschitz hp hl (ball_window c r hx) (ball_window c r hz)
    exact mem_closedBall.mpr ((dist_triangle _ (step z) _).trans (by linarith [mem_closedBall.mp hx]))
  have hc : ContractingWith (9/10:ℝ≥0) (hs.restrict step S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step x.val) (step y.val) ≤ ((9/10:ℝ≥0):ℝ) * dist x.val y.val
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using
      step_lipschitz hp hl (ball_window c r x.property) (ball_window c r y.property)
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hs hc hz
    (edist_ne_top _ _)
  have h (i : Fin 4) := congrFun (show step x = x from he) i
  simp only [step,correction] at h
  refine ⟨x,ball_window c r hx,funext fun i => ?_⟩
  have hh := h 1
  norm_num at hh
  have hi := h i
  split at hi <;> change orbitForce x i = 0 <;> linarith

end Morse8
