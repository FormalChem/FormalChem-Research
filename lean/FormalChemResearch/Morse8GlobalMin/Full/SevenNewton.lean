module

public import FormalChemResearch.Morse8GlobalMin.Full.OrbitCells

@[expose] public section


/-! A posteriori error estimates in all 21 squared distances. Rows of the
preconditioner combine physical stationarity equations. No local existence
hypothesis or symmetry of the minimizing configuration is needed. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 2500000

def edgeSum (v : Edge7 → Band) : Band :=
  ⟨∑ e ∈ unorderedPairs 7, (v e).lo,∑ e ∈ unorderedPairs 7, (v e).hi⟩

theorem edgeSum_holds {b : Edge7 → Band} {v : Edge7 → ℝ}
    (h : ∀ e ∈ unorderedPairs 7, (b e).holds (v e)) :
    (edgeSum b).holds (∑ e ∈ unorderedPairs 7, v e) := by
  simp only [edgeSum,Band.holds,Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun e he => (h e he).1,Finset.sum_le_sum fun e he => (h e he).2⟩

structure NewtonData where
  window : Intervals 7
  point : Edge7 → ℚ
  broad : Edge7 → Radial
  narrow : Edge7 → Radial
  proj : Edge7 → Projection 7
  scale : ℚ
  tol : ℚ

namespace NewtonData
variable (d : NewtonData)

def sqBox (e : Edge7) : Band :=
  ⟨radiusQ (d.window e).lo ^ 2, radiusQ (d.window e).hi ^ 2⟩

noncomputable def valid := decide (0 < d.scale ∧ 0 < d.tol ∧ ∀ e ∈ unorderedPairs 7,
  0 ≤ (d.window e).lo ∧ (d.sqBox e).lo ≤ d.point e ∧ d.point e ≤ (d.sqBox e).hi ∧
  (d.broad e).ok (d.sqBox e) = true ∧ (d.narrow e).ok (exactBand (d.point e)) = true)

def coeff (i e : Edge7) : ℚ :=
  ∑ f ∈ unorderedPairs 7, (forceEntry (d.proj i) e f : ℚ)*d.point f

def centreError (i : Edge7) : Band :=
  edgeSum fun e => (d.narrow e).force * exactBand (d.coeff i e)

def jac (i e : Edge7) : Band :=
  (d.broad e).slope * exactBand (d.coeff i e) +
  edgeSum fun f => (d.broad f).force * exactBand (forceEntry (d.proj i) f e)

def diag (i e : Edge7) : ℚ := if i = e then d.scale else 0

def checkRow (i : Edge7) := decide ((∀ j, ∑ k, d.proj i j k = 0) ∧
  (d.centreError i).mag ≤ d.scale*d.tol/3 ∧
  (∑ e ∈ unorderedPairs 7, (exactBand (d.diag i e)-d.jac i e).mag) ≤ 2*d.scale/3)

private theorem domain (ok : d.valid = true) {X : Septet} (hx : InCell X d.window)
    (e : Edge7) (he : e ∈ unorderedPairs 7) :
    (d.sqBox e).holds (q7 X e) ∧ (d.sqBox e).holds (d.point e) := by
  obtain ⟨hp,hl,hu,_⟩ := (of_decide_eq_true ok).2.2 e he
  have h := hx e he
  have h₀ : 0 ≤ fp (d.window e).lo := le_trans (by simp [fp]) (fp_mono hp)
  have hh := And.intro (pow_le_pow_left₀ h₀ h.1 2) (pow_le_pow_left₀ (h₀.trans h.1) h.2 2)
  rw [dist_sq] at hh
  refine ⟨?_,by exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩⟩
  simpa only [Band.holds,sqBox,radiusQ,Rat.cast_pow,Rat.cast_div,Rat.cast_intCast,fp,q7] using hh

noncomputable def g (q : ℝ) := morseGamma 3 (Real.sqrt q)

private theorem row_error (ok : d.valid = true) {X : Septet} (h : SevenCase 2380 X)
    (hx : InCell X d.window) (i : Edge7) (hi : i ∈ unorderedPairs 7)
    (test : d.checkRow i = true) (B : ℝ) (hp : 0 ≤ B)
    (big : ∀ e ∈ unorderedPairs 7, |q7 X e - d.point e| ≤ B) :
    (d.scale:ℝ)*|q7 X i - d.point i| ≤ d.scale*d.tol/3 + 2*d.scale/3*B := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true test
  have h₁ (e) (he : e ∈ unorderedPairs 7) := ((of_decide_eq_true ok).2.2 e he).2.2.2.1
  have h₂ (e) (he : e ∈ unorderedPairs 7) := ((of_decide_eq_true ok).2.2 e he).2.2.2.2
  have sec (e : Edge7) : ∃ t, e ∈ unorderedPairs 7 →
      (d.broad e).slope.holds t ∧ g (q7 X e) - g (d.point e) = t * (q7 X e - d.point e) := by
    by_cases he : e ∈ unorderedPairs 7
    · obtain ⟨t,ht⟩ := (d.broad e).secant (h₁ e he) (d.domain ok hx e he).1 (d.domain ok hx e he).2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose t ht using sec
  let F := fun e f => (forceEntry (d.proj i) e f:ℝ)
  let dx := fun e => q7 X e - d.point e
  let J := fun e => t e*(d.coeff i e:ℝ) + ∑ f ∈ unorderedPairs 7, g (q7 X f)*F f e
  let R := ∑ e ∈ unorderedPairs 7, g (d.point e)*(d.coeff i e:ℝ)
  have hr : |R| ≤ d.scale*d.tol/3 := by
    have hu : (d.centreError i).holds R := by
      apply edgeSum_holds
      intro e he
      obtain ⟨_,hr,hu⟩ := (d.narrow e).encloses (h₂ e he) (exact_holds _)
      exact ((d.narrow e).force_bound (of_decide_eq_true (h₂ e he)).1 hr hu).mul (exact_holds _)
    exact hu.bound.trans (by exact_mod_cast hb)
  have hj (e) (he : e ∈ unorderedPairs 7) : (d.jac i e).holds (J e) := by
    refine (((ht e he).1).mul (exact_holds _)).add (edgeSum_holds fun f hf => ?_)
    obtain ⟨_,hr,hu⟩ := (d.broad f).encloses (h₁ f hf) (d.domain ok hx f hf).1
    refine ((d.broad f).force_bound (of_decide_eq_true (h₁ f hf)).1 hr hu).mul ?_
    simpa only [Rat.cast_intCast,F] using exact_holds (forceEntry (d.proj i) f e)
  have hz : R + ∑ e ∈ unorderedPairs 7, J e*dx e = 0 := by
    refine Eq.trans ?_ (force_matrix_zero _ ha X h.minimum.1 h.stationary)
    simp only [J,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun e f => g (q7 X f)*F f e*dx e)]
    unfold R
    rw [← add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have heq : g (d.point e)*(d.coeff i e:ℝ) + t e*(d.coeff i e:ℝ)*dx e =
        g (q7 X e)*(d.coeff i e:ℝ) := by
      unfold dx
      linear_combination -(d.coeff i e:ℝ) * (ht e he).2
    rw [heq]
    simp only [coeff,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    change g (q7 X e)*(F e f*(d.point f:ℝ)) + g (q7 X e)*F e f*(q7 X f-d.point f) =
      F e f*g (q7 X e)*q7 X f
    ring
  have hd : ∑ e ∈ unorderedPairs 7, (d.diag i e:ℝ)*dx e = d.scale*dx i := by
    simp [diag,apply_ite Rat.cast,ite_mul,hi]
  have hs : |∑ e ∈ unorderedPairs 7, ((d.diag i e:ℝ)-J e)*dx e| ≤ 2*d.scale/3*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hc'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' hp)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [abs_mul]
    exact mul_le_mul (((exact_holds _).sub (hj e he)).bound) (big e he)
      (abs_nonneg _) (le_trans (abs_nonneg _) ((exact_holds _).sub (hj e he)).bound)
  rw [show (d.scale:ℝ)*|q7 X i-d.point i| = |(d.scale:ℝ)*dx i| by
    rw [abs_mul,abs_of_pos (show 0 < (d.scale:ℝ) by exact_mod_cast (of_decide_eq_true ok).1)]]
  have heq : (d.scale:ℝ)*dx i = -R + ∑ e ∈ unorderedPairs 7, ((d.diag i e:ℝ)-J e)*dx e := by
    simp only [sub_mul,Finset.sum_sub_distrib,hd]
    linarith only [hz]
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [abs_neg] using hr) hs)

theorem localize (ok : d.valid = true) (rows : ∀ i ∈ unorderedPairs 7, d.checkRow i = true)
    {X : Septet} (h : SevenCase 2380 X) (hx : InCell X d.window)
    (e : Edge7) (he : e ∈ unorderedPairs 7) :
    |q7 X e - d.point e| ≤ (d.tol:ℝ) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (unorderedPairs 7) (fun p => |q7 X p-d.point p|) ⟨e,he⟩
  have hp : 0 < (d.scale:ℝ) := by exact_mod_cast (of_decide_eq_true ok).1
  have hb := d.row_error ok h hx i hi (rows i hi) _ (abs_nonneg _) hm
  exact (hm e he).trans (le_of_mul_le_mul_left (by linarith only [hb]) hp)

end NewtonData
end Morse8
