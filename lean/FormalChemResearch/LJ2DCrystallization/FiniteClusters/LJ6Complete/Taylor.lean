module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Unique

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_tangent {a x c : ℝ} (p : 0 < a) (r : 0 < x)
    (h : ∀ z : ℝ, min a x ≤ z → -2*c ≤ 42/z^8-24/z^5) :
    ljPair a + Curvature.g a*(x-a)-c*(x-a)^2 ≤ ljPair x := by
  let f := fun z : ℝ => ljPair z+c*z^2
  have d (z : ℝ) (hz : 0 < z) : HasDerivAt f (Curvature.g z + 2*c*z) z := by
    convert (Curvature.first hz).add (((hasDerivAt_id' z).pow 2).const_mul c) using 1
    ring
  have mono : MonotoneOn (deriv f) (Set.Ici (min a x)) := by
    have dd (z : ℝ) (hz : min a x ≤ z) :
        HasDerivAt (deriv f) (42/z^8-24/z^5+2*c) z := by
      have pos := (lt_min p r).trans_le hz
      have m : HasDerivAt (fun t => Curvature.g t+2*c*t) (42/z^8-24/z^5+2*c) z := by
        simpa [Pi.add_def] using (Curvature.second pos).add ((hasDerivAt_id' z).const_mul (2*c))
      apply m.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds pos] with t ht using (d t ht).deriv
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z hz => (dd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (dd z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have m : min a x ≤ z := interior_subset hz
      rw [(dd z m).deriv]
      linarith [h z m]
  have e (u v : ℝ) (l : min a x ≤ u) (m : u < v) :
      ∃ z ∈ Set.Ioo u v, deriv f z * (v-u) = f v-f u := by
    have diff : DifferentiableOn ℝ f (Set.Icc u v) :=
      fun t ht => (d t ((lt_min p r).trans_le (l.trans ht.1))).differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,eq⟩ := exists_deriv_eq_slope f m diff.continuousOn (diff.mono Set.Ioo_subset_Icc_self)
    exact ⟨z,hz,(eq_div_iff (sub_pos.mpr m).ne').mp eq⟩
  have b := (d a p).deriv
  rcases lt_trichotomy a x with t|t|t
  · obtain ⟨z,hz,eq⟩ := e a x (min_le_left a x) t
    have w := mono (min_le_left a x) ((min_le_left a x).trans hz.1.le) hz.1.le
    unfold f at eq b w
    linarith only [eq,mul_le_mul_of_nonneg_right (b.ge.trans w) (sub_nonneg.mpr t.le)]
  · simp [t]
  · obtain ⟨z,hz,eq⟩ := e x a (min_le_right _ _) t
    have w := mono ((min_le_right a x).trans hz.1.le) (min_le_left a x) hz.2.le
    unfold f at eq b w
    linarith only [eq,mul_le_mul_of_nonneg_right (w.trans b.le) (sub_nonneg.mpr t.le)]


theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_weakTaylor {a x : ℝ} (ha : 268/100 ≤ a) (hx : 268/100 ≤ x) :
    ljPair a + Curvature.g a*(x-a) - 8/100*(x-a)^2 ≤ ljPair x := by
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_tangent (by linarith) (by linarith)
  intro z hz
  have l : 268/100 ≤ z := le_trans (le_min ha hx) hz
  have p : 0 < z := by linarith
  field_simp
  rcases le_total z (273/100) with t|t
  · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 5)
      (pow_nonneg p.le 3),pow_le_pow_left₀ p.le t 3]
  · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) t 5)
      (pow_nonneg p.le 3),pow_nonneg p.le 3]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_strongTaylor {a x : ℝ} (ha : a ∈ Set.Icc (98/100:ℝ) (1001/1000))
    (hx : x ∈ Set.Icc (936/1000:ℝ) (1064/1000)) :
    ljPair a + Curvature.g a*(x-a) + 6*(x-a)^2 ≤ ljPair x := by
  obtain ⟨la,ua⟩ := ha
  obtain ⟨lx,ux⟩ := hx
  have p : 0 < x := by linarith
  have q : 0 < a := by linarith
  let A := (x^2+x*a+a^2)/(x^3*a^3)
  let B := (3*x^2+2*x*a+a^2)/(x^3*a^4)
  have e : ljPair x - ljPair a - Curvature.g a*(x-a) =
      (A^2+2*(a⁻¹^3-1)*B)*(x-a)^2 := by
    unfold A B ljPair Curvature.g
    field_simp
    ring
  have u : 5/2 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    have t := mul_le_mul ux ua q.le (by norm_num)
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos p q).le t 2) (mul_pos p q).le
    linarith only [h,sq_nonneg (x-a),mul_pos p q]
  have v : B ≤ 12 := by
    unfold B
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ p.le ux 2,pow_le_pow_left₀ q.le ua 2,
      mul_le_mul ux ua q.le (by norm_num),mul_le_mul (pow_le_pow_left₀ (by norm_num) lx 3)
        (pow_le_pow_left₀ (by norm_num) la 4) (by norm_num) (by positivity)]
  have w : 995/1000 ≤ a⁻¹^3 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ q.le ua 3]
  have m : 6 ≤ A^2+2*(a⁻¹^3-1)*B := by
    linarith only [v,pow_le_pow_left₀ (by norm_num) u 2,
      mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ B by unfold B; positivity)]
  linarith only [e,mul_le_mul_of_nonneg_right m (sq_nonneg (x-a))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_roundSlope {a x b k c : ℝ} (hb : b+1/10^11 ≤ ljPair a)
    (hk : |Curvature.g a-k| ≤ 1/10^8)
    (t : ljPair a + Curvature.g a*(x-a) + c*(x-a)^2 ≤ ljPair x) :
    b + k*(x-a)+(c-1/1000)*(x-a)^2 ≤ ljPair x := by
  have e := sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2
  linarith only [e,t,hb,sq_nonneg (x-a+500*(Curvature.g a-k))]

theorem weakStep {a x b k : ℝ} (ha : 268/100 ≤ a) (hx : 268/100 ≤ x)
    (hb : b+1/10^11 ≤ ljPair a) (hk : |Curvature.g a-k| ≤ 1/10^8) :
    b+k*(x-a)-81/1000*(x-a)^2 ≤ ljPair x := by
  have t := _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_roundSlope (x:=x) (c:=-8/100) hb hk (by linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_weakTaylor ha hx])
  linarith only [t]

theorem strongStep {a x b k : ℝ} (ha : a ∈ Set.Icc (98/100:ℝ) (1001/1000))
    (hx : x ∈ Set.Icc (936/1000:ℝ) (1064/1000))
    (hb : b+1/10^11 ≤ ljPair a) (hk : |Curvature.g a-k| ≤ 1/10^8) :
    b+k*(x-a)+5999/1000*(x-a)^2 ≤ ljPair x := by
  linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_roundSlope hb hk (_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Taylor_strongTaylor ha hx)]




def lowerTerm (b k c m p q : ℝ) := b + k*(2*p+q) + c*p^2 - m*q

theorem shortTerm {a b k p q x : ℝ} (ha : a ∈ Set.Icc (98/100:ℝ) (1001/1000))
    (hx : x ∈ Set.Icc (936/1000:ℝ) (1064/1000))
    (hb : b+1/10^11 ≤ ljPair a) (hk : |Curvature.g a-k| ≤ 1/10^8)
    (hq : q ≤ 2*(12/100)^2) (pq : 0 ≤ q) (he : x-a = 2*p+q) :
    lowerTerm b k (179/10) (52/100) p q ≤ ljPair x := by
  have t := strongStep ha hx hb hk
  rw [he] at t
  unfold lowerTerm
  linarith only [t,sq_nonneg (p+2*q),sq_nonneg p,pq,mul_le_mul_of_nonneg_right hq pq]

theorem longTerm {a b k p q x : ℝ} (ha : 268/100 ≤ a) (hx : 268/100 ≤ x)
    (hb : b+1/10^11 ≤ ljPair a) (hk : |Curvature.g a-k| ≤ 1/10^8)
    (hq : q ≤ 2*(12/100)^2) (pq : 0 ≤ q) (he : x-a = 2*p+q) :
    lowerTerm b k (-4/10) (15/1000) p q ≤ ljPair x := by
  have t := weakStep ha hx hb hk
  rw [he] at t
  unfold lowerTerm
  linarith only [t,sq_nonneg (2*p-5*q),sq_nonneg p,pq,mul_le_mul_of_nonneg_right hq pq]


end
end MorseAnd2DLJ.Six
