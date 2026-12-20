import Stage7CClosure.PhaseBudget
import Stage7CClosure.PhaseMassProof
import Stage7CClosure.Interior

noncomputable section
namespace Stage7C.Phase.Mass
open PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem up_one : Up 1 D := by simpa only [Dyad.val,div_self dpos.ne'] using exact_up D

theorem height_eq (b : ℕ) : Dyad.val (height b) = 3/2*(scale b:ℝ) := by
  norm_num [height,Dyad.val,D,scale]
  ring

variable {u : ℝ} {h : ℕ}

theorem singleE_up (he : 3/2*u = Dyad.val h) :
    Up (s6EnvHermiteContact certificate u) (singleE h) := by
  rw [s6EnvHermiteContact,Finset.sum_comm,he]
  unfold singleE
  apply Up.sum
  intro i
  rw [Finset.sum_comm]
  have h₁ := ((single_up i).mul (pref_up i)).mul (up_one.add (exact_up h).three)
  refine Eq.mp (congrArg (fun v => Up v _) ?_) h₁
  simp only [single,electric,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_right_comm _ (s6PolyBound _),mul_right_comm _ (s6PolyBound _)]
  rfl

theorem pairedE_up (he : 3/2*u = Dyad.val h) (hp : 0 < Dyad.val h) :
    Up (s6EnvHermiteLinear certificate u) (pairedE h) := by
  rw [s6EnvHermiteLinear,Finset.sum_comm,he]
  unfold pairedE
  apply Up.sum
  intro i
  rw [Finset.sum_comm]
  apply Up.sum
  intro j
  have h₁ := (pair_up i j).mul (min_pref i j hp)
  refine Eq.mp (congrArg (fun v => Up v _) ?_) h₁
  rw [Finset.sum_comm (f := fun b => fun k => ∑ l : Fin 7,
    cBlockEnvWeight (certificate.E b) (some (i,k)) (some (j,l)) *
    s6Pi32 (min (certificate.p i) (certificate.p j * Dyad.val h^2)) *
      s6PolyBound (k.val+l.val))]
  simp only [pair,electric,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_right_comm _ (s6PolyBound _)]
  rfl

theorem denom : Lo (4*Real.pi) (4*piLo) := by
  unfold Lo Dyad.val
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left pi_le (by norm_num)

theorem denom_pos : 0 < Dyad.val (4*piLo) :=
  div_pos (by exact_mod_cast (by decide +kernel : 0 < 4*piLo)) dpos

theorem singleY_up (he : 3/2*u = Dyad.val h) :
    Up (s6EnvYukawaContact certificate u) (singleY h) := by
  rw [s6EnvYukawaContact,Finset.sum_comm,he]
  unfold singleY
  apply Up.sum
  intro i
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_mul]
  exact (((screened_up (some i) none).mul (y_up i).two).mul
    (up_one.add (exact_up h).two)).div denom denom_pos

theorem pairedY_up (he : 3/2*u = Dyad.val h) :
    Up (s6EnvYukawaLinear certificate u) (pairedY h) := by
  rw [s6EnvYukawaLinear,Finset.sum_comm,he]
  unfold pairedY
  apply Up.sum
  intro i
  rw [Finset.sum_comm]
  apply Up.sum
  intro j
  rw [← Finset.sum_div,← Finset.sum_mul,← Finset.sum_mul]
  exact (((screened_up (some i) (some j)).mul (y_up i)).mul
    ((y_up j).mul (exact_up h)).two).div denom denom_pos

theorem rates_up (b : ℕ) (hb : 0 < (scale b:ℝ)) :
    Up (s6EnvOfSpec certificate spec.alpha (scale b)).base (budget b).1 ∧
    Up (s6EnvOfSpec certificate spec.alpha (scale b)).slope (budget b).2 := by
  have ht := (height_eq b).symm
  have hp : 0 < Dyad.val (height b) := by rw [height_eq]; positivity
  have hh : Up (3/2*(scale b:ℝ)) (height b) := by rw [ht]; exact exact_up _
  have h6 : Up 6 (6*D) := by simpa only [nat_val,Nat.cast_ofNat] using exact_up (6*D)
  have ha : Up (spec.alpha:ℝ) (51222766366769*2^306) := by
    change Up (damping:ℝ) _
    norm_num [Up,damping,Dyad.val,D]
  have hv := h6.mul hh.two
  exact ⟨hh.three.add (hv.mul (singleY_up ht)),
    ((hh.three.mul ha).mul (up_one.add hh)).add (hv.mul
      (((singleE_up ht).add (pairedE_up ht hp)).add (pairedY_up ht)))⟩

theorem upper_le {b c d : ℕ} (hb : 0 < (scale b:ℝ)) :
    s6PanelM certificate spec.alpha (scale b) (radius d) (radius c) rMin false ≤
      (upper (budget b) c d:ℝ) := by
  obtain ⟨hb₀,hs⟩ := rates_up b hb
  have hr := s6DctRu_pos (by norm_num [rMin] : 0 < rMin) false (c := (radius c:ℝ))
  have hd : 0 ≤ (radius d:ℝ) := by unfold radius; positivity
  refine (add_le_add hb₀.2 (mul_le_mul_of_nonneg_right hs.2 (add_nonneg hd hr.le))).trans_eq ?_
  simp only [upper,Dyad.val,s6DctRu,rMin,radius,Bool.false_eq_true,ite_false,
    Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_max,Rat.cast_mul]
  ring

theorem charge_le {a b c d top rem : ℕ} (ha : 0 < (scale a:ℝ))
    (ht : (scale a:ℝ) < scale b) (hu : (radius c:ℝ) < radius d)
    (h : charge (budget b) a b c d rem = true) :
    remainder (box (scale a) (scale b) c ⟨d,top,rem⟩) ≤ ((rem:ℚ)/2^100:ℚ) := by
  have hm := upper_le (c := c) (d := d) (ha.trans ht)
  unfold charge at h
  have hh := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
  refine le_trans ?_ hh
  simp only [remainder,box,s6DctRt,s6DctRu,rMin,eps,Bool.false_eq_true,ite_false,scale,radius,
    Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_max,Rat.cast_natCast]
  have hr : 0 < max (7/4000:ℝ) ((radius c:ℝ)/2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  simp only [scale,radius,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] at ha ht hu hr hm
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
      (pow_nonneg (div_nonneg (sub_nonneg.mpr ht.le) (by positivity)) _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hu.le) (by positivity)) _))) le_rfl

end Stage7C.Phase.Mass
