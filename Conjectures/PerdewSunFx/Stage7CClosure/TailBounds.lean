import Stage7CClosure.TailSummation

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option exponentiation.threshold 1024

theorem half_lo {x : ℝ} {a : ℕ} (h : Lo x a) : Lo (x/2) (half a) := by
  have h2 : Up 2 (2*D) := by simpa only [nat_val, Nat.cast_ofNat] using exact_up (2*D)
  exact h.div h2 (by norm_num)

theorem min_pref (i j : Fin 8) {b : ℕ} (hb : 0 < val b) :
    Up (s6Pi32 (min (rateE i) (rateE j * val b ^ 2)))
      (min (prefactor i.val) (mul (prefactor j.val) (cube b))) := by
  have h : 0 < rateE i := certificate.p_pos i
  have h' : 0 < rateE j := certificate.p_pos j
  have he : s6Pi32 (min (rateE i) (rateE j * val b ^ 2)) =
      min (s6Pi32 (rateE i)) (s6Pi32 (rateE j * val b ^ 2)) := by
    have hm {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : s6Pi32 x ≤ s6Pi32 y :=
      Real.rpow_le_rpow (div_nonneg hx.le Real.pi_pos.le)
        (div_le_div_of_nonneg_right hy Real.pi_pos.le) (by norm_num)
    rcases le_total (rateE i) (rateE j * val b ^ 2) with H | H
    · rw [min_eq_left H, min_eq_left (hm h H)]
    · rw [min_eq_right H, min_eq_right (hm (by positivity) H)]
  rw [he, s6Pi32_mul_sq h' hb, mul_comm (val b ^ 3)]
  exact (pref_up i).min ((pref_up j).mul (exact_up b).three)

theorem e_pos_up (a b u : ℕ) (hb : 0 < val b) :
    Up (∑ d, ∑ i, ∑ j, cBlockAbsWeight (certificate.E d) i j *
      s6HermPos certificate (val a) (val b) (val u) i j)
      (herm (eLeft u) (eRight a b u) (ePair a b u)) := by
  refine herm_up _
    (fun i => s6Pi32 (rateE i) * Real.exp (-(rateE i * val u^2 / 2)))
    (fun j => s6Pi32 (rateE j) * val b^3 * Real.exp (-(rateE j * val a^2 * val u^2 / 2)))
    (fun i j => s6Pi32 (min (rateE i) (rateE j * val b^2)) *
      Real.exp (-(rateE i * rateE j * val a^2 / (rateE i + rateE j * val b^2) * val u^2 / 2)))
    rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k
    erw [s6HermPos_some_none, mul_comm _ (s6PolyBound _), mul_assoc]
    rfl
  · intro j k
    erw [s6HermPos_none_some, mul_comm _ (s6PolyBound _), mul_assoc]
    rfl
  · intro i j k q
    erw [s6HermPos_some_some, mul_comm _ (s6PolyBound _), mul_assoc]
    rfl
  · intro i
    exact (pref_up i).mul (half_lo ((p_lo i).mul (exact_lo u).two)).exp
  · intro j
    exact ((pref_up j).mul (exact_up b).three).mul
      (half_lo (((p_lo j).mul (exact_lo a).two).mul (exact_lo u).two)).exp
  · intro i j
    have hp : 0 < rateE i + rateE j * val b^2 :=
      add_pos_of_pos_of_nonneg (certificate.p_pos i)
        (mul_nonneg (certificate.p_pos j).le (sq_nonneg _))
    have h := (((p_lo i).mul (p_lo j)).mul (exact_lo a).two).div
      ((p_up i).add ((p_up j).mul (exact_up b).two)) hp
    exact (min_pref i j hb).mul (half_lo (h.mul (exact_lo u).two)).exp

theorem zero_up : Up 0 0 := by simp [Up, val]

theorem e_zero_up (b : ℕ) :
    Up (∑ d, ∑ i, ∑ j, cBlockAbsWeight (certificate.E d) i j *
      s6HermZeroND certificate (val b) i j)
      (herm (fun _ => 0) (fun j => mul (sq b) (prefactor j))
        (fun _ j => mul (sq b) (prefactor j))) := by
  refine herm_up _ (fun _ => 0) (fun j => val b^2 * s6Pi32 (rateE j))
    (fun _ j => val b^2 * s6Pi32 (rateE j)) rfl ?_ ?_ ?_ (fun _ => zero_up)
    (fun j => (exact_up b).two.mul (pref_up j)) (fun _ j => (exact_up b).two.mul (pref_up j))
  · intro i k
    erw [s6HermZeroND_some_none, mul_zero]
  · intro j k
    erw [s6HermZeroND_none_some, mul_comm _ (s6PolyBound _)]
    rfl
  · intro i j k q
    erw [s6HermZeroND_some_some, mul_comm _ (s6PolyBound _)]
    rfl

theorem pi4_eq : val (4*piLo) = 4 * val piLo := by rw [val,val,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
theorem pi4_lo : Lo (4 * Real.pi) (4*piLo) := by
  unfold Lo
  rw [pi4_eq]
  exact mul_le_mul_of_nonneg_left pi_le (by norm_num)
theorem pi4_pos : 0 < val (4*piLo) := by rw [pi4_eq]; exact mul_pos (by norm_num) pi_pos

theorem pi4v (v : ℕ) (hv : 0 < v) :
    Lo (4 * Real.pi * v) (4*piLo*v) ∧ 0 < val (4*piLo*v) := by
  have he : val (4*piLo*v) = val (4*piLo)*v := by
    rw [val, val, Nat.cast_mul, div_mul_eq_mul_div]
  unfold Lo
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right pi4_lo (Nat.cast_nonneg _),
    mul_pos pi4_pos (Nat.cast_pos.mpr hv)⟩

theorem y_pos_up (a b v : ℕ) (hv : 0 < v) :
    Up (∑ d, ∑ i, ∑ j, cBlockAbsWeight (certificate.Y d) i j *
      s6YukPos certificate (val a) (val b) (v:ℝ) i j)
      (yuk (yLeft v) (yRight a b v) (yPair a b (v*D))) := by
  obtain ⟨hh,hp⟩ := pi4v v hv
  have hl : Lo (v:ℝ) (v*D) := (nat_val _).le
  refine yuk_up _ rfl ?_ ?_ ?_
  · intro i
    erw [s6YukPos_some_none, neg_mul]
    exact ((y_up i).two.div hh hp).mul ((y_lo i).mul hl).exp
  · intro j
    erw [s6YukPos_none_some, neg_mul]
    exact (((y_up j).mul (exact_up b)).two.div hh hp).mul
      (((y_lo j).mul (exact_lo a)).mul hl).exp
  · intro i j
    erw [s6YukPos_some_some, neg_mul]
    exact (((y_up i).mul ((y_up j).mul (exact_up b)).two).div pi4_lo pi4_pos).mul
      (((y_lo i).min ((y_lo j).mul (exact_lo a))).mul hl).exp

theorem zero_cost (b v : ℕ) (hv : 0 < v) :
    Up (zeroTailNonDirectBound certificate (val b) v) (zeroCost b v) := by
  obtain ⟨hh,hp⟩ := pi4v v hv
  unfold zeroCost zeroTailNonDirectBound
  refine Up.add (e_zero_up b) (yuk_up _ rfl (fun _ => zero_up) ?_ ?_)
  · intro j
    exact ((y_up j).two.mul (exact_up b)).div hh hp
  · intro i j
    exact (((y_up i).mul (y_up j).two).mul (exact_up b)).div pi4_lo pi4_pos

theorem pos_cost (a b v : ℕ) (ha : 0 < val a) (hb : 0 < val b) (hv : 0 < v) :
    Up (posTailSpecBound certificate (val a) (val b) v) (posCost a b v) := by
  have he := e_pos_up a b (v*D) hb
  rw [nat_val] at he
  rw [posTailSpecBound, inv_mul_eq_div]
  exact (he.add (y_pos_up a b v hv)).div (exact_lo a) ha

end Stage7C.Dyad
