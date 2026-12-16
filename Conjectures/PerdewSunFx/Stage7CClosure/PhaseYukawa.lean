import Stage7CClosure.PhaseGaussian
import Stage7CClosure.PhaseSecant

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {a U : Box} {t u : ℝ}

def yFactor (t : ℝ) (i j : Fin 14) :=
  let p := rateY i
  let q := rateY j*t
  Full.matrix blocksY (i.val+1) (j.val+1) t * (p^2*q^2 / (4*Real.pi*(p+q)))

def quotient (a : Box) (t : ℝ) (i j : Fin 14) :=
  splitQuotient (ySep a i.val j.val) (rateY j*t-rateY i) (yFactor t i j)

def leftY (a : Box) (t : ℝ) (i : Fin 14) :=
  Full.matrix blocksY (i.val+1) 0 t * (rateY i^2/(4*Real.pi)) + ∑ j, quotient a t i j

def rightY (a : Box) (t : ℝ) (j : Fin 14) :=
  Full.matrix blocksY 0 (j.val+1) t * ((rateY j*t)^2/(4*Real.pi)) - ∑ i, quotient a t i j

def exceptionalY (a : Box) (t u : ℝ) (i j : Fin 14) :=
  if confluent (ySep a i.val j.val) then yFactor t i j*u*blend (rateY i) (rateY j*t) u else 0

theorem separation (h : Time a t) (i j : Fin 14) :
    Has (ySep a i.val j.val) (rateY j*t-rateY i) :=
  ((screen_has j).mul h.1).sub (screen_has i)

theorem screened_eq (h : Time a t) (u : ℝ) :
    (∑ i, leftY a t i * Real.exp (-(rateY i*u))) +
    (∑ j, rightY a t j * Real.exp (-(rateY j*t*u))) +
    (∑ i, ∑ j, exceptionalY a t u i j) = yukawa t u := by
  rw [yukawa,split_matrix blocksY Fin.val t (yukawaScaledEntry6 rateY 1 t u) (by rfl)]
  simp only [leftY,rightY,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_mul,yukawaScaledEntry6,mul_one,neg_mul,← mul_assoc]
  have eq : ∀ i j, quotient a t i j * Real.exp (-(rateY i*u)) -
      quotient a t i j * Real.exp (-(rateY j*t*u)) + exceptionalY a t u i j =
      yFactor t i j*u*blend (rateY i) (rateY j*t) u :=
    fun i j => decomposed _ _ (separation h i j)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => eq i j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => quotient a t i j * Real.exp (-(rateY j*t*u)))] at hs
  simp only [yFactor,blend,← mul_assoc,neg_mul,sub_mul] at hs
  have rearrange (a b c d e f : ℝ) (h : b-d+e = f) : a+b+(c-d)+e = a+c+f := by linarith
  exact rearrange _ _ _ _ _ _ hs

theorem yfactor_has (h : Time a t) (i j : Fin 14) :
    Has (yPair (amplitude blocksY (waves blocksY a)) a i.val j.val) (yFactor t i j) := by
  have hp := screen_has i
  have hq := (screen_has j).mul h.1
  have hh := hp.add hq
  have hp0 : 0 < (screenRate i.val).lo := by
    have ht := (certificate.y_pos i).trans_le hp.2
    rw [val,div_pos_iff_of_pos_right upos] at ht
    exact_mod_cast ht
  have hq0 := mul_nn (r := screenRate j.val) (by unfold screenRate; exact Int.natCast_nonneg _)
    (by unfold screenRate; exact Int.natCast_nonneg _) h.2.1.le h.hi
  have hl : 0 < ((screenRate i.val).add (mul (screenRate j.val) a)).lo :=
    add_pos_of_pos_of_nonneg hp0 hq0.1
  have ht : 0 < rateY i + rateY j*t := add_pos (certificate.y_pos i)
    (mul_pos (certificate.y_pos j) h.pos)
  have hr := ht.trans_le hh.2
  rw [val,div_pos_iff_of_pos_right upos] at hr
  have hr' : 0 < ((screenRate i.val).add (mul (screenRate j.val) a)).hi := by exact_mod_cast hr
  have hd := (circle_has.scale 4).mul hh
  rw [Nat.cast_ofNat,mul_comm Real.pi] at hd
  have h0 : 0 < (mul (circle.scale 4) ((screenRate i.val).add (mul (screenRate j.val) a))).lo := by
    have hl' : 0 < (circle.scale 4).lo := by decide +kernel
    have hh' : 0 < (circle.scale 4).hi := by decide +kernel
    have h1 : (unit:ℤ) ≤ (circle.scale 4).lo := by decide +kernel
    have h2 : (unit:ℤ) ≤ (circle.scale 4).hi := by decide +kernel
    change (1:ℤ) ≤ _ / (unit:ℤ)
    apply Int.le_ediv_of_mul_le (by decide : (0:ℤ) < unit)
    rw [one_mul]
    simp only [Signed.Range.prod,le_min_iff]
    exact ⟨⟨h1.trans (le_mul_of_one_le_right hl'.le hl),
      h1.trans (le_mul_of_one_le_right hl'.le hr')⟩,
      ⟨h2.trans (le_mul_of_one_le_right hh'.le hl),
      h2.trans (le_mul_of_one_le_right hh'.le hr')⟩⟩
  have hg := ((hp.mul hp).mul (hq.mul hq)).div hd h0
  rw [← sq,← sq] at hg
  exact (amplitude_has blocksY h _ _).mul hg

theorem quotient_ok (h : Time a t) (i j : Fin 14) :
    Has (signedDiv (yPair (amplitude blocksY (waves blocksY a)) a i.val j.val)
      (ySep a i.val j.val)) (quotient a t i j) :=
  quotient_has (separation h i j) (yfactor_has h i j)

theorem single_ok {w r : Box} {x y : ℝ} (h : Has r x) (g : Has w y) :
    Has (ySingle r w) (y*(x^2/(4*Real.pi))) := by
  have hp := circle_has.scale 4
  rw [Nat.cast_ofNat,mul_comm] at hp
  rw [sq]
  exact g.mul ((h.mul h).div hp (by decide +kernel))

theorem screened_has (h : Time a t) (hu : Has U u) (hu' : 0 ≤ u) :
    Has (screenedValue (frame a) U) (yukawa t u) := by
  have hp (i : Fin 14) := exp_has ((screen_has i).mul hu) (mul_nonneg (certificate.y_pos i).le hu')
  have hq (j : Fin 14) := exp_has (((screen_has j).mul h.1).mul hu)
    (mul_nonneg (mul_pos (certificate.y_pos j) h.pos).le hu')
  let m := amplitude blocksY (waves blocksY a)
  let w := yPair m a
  let qt := fun i j => signedDiv (w i j) (ySep a i j)
  let pl := fun i => expBall (mul (screenRate i) U)
  let pr := fun i => expBall (mul (mul (screenRate i) a) U)
  let l := fun i => (ySingle (screenRate i) (m (i+1) 0)).add (Signed.sum (qt i) 14)
  let r := fun j => (ySingle (mul (screenRate j) a) (m 0 (j+1))).sub
      (Signed.sum (fun i => qt i j) 14)
  let e := fun i j => if confluent (ySep a i j) then mul (mul (w i j) U) (hull (pl i) (pr j))
    else point 0
  have hl (i : Fin 14) : Has (mul (l i.val) (pl i.val)) (leftY a t i * Real.exp (-(rateY i*u))) :=
    ((single_ok (screen_has i) (amplitude_has blocksY h (i.val+1) 0)).add
      (sum_has (F := qt i.val) (quotient_ok h i))).mul (hp i)
  have hr (j : Fin 14) : Has (mul (r j.val) (pr j.val)) (rightY a t j * Real.exp (-(rateY j*t*u))) :=
    ((single_ok ((screen_has j).mul h.1) (amplitude_has blocksY h 0 (j.val+1))).sub
      (sum_has (F := fun i => qt i j.val) (fun i => quotient_ok h i j))).mul (hq j)
  have he (i j : Fin 14) : Has (e i.val j.val) (exceptionalY a t u i j) := by
    unfold e exceptionalY
    split
    · exact ((yfactor_has h i j).mul hu).mul (blend_has (hp i) (hq j))
    · exact zero_has
  have hx := ((sum_has (F := fun i => mul (l i) (pl i)) hl).add
      (sum_has (F := fun i => mul (r i) (pr i)) hr)).add
    (sum_has (F := fun i => Signed.sum (e i) 14) fun i => sum_has (F := e i.val) (he i))
  rw [screened_eq h] at hx
  simp only [screenedValue,frame,bankY,cached_eq,tab_eq]
  exact hx

end Stage7C.Phase
