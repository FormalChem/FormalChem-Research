import Stage7CClosure.Sign80Gaussian
import Stage7CClosure.PhaseNodes

noncomputable section
namespace Stage7C.Sign80
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem blend80 {p q u : ℝ} {P Q : Box} (hp : Holds P (Real.exp (-(p*u))))
    (hq : Holds Q (Real.exp (-(q*u)))) : Holds (hull P Q) (blend p q u) := by
  have hh := blend_has (wide_has hp) (wide_has hq)
  have hs : 0 ≤ (shift:ℤ) := by positivity
  have e : hull (P.scale shift) (Q.scale shift) = (hull P Q).scale shift := by
    have hm : Monotone (fun x : ℤ => x * shift) := fun _ _ h => mul_le_mul_of_nonneg_right h hs
    simp only [hull,Signed.Range.scale,← hm.map_min,← hm.map_max]
  rw [e] at hh
  have h (k : ℤ) : val (k*shift) = val80 k := by norm_num [val,val80,unit80,unit,shift]; ring
  simpa only [Has,Holds,Signed.Range.scale,h] using hh

variable {a U : Box} {t u : ℝ}

theorem screened80_has (h : Time a t) (hu : Holds U u) (hu' : 0 ≤ u) :
    Holds (screened80 (rounded (frame a)) U) (yukawa t u) := by
  have hp (i : Fin 14) := exp80_has ((narrow_has (screen_has i)).mul hu)
    (mul_nonneg (certificate.y_pos i).le hu')
  have hq (j : Fin 14) := exp80_has ((narrow_has ((screen_has j).mul h.1)).mul hu)
    (mul_nonneg (mul_pos (certificate.y_pos j) h.pos).le hu')
  let m := amplitude blocksY (waves blocksY a)
  let w := yPair m a
  let qt := fun i j => signedDiv (w i j) (ySep a i j)
  let pl := fun i => exp80 (mul80 (narrow (screenRate i)) U)
  let pr := fun i => exp80 (mul80 (narrow (mul (screenRate i) a)) U)
  let l := fun i => (ySingle (screenRate i) (m (i+1) 0)).add (Signed.sum (qt i) 14)
  let r := fun j => (ySingle (mul (screenRate j) a) (m 0 (j+1))).sub
      (Signed.sum (fun i => qt i j) 14)
  let e := fun i j => if confluent (ySep a i j) then mul80 (mul80 (narrow (w i j)) U) (hull (pl i) (pr j))
    else point 0
  have hl (i : Fin 14) : Holds (mul80 (narrow (l i.val)) (pl i.val))
      (leftY a t i * Real.exp (-(rateY i*u))) :=
    (narrow_has ((single_ok (screen_has i) (amplitude_has blocksY h (i.val+1) 0)).add
      (Phase.sum_has (F := qt i.val) (quotient_ok h i)))).mul (hp i)
  have hr (j : Fin 14) : Holds (mul80 (narrow (r j.val)) (pr j.val))
      (rightY a t j * Real.exp (-(rateY j*t*u))) :=
    (narrow_has ((single_ok ((screen_has j).mul h.1) (amplitude_has blocksY h 0 (j.val+1))).sub
      (Phase.sum_has (F := fun i => qt i j.val) (fun i => quotient_ok h i j)))).mul (hq j)
  have he (i j : Fin 14) : Holds (e i.val j.val) (exceptionalY a t u i j) := by
    unfold e exceptionalY
    split
    · exact ((narrow_has (yfactor_has h i j)).mul hu).mul (blend80 (hp i) (hq j))
    · exact zero80
  have hx := ((Sign80.sum_has (F := fun i => mul80 (narrow (l i)) (pl i)) hl).add
      (Sign80.sum_has (F := fun i => mul80 (narrow (r i)) (pr i)) hr)).add
    (Sign80.sum_has (F := fun i => Signed.sum (e i) 14) fun i =>
      Sign80.sum_has (F := e i.val) (he i))
  rw [screened_eq h] at hx
  simp only [screened80,rounded,frame,bankY,cached_eq,tab_eq]
  exact hx

theorem value80_has (ht : Time a t) (hu : Holds U u) (hp : 0 ≤ u) :
    Holds (value80 (rounded (frame a)) U) (complexScaledSmoothResidual certificate spec.alpha t u) := by
  have hg := (gauss80_has ht hu).add (screened80_has ht hu hp)
  have h := narrow_has ht.1
  have hb := h.mul (one80.sub (((narrow_has alpha_has).mul (one80.add h)).mul hu))
  have hh := (narrow_has (ht.1.mul ht.1)).mul (hb.add (hg.scale 2))
  rw [Nat.cast_ofNat,← sq,mul_comm _ (2:ℝ)] at hh
  rw [residual_eq ht.pos]
  exact hh

end Stage7C.Sign80
