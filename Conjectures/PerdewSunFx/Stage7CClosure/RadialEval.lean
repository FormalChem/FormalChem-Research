import Stage7CClosure.Trig

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD PerdewSunSchurPSD6 PerdewSunSchurPSD.MellinInterval

namespace Encl
variable {x y u : ℝ}

def pref (a : Encl x) (hx : 0 ≤ x) : Encl (s6Pi32 x) :=
  let r := a.div circle
  (r.mul r.root).eqv (by
    have hp := div_nonneg hx Real.pi_pos.le
    rw [s6Pi32,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg hp
      (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow])

def phiVal (a : Encl x) (hx : 0 ≤ x) : Encl (yukawaPhi x) :=
  ⟨a.box.norm.p.phi.signed, a.ok, by
    intro h
    have hh := (a.sound h).posPart
    rw [max_eq_left hx] at hh
    have he : phi x = yukawaPhi x := by
      by_cases hz : x = 0
      · simp [hz,phi]
      rw [phi,ite_eq_right hz,yukawaPhi_of_ne_zero hz]
    rw [← he]
    exact hh.phi.signed⟩

def coeff (n j : ℕ) (hn : n ≤ 12) : Encl ((lag n).coeff j) :=
  (((one.neg.pow j).mul (nat (coeffN n j))).div (nat 4096)).eqv (by
    rw [lag_coeff n hn]; norm_num)

def lagEval (n : ℕ) (hn : n ≤ 12) (a : Encl x) : Encl ((lag n).eval x) :=
  (total (f := fun i : Fin (n+1) => (lag n).coeff i.val * x ^ i.val)
    (fun i => (coeff n i.val hn).mul (a.pow i.val))).eqv (by
      rw [lag_eval_eq_sum,Finset.sum_range])

def single (a : Encl x) (r : Encl u) (hx : 0 < x) (n : ℕ) (hn : n ≤ 12) :
    Encl (hermiteSingle6 x n u) :=
  let z := a.mul (r.pow 2)
  ((a.pref hx.le).mul (lagEval n hn z)).mul (z.expNeg (mul_nonneg hx.le (sq_nonneg _)))

def pair (a : Encl x) (b : Encl y) (r : Encl u) (hx : 0 < x) (hy : 0 < y)
    (m n : Fin 7) : Encl (hermitePair6 x y m.val n.val u) :=
  let d := a.add b
  (((b.div d).pow m.val).mul ((a.div d).pow n.val)).mul
    (single ((a.mul b).div d) r (by positivity) (m.val+n.val) (by omega))

def yukSingle (a : Encl x) (r : Encl u) (hx : 0 < x) (hu : 0 ≤ u) :
    Encl (x^2 / (4 * Real.pi) * Real.exp (-x*u)) :=
  (((a.pow 2).div (four.mul circle)).mul ((a.mul r).expNeg
    (mul_nonneg hx.le hu))).eqv (by rw [neg_mul])

def yukPair (a : Encl x) (b : Encl y) (r : Encl u)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) : Encl (u * yukawaPair x y u) :=
  let weight := ((a.pow 2).mul (b.pow 2)).div ((four.mul circle).mul (a.add b))
  let e := ((a.minVal b).mul r).expNeg (mul_nonneg (le_min hx.le hy.le) hu)
  let f := ((b.sub a).absVal.mul r).phiVal (mul_nonneg (abs_nonneg _) hu)
  (r.mul ((weight.mul e).mul f)).eqv (by rw [yukawaPair, neg_mul])

def gaussian (i : Fin 8) : Encl (certificate.p i) :=
  ofN (rat_has (pN i.val) (by decide : 0 < 2^35)) |>.eqv (by
    change _ = rateE i
    norm_num [rateE])

def yukawa (i : Fin 14) : Encl (certificate.y i) :=
  ofN (rat_has (yN i.val) (by decide : 0 < 2^35)) |>.eqv (by
    change _ = rateY i
    norm_num [rateY])

def hermEntry (t : Encl x) (r : Encl u) (hx : 0 < x) (i j : Option EI) :
    Encl (hermiteScaledEntry6 certificate.p 1 x u i j) :=
  match i,j with
  | none, none => zero
  | some i, none => r.mul (single ((gaussian i.1).mul (one.pow 2)) r
      (mul_pos (certificate.p_pos _) (pow_pos one_pos _)) i.2.val (by omega))
  | none, some j => r.mul (single ((gaussian j.1).mul (t.pow 2)) r
      (mul_pos (certificate.p_pos _) (pow_pos hx _)) j.2.val (by omega))
  | some i,some j => r.mul (pair ((gaussian i.1).mul (one.pow 2)) ((gaussian j.1).mul (t.pow 2))
      r (mul_pos (certificate.p_pos _) (pow_pos one_pos _))
      (mul_pos (certificate.p_pos _) (pow_pos hx _)) i.2 j.2)

def yukEntry (t : Encl x) (r : Encl u) (hx : 0 < x) (hu : 0 ≤ u)
    (i j : Option (Fin 14)) : Encl (yukawaScaledEntry6 certificate.y 1 x u i j) :=
  match i,j with
  | none, none => zero
  | some i,none => yukSingle ((yukawa i).mul one) r (mul_pos (certificate.y_pos _) one_pos) hu
  | none,some j => yukSingle ((yukawa j).mul t) r (mul_pos (certificate.y_pos _) hx) hu
  | some i,some j =>
    let ha := mul_pos (certificate.y_pos i) one_pos
    let hb := mul_pos (certificate.y_pos j) hx
    (yukPair ((yukawa i).mul one) ((yukawa j).mul t) r ha hb hu).eqv (by
      rcases hu.eq_or_lt with h | h
      · subst u; simp [yukawaScaledEntry6]
      · exact (yukawaPair_scaled_eq ha hb h).symm)

end Encl
end Stage7C.Reflect
