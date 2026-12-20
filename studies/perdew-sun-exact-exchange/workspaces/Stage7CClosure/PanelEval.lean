import Stage7CClosure.Phasor

noncomputable section
namespace Stage7C.Reflect
open PerdewSunSchurPSD6 Summation
open Encl

def inflate {ι : Type} (ix : ι → ℕ) (b : Block) :
    Encl (s6ModeInflation (decode ix b).mode) :=
  let k := ((nat b.freq).div ((nat 8).eqv (by norm_num : ((8:ℕ):ℝ) = 8))).absVal
  let z := k.mul (circle.div six)
  (one.div (z.expNeg (by positivity))).eqv (by rw [Real.exp_neg,one_div,inv_inv]; rfl)

def envWeight {ι : Type} [Fintype ι] (ix : ι → ℕ) (b : Block) (i j : Option ι) :
    Encl (cBlockEnvWeight (decode ix b) i j) :=
  (inflate ix b).mul (enclose (f := fun l =>
    ‖(decode ix b).coeff l i‖ * ‖(decode ix b).coeff l j‖) fun l =>
      (Pair.coeff ix b l i).mag.mul (Pair.coeff ix b l j).mag)

def polyBound (n : ℕ) (hn : n ≤ 12) : Encl (s6PolyBound n) :=
  (enclose (f := fun j : Fin (n+1) =>
    |(lag n).coeff j.val| * (2 * (j.val : ℝ)) ^ j.val * Real.exp (-(j.val : ℝ))) fun j =>
      (((coeff n j.val hn).absVal.mul ((two.mul (nat j.val)).pow j.val)).mul
        ((nat j.val).expNeg (Nat.cast_nonneg _)))).eqv (by rw [s6PolyBound, Finset.sum_range])

def bigH {b : ℝ} (a : Encl b) : Encl (3/2*b) := (three.div two).mul a

def ecEnv {b : ℝ} (a : Encl b) : Encl (s6EnvHermiteContact certificate b) := by
  unfold s6EnvHermiteContact
  refine enclose fun v => enclose fun i => enclose fun k => ?_
  exact (((envWeight eIndex (block blocksE v.val) (some (i,k)) none).mul
    ((gaussian i).pref (certificate.p_pos i).le)).mul
      (one.add ((bigH a).pow 3))).mul (polyBound k.val (by omega))

def epEnv {b : ℝ} (a : Encl b) : Encl (s6EnvHermiteLinear certificate b) := by
  unfold s6EnvHermiteLinear
  refine enclose fun v => enclose fun i => enclose fun j => enclose fun k =>
    enclose fun l => ?_
  let w := (gaussian i).minVal ((gaussian j).mul ((bigH a).pow 2))
  have hw := le_min (certificate.p_pos i).le
    (mul_nonneg (certificate.p_pos j).le (sq_nonneg ((3/2:ℝ)*b)))
  exact ((envWeight eIndex (block blocksE v.val) (some (i,k)) (some (j,l))).mul
    (w.pref hw)).mul (polyBound (k.val + l.val) (by omega))

def ycEnv {b : ℝ} (a : Encl b) : Encl (s6EnvYukawaContact certificate b) := by
  unfold s6EnvYukawaContact
  refine enclose fun v => enclose fun i => ?_
  exact (((envWeight Fin.val (block blocksY v.val) (some i) none).mul
    ((yukawa i).pow 2)).mul (one.add ((bigH a).pow 2))).div (four.mul circle)

def ypEnv {b : ℝ} (a : Encl b) : Encl (s6EnvYukawaLinear certificate b) := by
  unfold s6EnvYukawaLinear
  refine enclose fun v => enclose fun i => enclose fun j => ?_
  exact (((envWeight Fin.val (block blocksY v.val) (some i) (some j)).mul (yukawa i)).mul
    (((yukawa j).mul (bigH a)).pow 2)).div (four.mul circle)

def uRadius (z : S6Box) : Encl (s6DctRu false rMin z.uc) :=
  let m : Encl rMin := (ofRat (7/4000)).eqv (by norm_num [rMin])
  m.maxVal ((ofRat z.uc).div two)

def panelM (z : S6Box) :
    Encl (s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false) :=
  let b := ofRat z.tb
  let H := bigH b
  let base := (H.pow 3).add ((six.mul (H.pow 2)).mul (ycEnv b))
  let slope := (((H.pow 3).mul (ofRat spec.alpha)).mul (one.add H)).add
    ((six.mul (H.pow 2)).mul (((ecEnv b).add (epEnv b)).add (ypEnv b)))
  base.add (slope.mul ((ofRat z.ud).add (uRadius z)))

def errorUnit : Encl eps := one.div (two.pow 96)

def remainderEval (z : S6Box) : Encl (remainder z) :=
  let t := ((ofRat z.tb).sub (ofRat z.ta)).div (four.mul ((ofRat z.ta).div two))
  let u := ((ofRat z.ud).sub (ofRat z.uc)).div (four.mul (uRadius z))
  let m := panelM z
  let k : Encl 24 := (nat 24).eqv (by norm_num)
  let n : Encl 34 := (nat 34).eqv (by norm_num)
  (((four.mul m).mul (t.pow 17)).add ((k.mul m).mul (u.pow 17))).add (n.mul errorUnit)

end Stage7C.Reflect
