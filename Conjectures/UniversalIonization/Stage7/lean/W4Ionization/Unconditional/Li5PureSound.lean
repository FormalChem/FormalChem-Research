import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureCore
import Mathlib
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Box
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5BartaForm
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Leaf
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Tree
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Tail

set_option autoImplicit true

namespace W4Ionization.Unconditional
open W4Ionization LithiumDianion
open scoped RealInnerProductSpace

def val (x : Q) : ℚ := x.n / (x.d:ℚ)

private theorem denom_pos (x : Q) : (0:ℚ) < x.d := by exact_mod_cast x.pos
@[simp] private theorem val_ofNat (n : Nat) : val (OfNat.ofNat n : Q) = (n:ℚ) := by
  change ((n:Int):ℚ) / 1 = _
  simp
@[simp] private theorem num0 : val (0 : Q) = 0 := by decide +kernel
@[simp] private theorem num1 : val (1 : Q) = 1 := by decide +kernel
@[simp] private theorem num2 : val (2 : Q) = 2 := by decide +kernel
@[simp] private theorem num3 : val (3 : Q) = 3 := by decide +kernel
@[simp] private theorem num4 : val (4 : Q) = 4 := by decide +kernel
@[simp] private theorem num5 : val (5 : Q) = 5 := by decide +kernel
@[simp] private theorem num6 : val (6 : Q) = 6 := by decide +kernel
@[simp] private theorem num13 : val (13 : Q) = 13 := by decide +kernel
@[simp] private theorem num15 : val (15 : Q) = 15 := by decide +kernel
@[simp] private theorem num77 : val (77 : Q) = 77 := by decide +kernel
@[simp] private theorem num700 : val (700 : Q) = 700 := by decide +kernel
@[simp] private theorem val_add (x y : Q) : val (x+y) = val x+val y := by
  change ((x.n*(y.d:Int)+y.n*(x.d:Int):Int):ℚ) / ((x.d*y.d:Nat):ℚ) = _
  simp only [val, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [(denom_pos x).ne', (denom_pos y).ne']
@[simp] private theorem val_neg (x : Q) : val (-x) = - val x := by
  change ((-x.n:Int):ℚ)/x.d = _
  simp [val,neg_div]
@[simp] private theorem val_sub (x y : Q) : val (x-y) = val x-val y := by
  change val (x + -y) = _
  simp [sub_eq_add_neg]
@[simp] private theorem val_mul (x y : Q) : val (x*y) = val x*val y := by
  change ((x.n*y.n:Int):ℚ)/((x.d*y.d:Nat):ℚ) = _
  simp [val, div_mul_div_comm]
@[simp] private theorem val_inv (x : Q) : val x.inv = (val x)⁻¹ := by
  obtain ⟨n,d,hd⟩ := x
  cases n with
  | ofNat n => cases n <;> simp [Q.inv, val]; rfl
  | negSucc n => simp [Q.inv, val, Int.negSucc_eq, Nat.cast_add, neg_div, ←div_neg,add_comm]
@[simp] private theorem val_div (x y : Q) : val (x/y) = val x/val y := by
  change val (x*y.inv) = _
  simp [div_eq_mul_inv]
@[simp] private theorem val_le (x y : Q) : x.le y = decide (val x ≤ val y) := by
  simp only [Q.le, val, div_le_div_iff₀ (denom_pos x) (denom_pos y)]
  congr 1
  exact propext (by exact_mod_cast (Iff.rfl : x.n*(y.d:Int) ≤ y.n*(x.d:Int) ↔ _))
@[simp] private theorem val_lt (x y : Q) : x.lt y = decide (val x < val y) := by
  simp only [Q.lt, val, div_lt_div_iff₀ (denom_pos x) (denom_pos y)]
  congr 1
  exact propext (by exact_mod_cast (Iff.rfl : x.n*(y.d:Int) < y.n*(x.d:Int) ↔ _))
@[simp] private theorem val_eqv (x y : Q) : x.eqv y = decide (val x = val y) := by
  simp only [Q.eqv,val,div_eq_div_iff (denom_pos x).ne' (denom_pos y).ne']
  congr 1
  exact propext (by exact_mod_cast (Iff.rfl : x.n*(y.d:Int) = y.n*(x.d:Int) ↔ _))
@[simp] private theorem val_min (x y : Q) : val (x.min y) = min (val x) (val y) := by
  simp [Q.min, min_def,apply_ite val]
@[simp] private theorem val_max (x y : Q) : val (x.max y) = max (val x) (val y) := by
  simp [Q.max, max_def,apply_ite val]
def toLi5Box (b : PureBox) : Li5Box := ⟨fun i => val (b.lo i), fun i => val (b.hi i)⟩
@[simp] private theorem mid_spec (b : PureBox) (i : I) : val (b.mid i) = (toLi5Box b).mid i := by
  simp [PureBox.mid,Li5Box.mid,toLi5Box]
theorem toLi5Box_normalize (b : PureBox) : toLi5Box (pureNormalize b) = (toLi5Box b).normalize := by
  unfold pureNormalize Li5Box.normalize toLi5Box
  congr 1 <;> funext i <;> fin_cases i <;> simp [vec]
theorem toLi5Box_child (b : PureBox) (i : I) (c : Q) (u : Bool) :
    toLi5Box (pureChild b i c u) = (toLi5Box b).child i (val c) u := by
  cases u <;> simp only [pureChild, Li5Box.child, Bool.false_eq_true, ite_false, ite_true, toLi5Box_normalize]
  all_goals congr 1
  all_goals unfold toLi5Box
  all_goals (congr 1; funext j; by_cases h : j=i <;> simp [h])

theorem toLi5Box_pureRoot : toLi5Box pureRoot = Li5Box.root := by
  simp [pureRoot, toLi5Box, Li5Box.root]

namespace Legacy

@[simp] private theorem val_sq (x : Q) : val (sq x) = val x^2 := by simp [sq,pow_two]
@[simp] private theorem val_cube (x : Q) : val (cube x) = val x^3 := by simp [cube,pow_succ]
@[simp] private theorem val_beta : val beta = 5/2 := by decide +kernel
@[simp] private theorem val_eps : val ⟨1,1000000,by decide⟩ = 1/1000000 := by decide +kernel

open W4Ionization.HeliumDianion.Bernstein
open private checkIntOn clear_spec transform_spec eval_linear intVal
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.Bernstein

private noncomputable def coeffPoly (f : A → ℝ) : List A → Polynomial ℝ
  | [] => 0
  | z::zs => Polynomial.C (f z) + Polynomial.X * coeffPoly f zs

private theorem coeff_eval (f : A → ℝ) (t : ℝ) (p : List A) :
    (coeffPoly f p).eval t = horner f t p := by
  induction p <;> simp_all [coeffPoly,horner]

private theorem coeff_get (f : A → ℝ) (p : List A) (i : Nat) :
    (coeffPoly f p).coeff i = (p[i]?.map f).getD 0 := by
  induction p generalizing i with
  | nil => simp [coeffPoly]
  | cons x p ih => cases i <;> simp [coeffPoly,Polynomial.coeff_X_mul,ih]

private theorem deg8 (f : A → ℝ) (p : List A) (h : p.length=8) :
    (coeffPoly f p).natDegree ≤ 7 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [coeff_get,List.getElem?_eq_none (show p.length ≤ i by omega)]

private theorem scale_horner (f : A → ℝ) (s t : ℝ) (p : List A) :
    horner (fun z => s*f z) t p = s * horner f t p := by
  induction p with
  | nil => simp [horner]
  | cons z p ih => simp only [horner,ih]; ring

private theorem interpolate (p : List Int) (w : List Nat) (A B : ℝ)
    (hp : p.length=8) (hw : w.length=8) (ha : 0<A) (hb : 0<B)
    (h : ∀ t : Fin 8, A * horner (fun z : Int => (z:ℝ)) t.val p =
      B * horner (fun z : Nat => (z:ℝ)) t.val w) : ∀ z ∈ p, 0 ≤ z := by
  let P := coeffPoly (fun z : Int => A*(z:ℝ)) p
  let W := coeffPoly (fun z : Nat => B*(z:ℝ)) w
  have eqn : P = W := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun t : Fin 8 => (t.val:ℝ)) (fun i j h => Fin.ext (Nat.cast_injective (R := ℝ) h))
    (fun t => by simpa only [P,W,coeff_eval,scale_horner] using h t)
    (by simpa only [Fintype.card_fin,max_lt_iff] using
          And.intro (Nat.lt_succ_of_le (deg8 _ _ hp)) (Nat.lt_succ_of_le (deg8 _ _ hw)))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < w.length := by omega
  have e := congrArg (fun q : Polynomial ℝ => q.coeff i) eqn
  simp only [P,W,coeff_get,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',
    Option.map_some,Option.getD_some] at e
  exact_mod_cast nonneg_of_mul_nonneg_right (e ▸ mul_nonneg hb.le (Nat.cast_nonneg _)) ha

private theorem nat_eval (p : List Nat) (t : Nat) :
    (evalNat t p : ℝ) = horner (fun z : Nat => (z:ℝ)) t p := by
  induction p with
  | nil => simp [evalNat,horner]
  | cons a p ih => simp only [evalNat,List.foldr_cons,Nat.cast_add,Nat.cast_mul,horner]; rw [←ih]; rfl

private theorem homogeneous_spec (p : List Int) (x y : Int) (r : ℝ) (hr : (x:ℝ) = r*y) :
    ((homogeneous x y p).2:ℝ) = (y:ℝ)^(p.length-1) ∧
    ((homogeneous x y p).1:ℝ) = (y:ℝ)^(p.length-1)*horner (fun z : Int => (z:ℝ)) r p := by
  induction p using List.twoStepInduction with
  | nil => simp [homogeneous,horner]
  | singleton => simp [homogeneous,horner]
  | cons_cons a b p _ ih =>
    have ⟨hd,hv⟩ := ih b
    simp only [List.length_cons,Nat.add_one_sub_one] at hd hv ⊢
    simp only [homogeneous,Int.cast_mul,Int.cast_add,hd,hv,pow_succ,horner,hr]
    constructor <;> ring

private theorem transform_den (a b h : Int) (t : ℝ) (p : List Int) :
    horner intVal t (transform (·+·) (·*·) 0 a b h h p).2 =
      ((h:ℝ)+(h:ℝ)*t)^(p.length-1) := by
  induction p using List.twoStepInduction with
  | nil => simp [transform,horner,intVal]
  | singleton => simp [transform,horner,intVal]
  | cons_cons x y p _ ih =>
    simp only [transform,eval_linear intVal (·+·) (·*·) 0 (fun _ _ => Int.cast_add ..)
      (fun _ _ => Int.cast_mul ..) (by simp [intVal]), ih y,List.length_cons,Nat.add_one_sub_one,pow_succ]
    ring

private def ratCoeffs (p : Poly) := p.rationals.map val

private theorem rat_horner (p : Poly) (r : ℝ) :
    horner (fun z : Int => (z:ℝ)) r p.coeff =
      ((p.denPred+1:Nat):ℝ) * evalPolyReal (ratCoeffs p) r := by
  obtain ⟨coeff,d⟩ := p
  induction coeff with
  | nil => simp [ratCoeffs,Poly.rationals,evalPolyReal,horner]
  | cons z zs ih =>
    simp only [ratCoeffs,Poly.rationals,evalPolyReal,List.map_cons,horner,val] at ih ⊢
    push_cast
    rw [ih]
    push_cast
    field_simp

private theorem clear_length (p : List ℚ) : (clearDen p).1.length = p.length := by
  induction p with
  | nil => rfl
  | cons z p ih => simp [clearDen,ih]

private theorem add_length (p q : List Int) :
    (addWith (·+·) p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addWith]
  | cons a p ih => cases q <;> simp [addWith,ih]

private theorem linear_length (a b : Int) (p : List Int) :
    (linear (·+·) (·*·) 0 a b p).length = p.length+1 := by
  simp [linear,add_length]

private theorem transform_length (a b H : Int) (p : List Int) :
    let q := transform (·+·) (·*·) 0 a b H H p
    q.1.length=p.length ∧ q.2.length=max 1 p.length := by
  induction p using List.twoStepInduction with
  | nil => exact ⟨rfl,rfl⟩
  | singleton => exact ⟨rfl,rfl⟩
  | cons_cons x y p _ ih =>
    obtain ⟨hn,hd⟩ := ih y
    simp [transform,add_length,linear_length,hd,hn]

private theorem envelope_spec (x y : Int) (X Y : Nat) (p : List Int)
    (hx : x.natAbs ≤ X) (hy : y.natAbs ≤ Y) :
    (homogeneous x y p).1.natAbs ≤ (envelope X Y p).1 ∧
    (homogeneous x y p).2.natAbs ≤ (envelope X Y p).2 := by
  induction p using List.twoStepInduction with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | singleton => exact ⟨le_rfl,le_rfl⟩
  | cons_cons a b p _ ih =>
    obtain ⟨hv,hd⟩ := ih b
    simp only [homogeneous,envelope]
    refine ⟨(Int.natAbs_add_le ..).trans ?_,?_⟩ <;> simp only [Int.natAbs_mul]
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hd)) (Nat.mul_le_mul hx hv)
    · exact Nat.mul_le_mul hy hd

private theorem homogeneous_mod {x y u v n : Int} (hx : x ≡ u [ZMOD n])
    (hy : y ≡ v [ZMOD n]) (p : List Int) :
    (homogeneous x y p).1 ≡ (homogeneous u v p).1 [ZMOD n] ∧
    (homogeneous x y p).2 ≡ (homogeneous u v p).2 [ZMOD n] := by
  induction p using List.twoStepInduction with
  | nil => exact ⟨.refl _,.refl _⟩
  | singleton => exact ⟨.refl _,.refl _⟩
  | cons_cons a b p _ ih =>
    obtain ⟨hv,hd⟩ := ih b
    exact ⟨((hy.mul hd).mul_left a).add (hx.mul hv),hy.mul hd⟩

private theorem eval_mono (p : List Nat) {i j : Nat} (h : i ≤ j) :
    evalNat i p ≤ evalNat j p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

private theorem eval_mod (p : List Nat) {i j : Nat} {n : Int} (h : (i:Int) ≡ j [ZMOD n]) :
    (evalNat i p : Int) ≡ (evalNat j p : Int) [ZMOD n] := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    simpa only [evalNat,List.foldr_cons,Int.natCast_add,Int.natCast_mul] using (h.mul ih).add_left (a:Int)

private theorem sample_eq (p : List Int) (a b : Int) (h s : Nat) (w : List Nat)
    (T i : Nat) (hi : i<8) :
    let peak := (envelope (a.natAbs+7*b.natAbs) (8*h) p).1
    8+peak+s*evalNat 7 w ≤ T →
    (homogeneous (a+b*T) ((h:Int)*(1+T)) p).1 = ((s*evalNat T w:Nat):Int) →
      (homogeneous (a+b*i) ((h:Int)*(1+i)) p).1 = ((s*evalNat i w:Nat):Int) := by
  intro peak hT eqn
  have modT := Int.modEq_sub (T:Int) (i:Int)
  have hm := (homogeneous_mod ((modT.mul_left b).add_left a) ((modT.add_left 1).mul_left h) p).1
  rw [eqn] at hm
  have hm' := (eval_mod w modT).mul_left (s:Int)
  rw [Int.natCast_mul] at hm
  have dvd := (hm.symm.trans hm').dvd
  apply Eq.symm
  rw [←sub_eq_zero]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd
  have hx : (a+b*i).natAbs ≤ a.natAbs+7*b.natAbs := by
    refine (Int.natAbs_add_le ..).trans ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [Nat.mul_comm 7]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : i ≤ 7)) _
  have hy : ((h:Int)*(1+i)).natAbs ≤ 8*h := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm 8]
    apply Nat.mul_le_mul_left
    omega
  have hp := (envelope_spec _ _ _ _ p hx hy).1
  have hw := Nat.mul_le_mul_left s (eval_mono w (by omega : i ≤ 7))
  have bd := Int.natAbs_sub_le ((s*evalNat i w:Nat):Int) (homogeneous (a+b*i) ((h:Int)*(1+i)) p).1
  change (homogeneous (a+b*i) ((h:Int)*(1+i)) p).1.natAbs ≤ peak at hp
  simp only [Int.natAbs_natCast] at bd
  omega

private theorem segment_spec (p : Poly) (plen : p.coeff.length=8) (lo hi : Q)
    (a b : Int) (d s T : Nat) (w : List Nat)
    (ok : checkSegment p lo hi a b d s T w = true) :
    checkBernstein1D (ratCoeffs p) (val lo) (val hi) = true := by
  simp only [checkSegment,Bool.and_eq_true,val_eqv,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hl,hu⟩,hab⟩,hw⟩,hT⟩,ev⟩ := ok
  let l := val lo
  let u := val hi
  let H : Int := l.den*(u.den:Int)
  let al := l.num*(u.den:Int)
  let bu := u.num*(l.den:Int)
  let D := (clearDen (ratCoeffs p)).2
  let c := (clearDen (ratCoeffs p)).1
  let row := (transform (·+·) (·*·) 0 al bu H H c).1
  have hD : 0 < D := (clear_spec (ratCoeffs p) 0).1
  have hH : 0 < (H:ℝ) := by dsimp [H]; exact_mod_cast Nat.mul_pos l.den_pos u.den_pos
  have al_spec : (al:ℝ) = (l:ℝ)*H := by
    dsimp [al,H]; push_cast; rw [Rat.cast_def]; field_simp
  have bu_spec : (bu:ℝ) = (u:ℝ)*H := by
    dsimp [bu,H]; push_cast; rw [Rat.cast_def]; field_simp
  have hl' : (a:ℝ) = (l:ℝ)*(d+1) := by dsimp [l]; rw [hl]; simp [val]; field_simp
  have hu' : (b:ℝ) = (u:ℝ)*(d+1) := by dsimp [u]; rw [hu]; simp [val]; field_simp
  have clen : c.length=8 := by simp [c,clear_length,ratCoeffs,Poly.rationals,plen]
  have rlen : row.length=8 := (transform_length al bu H c).1.trans clen
  simp only [checkBernstein1D,checkIntOn,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨?_,?_⟩
  · rw [hl,hu]; simp only [val]; exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)
  apply interpolate row w ((d+1:ℝ)^7*(p.denPred+1)) ((H:ℝ)^7*D*(s+1)) rlen hw
    (by positivity) (by positivity)
  intro i
  let t : ℝ := i.val
  let r := ((l:ℝ)+u*t)/(1+t)
  have ht : 0 < 1+t := by dsimp [t]; positivity
  have hr : r*(1+t) = (l:ℝ)+u*t := div_mul_cancel₀ _ ht.ne'
  have ht' : (al:ℝ)+bu*t = r*((H:ℝ)+H*t) := by rw [al_spec,bu_spec]; linear_combination H*hr.symm
  have he := (transform_spec intVal (·+·) (·*·) 0 (fun _ _ => Int.cast_add ..)
      (fun _ _ => Int.cast_mul ..) (by simp [intVal]) al bu H H t r ht'
      (by dsimp [t]; positivity) c).2
  rw [transform_den, clen] at he
  have hc := (clear_spec (ratCoeffs p) r).2
  change horner intVal r c = (D:ℝ)*evalPolyReal (ratCoeffs p) r at hc
  rw [hc] at he
  have e := sample_eq p.coeff a b (d+1) (s+1) w T i.val i.isLt hT ev
  have e' := congrArg (fun z : Int => (z:ℝ)) e
  have hh := (homogeneous_spec p.coeff (a+b*i.val) (((d+1:Nat):Int)*(1+i.val)) r
    (by push_cast; rw [hl',hu']; change _ = r*((d+1)*(1+t)); linear_combination (d+1:ℝ)*hr.symm)).2
  rw [plen,rat_horner] at hh
  rw [hh] at e'
  push_cast at e'
  rw [nat_eval] at e'
  change _ = _ * horner (fun z : Nat => (z:ℝ)) t w at e'
  change _ * horner intVal t row = _ * horner (fun z : Nat => (z:ℝ)) t w
  change horner intVal t row = _ at he
  rw [he]
  change (d+1:ℝ)^7*(p.denPred+1)*((D:ℝ)*evalPolyReal (ratCoeffs p) r*((H:ℝ)+H*t)^7) = _
  change (((d:ℝ)+1)*(1+t))^7*((p.denPred+1)*evalPolyReal (ratCoeffs p) r) =
    ((s:ℝ)+1)*horner (fun z : Nat => (z:ℝ)) t w at e'
  rw [show (H:ℝ)+H*t = H*(1+t) by ring, mul_pow]
  rw [mul_pow] at e'
  calc
    _ = ((H:ℝ)^7*D) * (((d+1)^7*(1+t)^7)*((p.denPred+1)*evalPolyReal (ratCoeffs p) r)) := by ring
    _ = _ := by rw [e']; ring

private theorem intervals_spec (p : Poly) (plen : p.coeff.length=8) (lo hi : Q) (n : Nat)
    (w : Intervals) (ok : checkIntervals p lo hi n w = true) :
    checkFarInterval (ratCoeffs p) (val lo) (val hi) n = true := by
  induction n generalizing lo hi w with
  | zero =>
    cases w with
    | split => simp [checkIntervals] at ok
    | direct => simp [checkIntervals] at ok
    | segment => exact segment_spec _ plen _ _ _ _ _ _ _ _ ok
  | succ n ih =>
    simp only [checkFarInterval,Bool.or_eq_true,Bool.and_eq_true]
    cases w with
    | direct => simp [checkIntervals] at ok
    | segment => exact Or.inl (segment_spec _ plen _ _ _ _ _ _ _ _ ok)
    | split l r =>
      simp only [checkIntervals,Bool.and_eq_true] at ok
      exact Or.inr ⟨by simpa using ih lo ((lo+hi)/2) l ok.1,
                    by simpa using ih ((lo+hi)/2) hi r ok.2⟩

private theorem polys_spec (xs ys : List Q) (ok : xs.isEqv ys Q.eqv = true) :
    xs.map val = ys.map val := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at ok
    | cons y ys => simp [List.isEqv] at ok; simp [ok.1,ih ys ok.2]

private theorem addRow_eq (p q : List Int) :
    addRow p q = addWith (·+·) p q := by
  induction p generalizing q <;> cases q <;> simp_all [addRow,addWith]

private theorem linearRow_eq (a b : Int) (p : List Int) :
    linearRow a b p = linear (·+·) (·*·) 0 a b p := by simp [linearRow,linear,addRow_eq]

private theorem transformRow_eq (a b h : Int) (p : List Int) :
    transformRow a b h p = transform (·+·) (·*·) 0 a b h h p := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons u v p _ ih => simp [transformRow,transform,ih v,linearRow_eq,addRow_eq]

private theorem clearRow_eq (p : List ℚ) : clearRow p = clearDen p := by
  induction p <;> simp_all [clearRow,clearDen]

private theorem directCover_eq (p : List ℚ) (lo hi : ℚ) (n : Nat) :
    directCover (clearRow p).1 lo hi n = checkFarInterval p lo hi n := by
  induction n generalizing lo hi <;>
    simp_all [directCover,directBern,checkFarInterval,checkBernstein1D,checkIntOn,
      transformRow_eq,clearRow_eq]

private theorem corner_spec (a b r s g B m u v lo hi : Q) (w : Corner)
    (ok : checkCorner (farPoly a b r s g B m u v) lo hi w = true) :
    checkFarInterval (LithiumDianion.farPoly (val a) (val b) (val r) (val s) (val g)
      (val B) (val m) (val u) (val v)) (val lo) (val hi) 8 = true := by
  have h : checkFarInterval ((farPoly a b r s g B m u v).map val) (val lo) (val hi) 8 = true := by
    obtain ⟨poly,cover⟩ := w
    cases cover with
    | direct => exact (directCover_eq _ _ _ _).symm.trans ok
    | _ =>
      simp only [checkCorner,Bool.and_eq_true] at ok
      have hp := polys_spec _ _ ok.1
      have plen := congrArg List.length hp
      simp only [List.length_map,Poly.rationals,farPoly,List.length_cons,List.length_nil] at plen
      have hs := intervals_spec _ plen.symm _ _ _ _ ok.2
      simpa only [ratCoeffs,←hp] using hs
  change checkFarInterval _ _ _ 8 = true
  convert h using 2
  simp only [farPoly,LithiumDianion.farPoly,List.map_cons,List.map_nil,val_add,val_neg,val_sq,val_sub,val_div,val_mul,val_beta,num0,num1,num2,num3,num6]

open private quadratic from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Coordinate

@[simp] private theorem minQuad_spec (a b c l u : Q) :
    val (minQuad a b c l u) = LithiumDianion.minQuad (val a) (val b) (val c) (val l) (val u) := by
  simp [minQuad,LithiumDianion.minQuad,quadratic,apply_ite val, and_assoc]

private def angular (p : Angular) : PairCertificate :=
  ⟨val p.z,val p.u,val p.v,val p.cut,val p.dl,val p.du⟩

private theorem angular_spec (l h L H g B : Q) (p : Angular) (w : Bool → Bool → Corner)
    (ok : checkAngular l h L H g B p w = true) :
    checkPairCertificate (val l) (val h) (val L) (val H) (val g) (val B) (angular p) = true := by
  simp only [checkAngular,Bool.and_eq_true] at ok
  obtain ⟨⟨basic,corners⟩,close⟩ := ok
  simp only [checkPairCertificate,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [angular,and_assoc] using basic
  · simp only [checkFarCorners,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
      Bool.false_eq_true,ite_false,ite_true] at corners
    let get (r s : Q) (c : Corner) := corner_spec ((l+h)/2) ((L+H)/2) r s g B p.z p.u p.v p.dl (((l+h)/2)+((L+H)/2)) c
    exact ⟨⟨by simpa [angular] using get l L _ corners.1.1,
             by simpa [angular] using get l H _ corners.1.2⟩,
           ⟨by simpa [angular] using get h L _ corners.2.1,
             by simpa [angular] using get h H _ corners.2.2⟩⟩
  · simpa [angular,and_assoc] using close

private def coords (v : Vec) : Index → ℚ := fun i => val (v i)
private def field (f : Field) : BartaField := ⟨coords f.c,fun i => coords (f.edges i),coords f.s⟩
private def support : Support → Li5PairProof
  | .triangle => .triangle
  | .gram k p => .gram (val k) (val p)
  | .angular p _ => .angular (angular p)
def toLeaf (l : Leaf) : Li5Leaf where
  outer := l.outer
  field := field l.field
  distanceRows := l.dist.map coords
  dipoleRows := l.dip.map coords
  quadrupoleRows := l.quad.map coords
  support i j := support (l.support i j)
  lower := coords l.lower

@[simp] private theorem sum5_spec (f : Vec) : val (sum5 f) = ∑ i, val (f i) := by
  simp [sum5,Fin.sum_univ_five]
@[simp] private theorem qsum_spec (p : List Q) : val (qsum p) = (p.map val).sum := by
  induction p with
  | nil => exact num0
  | cons x p ih => simp only [qsum,List.foldr_cons,List.map_cons,List.sum_cons,val_add]; exact congrArg _ ih
@[simp] private theorem gram_spec (rows : List Vec) (i j : I) :
    val (gram rows i j) = gramEntry (rows.map coords) i j := by
  simp [gram,gramEntry,coords,Function.comp_def]
@[simp] private theorem K_spec (f : Field) (i j : I) : val (f.K i j) = (field f).K i j := by
  by_cases h : i=j <;> by_cases k : i ≤ j <;>
    simp [Field.K,BartaField.K,field,coords,h,k,min_def,max_def]
@[simp] private theorem constant_spec (f : Field) : val f.constant = (field f).constant := by
  simp [Field.constant,BartaField.constant,field,coords]
@[simp] private theorem gamma_spec (f : Field) (i j : I) :
    val (f.gamma i j) = (field f).gamma i j := by
  simp [Field.gamma,BartaField.gamma,field,coords]

open private LithiumDianion.pairLine LithiumDianion.exterior LithiumDianion.checkPair gCoeff LithiumDianion.totalConstant LithiumDianion.totalSlope LithiumDianion.totalQuad PairLine PairLine.z PairLine.u PairLine.v
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Leaf

private theorem line_spec (b : PureBox) (l : Leaf) (i j : I) :
    let x := Legacy.pairLine b l i j
    let y := LithiumDianion.pairLine (toLi5Box b) (toLeaf l) i j
    val x.z = PairLine.z y ∧ val x.u = PairLine.u y ∧ val x.v = PairLine.v y := by
  cases hs : l.support i j <;>
    simp [Legacy.pairLine,LithiumDianion.pairLine,toLeaf,support,hs,angular,
      Legacy.exterior,LithiumDianion.exterior,apply_ite val,toLi5Box, PureBox.mid,Li5Box.mid]

private theorem pair_spec (b : PureBox) (l : Leaf) (i j : I) (ok : Legacy.checkPair b l i j = true) :
    LithiumDianion.checkPair (toLi5Box b) (toLeaf l) i j = true ∧
    let z := l.line i j
    let y := LithiumDianion.pairLine (toLi5Box b) (toLeaf l) i j
    val z.z = PairLine.z y ∧ val z.u = PairLine.u y ∧ val z.v = PairLine.v y := by
  simp only [Legacy.checkPair,Bool.and_eq_true,val_eqv,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hg,hB⟩,hz⟩,hu⟩,hv⟩,hc⟩ := ok
  have hy := line_spec b l i j
  refine ⟨?_,hz.trans hy.1,hu.trans hy.2.1,hv.trans hy.2.2⟩
  simp only [val_sub,val_mul,num2,gamma_spec,gram_spec] at hg hB
  cases hs : l.support i j with
  | triangle =>
    simpa [hs,LithiumDianion.checkPair,toLeaf,support,gCoeff,←hg,←hB,toLi5Box,PureBox.mid,Li5Box.mid,and_assoc] using hc
  | gram k p =>
    simpa [hs,LithiumDianion.checkPair,toLeaf,support,gCoeff,←hg,←hB,Legacy.exterior,
      LithiumDianion.exterior,toLi5Box,PureBox.mid,Li5Box.mid,and_assoc] using hc
  | angular p w =>
    simp only [hs,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,gram_spec,num0] at hc
    have ho : Legacy.exterior l i = false := hc.1.1
    simpa [hs,LithiumDianion.checkPair,toLeaf,support,gCoeff,←hg,←hB,
      toLi5Box,hc.1.2] using And.intro (show LithiumDianion.exterior (toLeaf l) i = false from ho)
        (angular_spec _ _ _ _ _ _ _ _ hc.2)

private def cell (c : Cell) : ScreenCell := ⟨val c.lo,val c.hi,val c.m,val c.c⟩
private theorem cells_spec : screenCells.map cell = LithiumDianion.screenCells := by decide +kernel
private theorem quadratic_spec (a b c l u f : Q) :
    checkQuadratic a b c l u f = LithiumDianion.checkQuadratic
      (val a) (val b) (val c) (val l) (val u) (val f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkQuadratic,LithiumDianion.checkQuadratic,Bool.or_eq_true,val_lt,val_le,
    minQuad_spec,decide_eq_true_eq]

private theorem coordinate_spec (lo hi q m b d lam f : Q) :
    checkCoordinate lo hi q m b d lam f =
      LithiumDianion.checkCoordinate (val lo) (val hi) (val q) (val m) (val b) (val d) (val lam) (val f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCoordinate, LithiumDianion.checkCoordinate, ←cells_spec, List.all_map,
    Function.comp_def, Bool.and_eq_true,List.all_eq_true,quadratic_spec,
    val_le,decide_eq_true_eq,val_min,val_max,val_add,val_sub,val_neg,val_mul,val_div,val_sq,num0,num2,num700]
  rfl

private theorem moments_spec (i : I) :
    (val (moments i).1,val (moments i).2.1,val (moments i).2.2) = li5MomentParams i := by
  fin_cases i <;> decide +kernel

theorem leaf_sound (b : PureBox) (l : Leaf) (ok : checkLeaf b l = true) :
    checkLi5Leaf (toLi5Box b) (toLeaf l) = true := by
  simp only [checkLeaf,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨prs,cs⟩,level⟩ := ok
  have hp (i j : I) (h : (i,j) ∈ pairs) := pair_spec b l i j (prs (i,j) h)
  have hz : (pairs.map fun (i,j) => val (l.line i j).z) =
      (li5Pairs.map fun (i,j) => PairLine.z (LithiumDianion.pairLine (toLi5Box b) (toLeaf l) i j)) :=
    List.map_congr_left (fun ⟨i,j⟩ h => (hp i j h).2.1)
  have hm (i : I) : val (slope l i) = LithiumDianion.totalSlope (toLi5Box b) (toLeaf l) i := by
    simp only [slope,LithiumDianion.totalSlope,val_add,val_neg,num3,qsum_spec,List.map_map]
    congr 1
    · simp [Legacy.exterior,LithiumDianion.exterior,toLeaf,apply_ite val]
    · congr 1
      apply List.map_congr_left
      rintro ⟨j,k⟩ h
      have lines := (hp j k h).2
      simp [apply_ite val,lines]
  have ht : val (total l) = LithiumDianion.totalConstant (toLi5Box b) (toLeaf l) := by
    simpa [total,LithiumDianion.totalConstant,toLeaf,Function.comp_def,List.map_map] using
      congrArg (fun v : List ℚ => (field l.field).constant -
        (∑ i, (gramEntry (l.dip.map coords) i i + gramEntry (l.quad.map coords) i i)) + v.sum) hz
  simp only [checkLi5Leaf,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨fun ⟨i,j⟩ h => (hp i j h).1,?_⟩,?_⟩
  · intro i hi
    have hc := cs i hi
    generalize he : moments i = m at hc
    obtain ⟨b₀,d,v⟩ := m
    have he' := moments_spec i
    rw [he] at he'
    simp only [val_eqv,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hm',hq⟩,h0⟩,hl⟩,hcap⟩,hcoord⟩ := hc
    rw [coordinate_spec,hm',hm,hq] at hcoord
    rw [←he']
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa [field,toLeaf,coords] using h0
    · simpa [toLi5Box] using hl
    · simpa [field,toLeaf,coords,toLi5Box] using hcap
    · simpa [LithiumDianion.totalQuad,toLeaf,coords,toLi5Box] using hcoord
  · simpa [ht,toLeaf,coords] using level

end Legacy


/-! Packed signed digits. At each step both the low bit test and the
    quotient for the remaining slots are taken on nonnegative naturals. -/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

private def guards : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^383 + base * guards n

private theorem guards_eq : guards 150 = mask := by decide +kernel

private theorem radix : base = 2^384 := by decide +kernel

private theorem highBit (x y u v : ℕ) (hx : x < base) (hu : u < base)
    (ok : (x + base*y) &&& (u + base*v) = (u + base*v)) :
    (u.testBit 383 = true → x.testBit 383 = true) ∧ y &&& v = v := by
  have low (a b : ℕ) (ha : a < base) :
      (a + base*b).testBit 383 = a.testBit 383 := by
    have h := Nat.testBit_mod_two_pow (a+base*b) 384 383
    rw [← radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha] at h
    exact h.symm
  have tail (a b i : ℕ) (ha : a < base) :
      (a + base*b).testBit (384+i) = b.testBit i := by
    rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, ← radix,
      Nat.add_mul_div_left _ _ (by rw [radix]; positivity), Nat.div_eq_of_lt ha, zero_add]
  constructor
  · intro h
    have e := congrArg (fun t : ℕ => t.testBit 383) ok
    simpa only [Nat.testBit_and, low _ _ hx, low _ _ hu, h, Bool.and_true] using e
  · apply Nat.eq_of_testBit_eq
    intro i
    have e := congrArg (fun t : ℕ => t.testBit (384+i)) ok
    simpa only [Nat.testBit_and, tail _ _ _ hx, tail _ _ _ hu] using e

private theorem extract (n : ℕ) (c : ℕ → ℤ)
    (hc : ∀ k < n, |c k| < (base : ℤ) / 2) :
    let x := (∑ k ∈ Finset.range n, c k * (base : ℤ)^k) + guards n
    0 ≤ x ∧ (x.toNat &&& guards n = guards n → ∀ k < n, 0 ≤ c k) := by
  induction n generalizing c with
  | zero => simp [guards]
  | succ n ih =>
    let y := (∑ k ∈ Finset.range n, c (k+1) * (base : ℤ)^k) + guards n
    obtain ⟨hy,he⟩ := ih (fun k => c (k+1)) fun k hk => hc _ (by omega)
    let a : ℤ := c 0 + (2:ℤ)^383
    have h := abs_lt.mp (hc 0 (Nat.zero_lt_succ _))
    have hb : (base : ℤ) = 2*(2:ℤ)^383 := by decide +kernel
    have ha : 0 ≤ a := by unfold a; omega
    have ha' : a.toNat < base := by unfold a; omega
    have eqn : (∑ k ∈ Finset.range (n+1), c k * (base : ℤ)^k) + guards (n+1) =
        a + base*y := by
      rw [Finset.sum_range_succ', guards]
      simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, y, a]
      push_cast
      ring
    dsimp only
    rw [eqn]
    refine ⟨add_nonneg ha (mul_nonneg (by positivity) hy), ?_⟩
    intro ok k hk
    rw [Int.toNat_add ha (mul_nonneg (by positivity) hy), Int.toNat_mul
      (by positivity) hy, Int.toNat_natCast, guards] at ok
    obtain ⟨hl,ht⟩ := highBit _ _ _ _ ha' (by decide +kernel) ok
    cases k with
    | zero =>
      have pos := hl (by decide +kernel)
      by_contra! hn
      have bad := Nat.testBit_lt_two_pow (show a.toNat < 2^383 by unfold a; omega)
      rw [bad] at pos
      contradiction
    | succ k => exact he ht k (by omega)

/-- A single successful mask check certifies all 150 signed slots. -/
theorem kronecker_nonneg (c : ℕ → ℤ)
    (hc : ∀ k < 150, |c k| < (base : ℤ)/2)
    (ok : ((((∑ k ∈ Finset.range 150, c k * (base : ℤ)^k) + mask).toNat &&& mask)
      == mask) = true) : ∀ k < 150, 0 ≤ c k := by
  apply (extract 150 c hc).2
  rw [guards_eq]
  exact eq_of_beq ok

/-! Homogeneous Bernstein forms. Tracking the two weights separately makes
    evaluation at either endpoint valid without a limiting argument. -/

private structure Degree where
  x : ℕ
  y : ℕ
  t : ℕ

private def Degree.plus (d e : Degree) : Degree := ⟨d.x+e.x,d.y+e.y,d.t+e.t⟩
private def Degree.fits (i d : Degree) := i.x ≤ d.x ∧ i.y ≤ d.y ∧ i.t ≤ d.t
private def Degree.slot (i : Degree) := i.x+5*i.y+25*i.t

private structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

private def Weights.good (w : Weights) :=
  0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ 0 ≤ w.d ∧ 0 ≤ w.e ∧ 0 ≤ w.f

private noncomputable def wt (w : Weights) (d i : Degree) :=
  w.a^(d.x-i.x)*w.b^i.x * (w.c^(d.y-i.y)*w.d^i.y) * (w.e^(d.t-i.t)*w.f^i.t)

private theorem wt_mul {d e i j : Degree} (w : Weights) (a : i.fits d) (b : j.fits e) :
    wt w (d.plus e) (i.plus j) = wt w d i * wt w e j := by
  unfold Degree.fits at a b
  simp only [wt, Degree.plus, show d.x+e.x-(i.x+j.x) = d.x-i.x+(e.x-j.x) by omega,
    show d.y+e.y-(i.y+j.y) = d.y-i.y+(e.y-j.y) by omega,
    show d.t+e.t-(i.t+j.t) = d.t-i.t+(e.t-j.t) by omega, pow_add]
  ring

/-- A finite expansion before collection of like monomials. -/
private def Bern (w : Weights) (d : Degree) (p : ℤ) (r : ℝ) (s : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (i : ι → Degree) (c : ι → ℤ),
    (∀ j, (i j).fits d) ∧ (∑ j, c j * (base : ℤ)^(i j).slot) = p ∧
    (∑ j, (c j : ℝ) * wt w d (i j)) = r ∧ (∑ j, |c j|) ≤ s

namespace Bern
variable {w : Weights} {d e : Degree} {p q s t : ℤ} {r u : ℝ}

private theorem add (h : Bern w d p r s) (k : Bern w d q u t) :
    Bern w d (p+q) (r+u) (s+t) := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  obtain ⟨κ,_,j,b,hj,hq,hu,ht⟩ := k
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim i j, Sum.elim c b, ?_, ?_, ?_, ?_⟩
  · rintro (x|x)
    · exact hi x
    · exact hj x
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using congrArg₂ (·+·) hp hq
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using congrArg₂ (·+·) hr hu
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using add_le_add hs ht

private theorem sub (h : Bern w d p r s) (k : Bern w d q u t) :
    Bern w d (p-q) (r-u) (s+t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  apply h.add
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := k
  exact ⟨ι, inferInstance, i, fun a => -c a, hi, by simp [hp], by simp [hr], by simpa⟩

private theorem mul (h : Bern w d p r s) (k : Bern w e q u t) :
    Bern w (d.plus e) (p*q) (r*u) (s*t) := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  obtain ⟨κ,_,j,b,hj,hq,hu,ht⟩ := k
  refine ⟨ι × κ, inferInstance, fun a => (i a.1).plus (j a.2), fun a => c a.1*b a.2,
    ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨Nat.add_le_add (hi a.1).1 (hj a.2).1,
      Nat.add_le_add (hi a.1).2.1 (hj a.2).2.1, Nat.add_le_add (hi a.1).2.2 (hj a.2).2.2⟩
  · rw [← hp, ← hq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [show ((i a).plus (j b')).slot = (i a).slot + (j b').slot by
      simp only [Degree.plus,Degree.slot]; omega, pow_add]
    ring
  · rw [← hr, ← hu, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [wt_mul w (hi a) (hj b'), Int.cast_mul]
    ring
  · refine le_trans ?_ (mul_le_mul hs ht (by positivity) ((show 0 ≤ ∑ a, |c a| by positivity).trans hs))
    simp only [Fintype.sum_prod_type, abs_mul, Finset.sum_mul, Finset.mul_sum]
    exact le_of_eq Finset.sum_comm

private theorem square (h : Bern w d p r s) :
    Bern w (d.plus d) (isq p) (r^2) (isq s) := by rw [sq]; exact h.mul h

private theorem scale (z : ℤ) (h : Bern w d p r s) :
    Bern w d (z*p) (z*r) (z.natAbs*s) := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  refine ⟨ι,inferInstance,i,fun a => z*c a,hi,?_,?_,?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, hp]
  · simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum, hr]
  · simp only [abs_mul, ← Finset.mul_sum, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private theorem bound (h : Bern w d p r s) (hst : s ≤ t) : Bern w d p r t := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  exact ⟨ι,inferInstance,i,c,hi,hp,hr,hs.trans hst⟩

private theorem line (w : Weights) (d : Degree) (l h : ℤ) :
    Bern w d (l+h*(base:ℤ)^d.slot)
      ((l:ℝ)*wt w d ⟨0,0,0⟩+h*wt w d d) (|l|+|h|) := by
  refine ⟨Bool,inferInstance,fun a => if a then d else ⟨0,0,0⟩,fun a => if a then h else l,
    ?_,?_,?_,?_⟩
  · intro a; cases a <;> simp [Degree.fits]
  · simp [Degree.slot,add_comm]
  · simp [add_comm]
  · simp [add_comm]
end Bern

private def unpack (k : ℕ) : Degree := ⟨k%5,k/5%5,k/25⟩

/-- The basis is homogeneous in each of three pairs of nonnegative weights.
    No strict inequalities or division by the length of a side are needed. -/
theorem bernstein_nonneg (c : ℕ → ℤ) (hc : ∀ k < 150, 0 ≤ c k)
    {a b d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ ∑ k ∈ Finset.range 150, (c k:ℝ) *
      (a^(4-k%5)*b^(k%5) * (d^(4-k/5%5)*e^(k/5%5)) * (f^(5-k/25)*g^(k/25))) := by
  refine Finset.sum_nonneg fun i hi => ?_
  have := hc i (Finset.mem_range.mp hi)
  positivity

private theorem Bern.positive {w : Weights} {p s : ℤ} {r : ℝ}
    (h : Bern w ⟨4,4,5⟩ p r s) (hw : w.good) (hs : s < (base : ℤ)/2)
    (ok : (((p+mask).toNat &&& mask) == mask) = true) : 0 ≤ r := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hc⟩ := h
  let v := fun k => ∑ a, if (i a).slot = k then c a else 0
  have hslot (a : ι) : (i a).slot ∈ Finset.range 150 ∧ unpack (i a).slot = i a := by
    have ha := hi a
    generalize i a = z at *
    obtain ⟨x,y,t⟩ := z
    simp only [Degree.fits] at ha
    simp only [Finset.mem_range,Degree.slot,unpack,Degree.mk.injEq]
    omega
  have hmem (a : ι) := (hslot a).1
  have hval : ∑ k ∈ Finset.range 150, v k * (base:ℤ)^k = p := by
    simp only [v,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, hmem, ite_true] using hp
  have hbound (k : ℕ) (_ : k < 150) : |v k| < (base:ℤ)/2 := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hc hs)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
      split <;> simp)
  have cv := kronecker_nonneg v hbound (by rw [hval]; exact ok)
  have hreal : ∑ k ∈ Finset.range 150, (v k:ℝ) * wt w ⟨4,4,5⟩ (unpack k) = r := by
    simp only [v,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, hmem, ite_true, show ∀ a, unpack (i a).slot = i a from fun a => (hslot a).2] using hr
  obtain ⟨ha,hb,hd,he,hf,hg⟩ := hw
  rw [← hreal]
  exact bernstein_nonneg v cv ha hb hd he hf hg

private theorem xline (w : Weights) (l h : ℤ) :
    Bern w ⟨1,0,0⟩ (l+h*base) ((l:ℝ)*w.a+h*w.b) (|l|+|h|) := by
  simpa [Degree.slot,wt] using Bern.line w ⟨1,0,0⟩ l h
private theorem yline (w : Weights) (l h : ℤ) :
    Bern w ⟨0,1,0⟩ (l+h*((1:ℕ) <<< 1920)) ((l:ℝ)*w.c+h*w.d) (|l|+|h|) := by
  have hy : (base:ℤ)^5 = ((1:ℕ) <<< 1920) := by decide +kernel
  simpa [Degree.slot,wt,hy] using Bern.line w ⟨0,1,0⟩ l h
private theorem tline (w : Weights) (l h : ℤ) :
    Bern w ⟨0,0,1⟩ (l+h*((1:ℕ) <<< 9600)) ((l:ℝ)*w.e+h*w.f) (|l|+|h|) := by
  have ht : (base:ℤ)^25 = ((1:ℕ) <<< 9600) := by decide +kernel
  simpa [Degree.slot,wt,ht] using Bern.line w ⟨0,0,1⟩ l h

/-- Squared pair inequality after clearing the radial and angular denominators. -/
noncomputable def physical (x y r t w : ℝ) (q u v m g b : ℤ) : ℝ :=
  let n := x^2+y^2
  let D := n*w-2*x*y*t
  let A := 2*n+5*r^2
  let P := (m*r+u*x+v*y)*w^2-g*r*t*w+b*r*(3*t^2-w^2)
  (A*q*w^2)^2*w-4*D*P^2

private theorem combineForms {w : Weights} (q u v m g b : ℤ)
    {X Y R T W xx yy rr : ℤ} {x y r t f : ℝ}
    (hx : Bern w ⟨1,1,0⟩ X x xx) (hy : Bern w ⟨1,1,0⟩ Y y yy)
    (hr : Bern w ⟨1,1,0⟩ R r rr) (ht : Bern w ⟨0,0,1⟩ T t 1024)
    (hf : Bern w ⟨0,0,1⟩ W f 1024) (hq : 0 < q) :
    let n := isq X+isq Y
    let D := n*W-2*X*Y*T
    let A := 2*n+5*isq R
    let P := (m*R+u*X+v*Y)*isq W - g*R*T*W + b*R*(3*isq T-isq W)
    let F := isq (A*q*isq W)*W - 4*D*isq P
    let tt : ℤ := 1024
    let nn := isq xx+isq yy
    let boundP := (m.natAbs*rr+u.natAbs*xx+v.natAbs*yy+(g.natAbs+4*b.natAbs : Nat)*rr)*isq tt
    let bound := isq ((2*nn+5*isq rr)*q*isq tt)*tt + 4*isq (xx+yy)*tt*isq boundP
    Bern w ⟨4,4,5⟩ F (physical x y r t f q u v m g b) bound := by
  have hn := hx.square.add hy.square
  have hD := (hn.mul hf).sub (((hx.scale 2).mul hy).mul ht)
  have hA := (hn.scale 2).add (hr.square.scale 5)
  have hP := (((((hr.scale m).add (hx.scale u)).add (hy.scale v)).mul hf.square).sub
    (((hr.scale g).mul ht).mul hf)).add ((hr.scale b).mul ((ht.square.scale 3).sub hf.square))
  have hF := ((((hA.scale q).mul hf.square).square).mul hf).sub ((hD.scale 4).mul hP.square)
  simp only [Int.cast_ofNat,Int.natCast_natAbs,abs_of_pos hq,
    show |(2:ℤ)| = 2 by decide, show |(3:ℤ)| = 3 by decide,
    show |(4:ℤ)| = 4 by decide, show |(5:ℤ)| = 5 by decide] at hF
  dsimp only [physical]
  rw [mul_comm _ q, mul_comm _ (q:ℝ)]
  apply hF.bound
  simp only [isq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
  exact le_of_eq (by ring)

private theorem bary (x l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ l*a+h*b = x := by
  rcases (hl.trans hh).eq_or_lt with he|he
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have hd := sub_pos.mpr he
  refine ⟨(h-x)/(h-l),(x-l)/(h-l),div_nonneg (sub_nonneg.mpr hh) hd.le,
    div_nonneg (sub_nonneg.mpr hl) hd.le,?_,?_⟩ <;> field_simp <;> ring

/-- Closed radial intervals and a closed angular segment, including zero widths. -/
theorem checkSeg_nonneg (l h L H d q u v m g b a z : ℤ)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hd : 0 < d) (hq : 0 < q)
    (ha : -512 ≤ a) (hz : z ≤ 512) (ok : checkSeg l h L H d q u v m g b a z = true)
    (x y t : ℝ) (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (hy : (L:ℝ) ≤ d*y ∧ d*y ≤ H)
    (ht : (a:ℝ) ≤ 512*t ∧ 512*t ≤ z) :
    0 ≤ physical (d*x) (d*y) d (512*t) 512 q u v m g b := by
  obtain ⟨i,j,hi,hj,e₁,r₁⟩ := bary _ _ _ hx.1 hx.2
  obtain ⟨k,n,hk,hn,e₂,r₂⟩ := bary _ _ _ hy.1 hy.2
  obtain ⟨o,p,ho,hp,e₃,r₃⟩ := bary _ _ _ ht.1 ht.2
  let w : Weights := ⟨i,j,k,n,o,p⟩
  have hh : l ≤ h := by exact_mod_cast hx.1.trans hx.2
  have hH : L ≤ H := by exact_mod_cast hy.1.trans hy.2
  have haz : a ≤ z := by exact_mod_cast ht.1.trans ht.2
  have x₀ : Bern w ⟨1,0,0⟩ (1+base) 1 2 := by
    simpa [w,e₁] using xline w 1 1
  have y₀ : Bern w ⟨0,1,0⟩ (1+((1:ℕ) <<< 1920 : ℕ) : ℤ) 1 2 := by
    simpa [w,e₂] using yline w 1 1
  have t₀ : Bern w ⟨0,0,1⟩ (1+((1:ℕ) <<< 9600 : ℕ) : ℤ) 1 2 := by
    simpa [w,e₃] using tline w 1 1
  have ex := (xline w l h).mul y₀
  have ey := (yline w L H).mul x₀
  have er := (x₀.scale d).mul y₀
  have et := (tline w a z).bound (show |a|+|z| ≤ 1024 by
    have := abs_le.mpr (show -512 ≤ a ∧ a ≤ 512 by omega)
    have := abs_le.mpr (show -512 ≤ z ∧ z ≤ 512 by omega)
    omega)
  have ef := t₀.scale 512
  simp only [w, r₁, r₂, r₃, mul_one, Int.cast_ofNat, Int.natCast_natAbs,
    abs_of_nonneg hl, abs_of_nonneg hL, abs_of_nonneg (hl.trans hh),
    abs_of_nonneg (hL.trans hH), abs_of_pos hd, show |(512:ℤ)| = 512 by decide] at ex ey er et ef
  rw [mul_comm _ (2:ℤ)] at ex ey
  rw [show d*2*2 = 4*d by ring] at er
  have rep := combineForms q u v m g b ex ey er et ef hq
  simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact rep.positive ⟨hi,hj,hk,hn,ho,hp⟩ ok.1 ok.2

private theorem physical_imp (x y D t : ℝ) (d q u v m g b : ℤ)
    (hd : 0 < d) (hq : 0 < q) (hD : 0 < D)
    (he : D^2 = x^2+y^2-2*x*y*t)
    (h : 0 ≤ physical (d*x) (d*y) d (512*t) 512 q u v m g b) :
    (m:ℝ)/q+(u:ℝ)/q*x+(v:ℝ)/q*y ≤
      (5/2+x^2+y^2)/D+(g:ℝ)/q*t-(b:ℝ)/q*(3*t^2-1) := by
  let A := (5/2+x^2+y^2)*q
  let P := m+u*x+v*y-g*t+b*(3*t^2-1)
  have e : physical (d*x) (d*y) d (512*t) 512 q u v m g b =
      (4*(d:ℝ)^4*512^5) * (A^2-(D*P)^2) := by
    rw [mul_pow D, he]
    unfold A P physical
    ring
  rw [e] at h
  have k := sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))
  have hA : 0 ≤ A := by unfold A; positivity
  have hp := (le_abs_self (D*P)).trans ((sq_le_sq.mp k).trans (abs_le.mpr ⟨by linarith,le_rfl⟩))
  dsimp [A,P] at hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  field_simp
  linarith only [hp]

/-- Every successive segment starts at the previous right endpoint. -/
theorem cover_sound (f : ℤ → ℤ → Bool) (w a n : ℕ) (h : cover f w a n = true)
    (t : ℝ) (hl : (a:ℝ)-512 ≤ 512*t) (ht : t ≤ 1) :
    ∃ i j : ℤ, -512 ≤ i ∧ j ≤ 512 ∧ f i j = true ∧ (i:ℝ) ≤ 512*t ∧ 512*t ≤ j := by
  induction n generalizing w a with
  | zero => simp [cover] at h
  | succ n ih =>
    simp only [cover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨_,h1⟩,h2⟩,h3⟩ := h
    by_cases h4 : 512*t ≤ ((w%2048:ℕ):ℝ)-512
    · exact ⟨(a:ℤ)-512,((w%2048:ℕ):ℤ)-512,by omega,by omega,h2,by push_cast; exact hl,by push_cast; exact h4⟩
    rcases h3 with he|hs
    · rw [he] at h4
      norm_num at h4
      linarith
    · exact ih _ _ hs (le_of_not_ge h4)

/-- Only sufficiency is used. Taking an absolute value of the plane after
    squaring gives a stronger bound than the required one-sided estimate. -/
theorem covered_pair (l h L H d q u v m g b : ℤ) (code : ℕ)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hd : 0 < d) (hq : 0 < q)
    (ok : cover (checkSeg l h L H d q u v m g b) code 0 1024 = true)
    (x y D t : ℝ) (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (hy : (L:ℝ) ≤ d*y ∧ d*y ≤ H)
    (ht : -1 ≤ t ∧ t ≤ 1) (hD : 0 < D) (he : D^2 = x^2+y^2-2*x*y*t) :
    (m:ℝ)/q+(u:ℝ)/q*x+(v:ℝ)/q*y ≤
      (5/2+x^2+y^2)/D+(g:ℝ)/q*t-(b:ℝ)/q*(3*t^2-1) := by
  obtain ⟨a,z,ha,hz,hf,haz⟩ := cover_sound _ _ _ _ ok t (by push_cast; linarith [ht.1]) ht.2
  exact physical_imp x y D t d q u v m g b hd hq hD he
    (checkSeg_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ hl hL hd hq ha hz hf x y t hx hy haz)

/-! Integer radial minima. -/

private theorem radialReal (p c b a j r s x : ℝ)
    (ha : 0 ≤ a) (hr : r ≤ x) (hs : x ≤ s)
    (lo : b ≤ r ∨ 0 ≤ p*r+c ∧ 0 ≤ p*min s b+c)
    (hi : s < max b r ∨
      0 ≤ p*max b r+c+a*(max b r-b)^2-j ∧ 0 ≤ p*s+c+a*(s-b)^2-j ∧
      (((a = 0 ∨ -p < 2*a*(max b r-b)) ∨ 2*a*(s-b) < -p) ∨ p^2 ≤ 4*a*(p*b+c-j))) :
    0 ≤ p*x+c + (if x < b then 0 else a*(x-b)^2-j) := by
  split_ifs with h
  · obtain ⟨hl,hu⟩ := lo.resolve_left (not_le.mpr (hr.trans_lt h))
    rcases le_total 0 p with hp | hp
    · linarith only [hl,mul_le_mul_of_nonneg_left hr hp]
    · linarith only [hu,mul_le_mul_of_nonpos_left (le_min hs h.le) hp]
  have hv := max_le (le_of_not_gt h) hr
  obtain ⟨hl,hu,hh⟩ := hi.resolve_left (not_lt.mpr (hv.trans hs))
  have left (hp : 0 ≤ p+2*a*(max b r-b)) := mul_nonneg (sub_nonneg.mpr hv) hp
  have right (hp : p+2*a*(s-b) ≤ 0) := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hp
  rcases hh with ((h₀|h₁)|h₂)|h₃
  · rcases le_total 0 p with hp|hp
    · linarith only [hl,left (by rw [h₀]; linarith), mul_nonneg ha (sq_nonneg (x-max b r))]
    · linarith only [hu,right (by rw [h₀]; linarith), mul_nonneg ha (sq_nonneg (x-s))]
  · linarith only [hl,left (by linarith), mul_nonneg ha (sq_nonneg (x-max b r))]
  · linarith only [hu,right (by linarith), mul_nonneg ha (sq_nonneg (x-s))]
  · rcases ha.eq_or_lt with h₀|h₀
    · have hp : p = 0 := by rw [← h₀, mul_zero, zero_mul] at h₃; simpa using h₃
      rw [hp,← h₀] at hl ⊢
      linarith
    · apply nonneg_of_mul_nonneg_right _ h₀
      linarith only [h₃,sq_nonneg (p+2*a*(x-b))]

private theorem radialTest_sound (p c b a j r s : ℤ) (x : ℝ)
    (ha : 0 ≤ a) (hr : (r:ℝ) ≤ x) (hs : x ≤ s) (h : radialTest p c b a j r s = true) :
    0 ≤ p*x+c + (if x < b then 0 else a*(x-b)^2-j) := by
  simp only [radialTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,isq,←sq] at h
  have hle : r ≤ s := by exact_mod_cast hr.trans hs
  obtain ⟨lo,hi⟩ := h.resolve_left (not_lt.mpr hle)
  apply radialReal _ _ _ _ _ _ _ _ (by exact_mod_cast ha) hr hs
  · exact_mod_cast lo
  · simp only [and_assoc] at hi
    exact_mod_cast hi

private def integerCell (v : ℤ × ℤ × ℤ × ℤ) : ScreenCell :=
  ⟨v.1/100,v.2.1/100,v.2.2.1/(scaleS:ℚ),v.2.2.2/(scaleS:ℚ)⟩

private theorem integerCells :
    Unconditional.screenCells.map integerCell = LithiumDianion.screenCells := by decide +kernel

private theorem integerMoments (i : I) :
    let v := Unconditional.moments i.val
    let p := li5MomentParams i
    0 ≤ v.2.1 ∧ (v.1:ℚ)/100 = p.1 ∧ (v.2.1:ℚ)/scaleS = p.2.2 ∧
      (v.2.2:ℚ)/scaleS = p.2.2 / (2*p.2.1) := by
  fin_cases i <;> decide +kernel

private theorem scale_pos : 0 < (scaleS : ℝ) := by norm_num [scaleS]
private theorem grid_pos : 0 < (loGrid : ℝ) := by norm_num [loGrid]

private theorem radialRescale (slope floor d W B A J m c : ℤ) (x : ℝ)
    (hd : 0 < d) (hW : 0 < W)
    (hh : 0 ≤ (↑((slope*scaleS-m*W)*(d*100)) : ℝ) * ((d:ℝ)*100*x) +
        ↑(-(c*W*isq (d*100))-floor*(scaleS/loGrid)*W*isq (d*100)) +
        (if (d:ℝ)*100*x < ↑(B*d) then 0 else
          (↑(A*W):ℝ)*((d:ℝ)*100*x-↑(B*d))^2-↑(J*W*isq (d*100)))) :
    (floor:ℝ)/loGrid ≤ (slope:ℝ)/W*x - ((m:ℝ)/scaleS*x+(c:ℝ)/scaleS) +
      (if x < (B:ℝ)/100 then 0 else (A:ℝ)/scaleS*(x-(B:ℝ)/100)^2-(J:ℝ)/scaleS) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hS := scale_pos
  have hG := grid_pos
  have div : (↑(scaleS/loGrid):ℝ) = (scaleS:ℝ)/loGrid := by norm_num [scaleS,loGrid]
  have cmp : (d:ℝ)*100*x < (B:ℝ)*d ↔ x < (B:ℝ)/100 := by
    rw [lt_div_iff₀ (by norm_num),mul_comm (B:ℝ),mul_assoc,mul_comm (100:ℝ),
      mul_lt_mul_iff_right₀ hd']
  simp only [isq,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,div,cmp] at hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (scaleS:ℝ)*W*((d:ℝ)*100)^2 by positivity)
  split_ifs at hh ⊢ <;> convert hh using 1 <;> field_simp <;> ring

theorem lower_sound (i : I) (d W l h slope floor : ℤ) (x : ℝ)
    (hd : 0 < d) (hW : 0 < W) (hl : 0 ≤ l) (hh : h ≤ 700*d)
    (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (ok : lower i.val d W l h slope floor = true) :
    (floor:ℝ)/loGrid ≤ (slope:ℝ)/W*x-li5Screen x +
      li5Moment (li5MomentParams i).1 (li5MomentParams i).2.1 (li5MomentParams i).2.2 x := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl' : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hh' : (h:ℝ) ≤ 700*d := by exact_mod_cast hh
  have h0 := nonneg_of_mul_nonneg_right (hl'.trans hx.1) hd'
  have h700 : x ≤ 700 := by
    apply le_of_mul_le_mul_left _ hd'
    rw [mul_comm _ (700:ℝ)]
    exact hx.2.trans hh'
  obtain ⟨C,hC,hL,hH,hS⟩ := li5_screen_cell x h0 h700
  rw [← integerCells] at hC
  obtain ⟨⟨a,z,m,c⟩,hc,rfl⟩ := List.mem_map.mp hC
  simp only [integerCell,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] at hL hH hS
  have hm := integerMoments i
  unfold lower at ok
  generalize em : Unconditional.moments i.val = v at hm ok
  obtain ⟨B,A,J⟩ := v
  obtain ⟨hA,hB,hLam,hJ⟩ := hm
  have ok' := List.all_eq_true.mp ok (a,z,m,c) hc
  have h1 : ((max (a*d) (l*100) : ℤ):ℝ) ≤ d*100*x := by
    push_cast
    rw [max_le_iff]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mp hL) hd'.le]
    · linarith only [hx.1]
  have h2 : (d:ℝ)*100*x ≤ ((min (z*d) (h*100) : ℤ):ℝ) := by
    push_cast
    rw [le_min_iff]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mp hH) hd'.le]
    · linarith only [hx.2]
  have res := radialRescale slope floor d W B A J m c x hd hW
    (radialTest_sound _ _ _ _ _ _ _ _ (mul_nonneg hA hW.le) h1 h2 ok')
  have hB' := congrArg (fun t : ℚ => (t:ℝ)) hB
  have hLam' := congrArg (fun t : ℚ => (t:ℝ)) hLam
  have hJ' := congrArg (fun t : ℚ => (t:ℝ)) hJ
  dsimp only at hB' hLam' hJ'
  push_cast at hB' hLam' hJ'
  rw [hS,li5Moment]
  rw [hB',hLam',hJ'] at res
  exact res

/-! From integer field coefficients to the real Barta potential. -/

private theorem sum5_cast (f : I → ℤ) : (sum5 f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sum5,Fin.sum_univ_five]

private def rationalRows (W : ℤ) (rows : List (I → ℤ)) : List (I → ℚ) :=
  rows.map fun r i => (r i:ℚ)/W

private theorem dot_cast (W : ℤ) (rows : List (I → ℤ)) (i j : I) :
    (gramEntry (rationalRows W rows) i j:ℝ) = (dot rows i j:ℝ)/(W*W:ℝ) := by
  induction rows with
  | nil => simp [gramEntry,rationalRows,dot]
  | cons a l ih =>
    simp only [gramEntry,rationalRows,dot,List.map_cons,List.sum_cons,Rat.cast_add,Int.cast_add,
      add_div] at ih ⊢
    rw [ih]
    push_cast
    rw [div_mul_div_comm]

namespace Tensor

def field (t : Tensor) : BartaField :=
  ⟨fun i => (t.c i:ℚ)/t.C, fun i j => (t.edges i j:ℚ)/t.W, fun i => (t.s i:ℚ)/t.W⟩

variable (t : Tensor)

private theorem K_cast (i j : I) : (t.field.K i j:ℝ) = (t.K i j:ℝ)/t.W := by
  by_cases h : i=j <;> by_cases h' : i ≤ j <;>
    simp [K,field,BartaField.K,min_def,max_def,h,h']

private theorem constant_cast (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ)) :
    (t.constant:ℝ)/(t.C*t.W*t.W:ℝ) = (t.field.constant:ℝ) -
      ((∑ i, (gramEntry (rationalRows t.W t.dip) i i:ℝ)) +
       (∑ i, (gramEntry (rationalRows t.W t.quad) i i:ℝ))) := by
  simp only [constant,Int.cast_neg,sum5_cast,Int.cast_add,Int.cast_mul,isq,
    BartaField.constant,Rat.cast_neg,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,K_cast,dot_cast,neg_div,Finset.sum_div,←Finset.sum_add_distrib]
  rw [neg_sub_left]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [field,Rat.cast_div,Rat.cast_intCast,div_pow,← Finset.sum_div]
  simp only [sq]
  field_simp
  ring

private theorem gamma_cast (i j : I) (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ)) :
    (t.g i j:ℝ)/(t.C*t.W*t.W:ℝ) =
      (t.field.gamma i j:ℝ) - 2*(gramEntry (rationalRows t.W t.dip) i j:ℝ) := by
  simp only [g, Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,sum5_cast,
    BartaField.gamma,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_neg,
    Rat.cast_ofNat,Rat.cast_sum,K_cast,dot_cast,Int.cast_add]
  simp only [field,Rat.cast_div,Rat.cast_intCast]
  rw [sub_div,sub_div]
  congr 1
  · congr 1
    · field_simp
    · rw [← mul_div_assoc',Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
  · field_simp

private theorem level (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ))
    (h : 77*t.C*t.W*t.W*loGrid ≤ 2*t.total) :
    (77/2:ℝ) ≤ (t.field.constant:ℝ) -
      ((∑ i, (gramEntry (rationalRows t.W t.dip) i i:ℝ)) +
       (∑ i, (gramEntry (rationalRows t.W t.quad) i i:ℝ))) +
      ((pairs.map fun (i,j) => (t.m i j:ℝ)/t.W).sum) + ∑ i, (t.floor i:ℝ)/loGrid := by
  rw [← t.constant_cast hC hW,← Finset.sum_div,← sum5_cast]
  have hm : (pairs.map fun (i,j) => (t.m i j:ℝ)/t.W).sum =
      (((pairs.map fun (i,j) => t.m i j).sum : ℤ):ℝ)/t.W := by
    simp only [div_eq_mul_inv,List.sum_map_mul_right,Int.cast_list_sum,List.map_map]
    rfl
  rw [hm]
  have he : (77:ℝ)*t.C*t.W*t.W*loGrid ≤ 2*t.total := by exact_mod_cast h
  simp only [total,Int.cast_add,Int.cast_mul] at he
  have hG := grid_pos
  field_simp
  linarith only [he]

private theorem cap (c C d h : ℤ) (x : ℝ)
    (hC : 0 < (C:ℝ)) (hd : 0 < (d:ℝ)) (h0 : 0 ≤ x) (hh : d*x ≤ h)
    (hc : 0 ≤ c ∧ 8*c*isq h ≤ C*(2*isq h+5*isq d)) :
    0 ≤ ((c:ℚ)/C:ℚ) ∧ 4*((c:ℝ)/C)*x^2 ≤ x^2+5/2 := by
  have hc0 : 0 ≤ (c:ℝ) := by exact_mod_cast hc.1
  have ht : (8*(c:ℝ)-2*C)*h^2 ≤ 5*C*d^2 := by
    have h' : (8:ℝ)*c*(h*h:ℝ) ≤ C*(2*(h*h:ℝ)+5*(d*d:ℝ)) := by
      exact_mod_cast hc.2
    linarith only [h']
  refine ⟨by exact_mod_cast div_nonneg hc0 hC.le, ?_⟩
  field_simp
  by_cases h' : 0 ≤ 8*(c:ℝ)-2*C
  · have hs := (sq_le_sq₀ (mul_nonneg hd.le h0) ((mul_nonneg hd.le h0).trans hh)).mpr hh
    have H := (mul_le_mul_of_nonneg_left hs h').trans ht
    apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    linarith only [H]
  · linarith only [hC,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h') (sq_nonneg x)]

private theorem reduced (C W g b : ℤ) (hc : 0 < C) (hw : 0 < W) :
    let r : ℤ := Nat.gcd (C*W).natAbs (Nat.gcd g.natAbs b.natAbs)
    let s := C*W/r
    0 < s ∧ ∀ v : ℤ, (v = g ∨ v = b) →
      (↑(v/r):ℝ)/(↑(s*W):ℝ) = (v:ℝ)/(C*W*W:ℝ) := by
  let n := Int.gcd (C*W) (Int.gcd g b)
  let r : ℤ := n
  let s := C*W/r
  have hcw := mul_pos hc hw
  have h₁ : r ∣ C*W := Int.gcd_dvd_left _ _
  have h₂ : r ∣ g ∧ r ∣ b := Int.dvd_gcd_iff.mp
    (Nat.gcd_dvd_right (C*W).natAbs (Int.gcd g b))
  have hr : 0 < r := by
    have hn : 0 < n := Int.gcd_pos_of_ne_zero_left _ hcw.ne'
    change (0:ℤ) < n
    exact_mod_cast hn
  have he : s*r = C*W := Int.ediv_mul_cancel h₁
  have hs : 0 < s := pos_of_mul_pos_left (he.symm ▸ hcw : 0 < s*r) hr.le
  change 0 < s ∧ ∀ v : ℤ, (v = g ∨ v = b) → (↑(v/r):ℝ)/↑(s*W) = (v:ℝ)/(C*W*W:ℝ)
  refine ⟨hs,?_⟩
  intro v hv
  have hv' : r ∣ v := by rcases hv with rfl|rfl; exact h₂.1; exact h₂.2
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have h3 := Int.ediv_mul_cancel hv'
  exact_mod_cast (show v/r*(C*W*W) = v*(s*W) by
    rw [← he]
    linear_combination s*W*h3)

private theorem pair_bound (i j : I) (code : ℕ) (hd : 0 < t.d) (hw : 0 < t.W)
    (hc : 0 < t.C) (hli : 0 ≤ t.lo i) (hlj : 0 ≤ t.lo j) (ok : t.checkPair i j code = true)
    (x y D z : ℝ) (hx : (t.lo i:ℝ) ≤ t.d*x ∧ t.d*x ≤ t.hi i)
    (hy : (t.lo j:ℝ) ≤ t.d*y ∧ t.d*y ≤ t.hi j)
    (hz : -1 ≤ z ∧ z ≤ 1) (hD : 0 < D) (he : D^2 = x^2+y^2-2*x*y*z) :
    (t.m i j:ℝ)/t.W+(t.u i j:ℝ)/t.W*x+(t.v i j:ℝ)/t.W*y ≤
      (5/2+x^2+y^2)/D+((t.field.gamma i j:ℝ) -
        2*(gramEntry (rationalRows t.W t.dip) i j:ℝ))*z -
      (gramEntry (rationalRows t.W t.quad) i j:ℝ)*(3*z^2-1) := by
  let r : ℤ := Nat.gcd (t.C*t.W).natAbs (Nat.gcd (t.g i j).natAbs (t.b i j).natAbs)
  let s := t.C*t.W/r
  obtain ⟨hs,hr⟩ := reduced t.C t.W (t.g i j) (t.b i j) hc hw
  change 0 < s at hs
  have hp := covered_pair _ _ _ _ _ _ _ _ _ _ _ _ hli hlj hd (mul_pos hs hw) ok
    x y D z hx hy hz hD he
  have cancel (v : ℤ) : (↑(v*s):ℝ)/↑(s*t.W) = (v:ℝ)/t.W := by
    push_cast
    field_simp
  have hc' : 0 < (t.C:ℝ) := by exact_mod_cast hc
  have hw' : 0 < (t.W:ℝ) := by exact_mod_cast hw
  rw [cancel,cancel,cancel,hr _ (Or.inl rfl),hr _ (Or.inr rfl),t.gamma_cast i j hc' hw'] at hp
  have e : (t.b i j:ℝ)/(t.C*t.W*t.W:ℝ) = (gramEntry (rationalRows t.W t.quad) i j:ℝ) := by
    rw [dot_cast,b,Int.cast_mul]
    field_simp
  rw [e] at hp
  exact hp

private theorem slope_sum (r : I → ℝ) (hw : 0 < (t.W:ℝ)) :
    (∑ i, (t.slope i:ℝ)/t.W*r i) = (∑ i, -3*r i) +
      (pairs.map fun (j,k) => (t.u j k:ℝ)/t.W*r j+(t.v j k:ℝ)/t.W*r k).sum := by
  have go (l : List (I × I)) (h : ∀ a ∈ l, a.1 ≠ a.2) :
      (∑ i : I, (↑((l.map fun (j,k) => if i=j then t.u j k else
        if i=k then t.v j k else (0:ℤ)).sum : ℤ):ℝ)/t.W*r i) =
      (l.map fun (j,k) => (t.u j k:ℝ)/t.W*r j+(t.v j k:ℝ)/t.W*r k).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨j,k⟩ := p
      have hj : j ≠ k := h (j,k) (by simp)
      have split (i : I) : (if i=j then t.u j k else if i=k then t.v j k else 0) =
          (if i=j then t.u j k else 0) + (if i=k then t.v j k else 0) := by
        by_cases e : i=j
        · simp [e,hj]
        · simp [e]
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div,add_mul,
        Finset.sum_add_distrib,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      simp [split,add_div,add_mul,Finset.sum_add_distrib,ite_div,ite_mul]
  simp only [slope,Int.cast_add,Int.cast_neg,Int.cast_ofNat,Int.cast_mul,add_div,add_mul,
    mul_div_cancel_right₀ _ hw.ne',Finset.sum_add_distrib]
  rw [go pairs (by decide +kernel)]

private theorem pair_dist (x : Li5Config) (n : Index → Direction)
    (hrn : ∀ i, li5Radius x i • n i = x i) (i j : Index) :
    ‖x i-x j‖^2 = li5Radius x i^2+li5Radius x j^2-2*li5Radius x i*li5Radius x j*⟪n i,n j⟫ := by
  have he : ⟪x i,x j⟫ = li5Radius x i*(li5Radius x j*⟪n i,n j⟫) := by
    calc
      _ = ⟪li5Radius x i • n i,li5Radius x j • n j⟫ := by rw [hrn,hrn]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]
  rw [norm_sub_sq_real,he]
  unfold li5Radius
  ring

private theorem combine_pairs (l : List (I × I))
    (m a P g U V z : I → I → ℝ)
    (h : ∀ i j, (i,j) ∈ l → m i j+a i j ≤
      P i j + (g i j-2*U i j)*z i j - V i j*(3*(z i j)^2-1)) :
    (l.map fun (i,j) => m i j).sum + (l.map fun (i,j) => a i j).sum +
    (l.map fun (i,j) => 2*U i j*z i j).sum +
    (l.map fun (i,j) => 2*V i j*((3*(z i j)^2-1)/2)).sum ≤
    (l.map fun (i,j) => P i j).sum + (l.map fun (i,j) => g i j*z i j).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    have h' := ih (fun a b hab => h a b (List.mem_cons_of_mem _ hab))
    simp only [List.map_cons,List.sum_cons]
    linarith only [h',h i j (by simp)]

private theorem moments_sum (r : I → ℝ) :
    (∑ i, li5Moment (li5MomentParams i).1 (li5MomentParams i).2.1 (li5MomentParams i).2.2 (r i)) =
      li5Moment (23/20) (22189/6250) (2407/10000) (r 0) +
      li5Moment 2 (126409/200000) (5161/10000) (r 1) := by
  have zero (x : ℝ) : li5Moment 0 1 0 x = 0 := by simp [li5Moment]
  norm_num [Fin.sum_univ_five,li5MomentParams,zero]

private theorem endpoint (z : Q) (d v : ℤ) (hd : 0 < (d:ℝ)) (e : z.n*d = v*z.d) :
    (val z:ℝ) = (v:ℝ)/d := by
  have hz : 0 < (z.d:ℝ) := by exact_mod_cast z.pos
  simp only [val,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact (div_eq_div_iff hz.ne' hd.ne').mpr (by exact_mod_cast e)

theorem check_sound (box : PureBox) (covers : List ℕ) (ok : t.check box covers = true)
    (r : I → ℝ) (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hd,hw,hc,_⟩,coords⟩,bound⟩,prs⟩ := ok
  have hd' : 0 < (t.d:ℝ) := by exact_mod_cast hd
  have hw' : 0 < (t.W:ℝ) := by exact_mod_cast hw
  have hc' : 0 < (t.C:ℝ) := by exact_mod_cast hc
  simp only [checkCoord,Bool.and_eq_true,decide_eq_true_eq] at coords
  have co (i : I) := coords i (by simp)
  have hlo (i : I) := (co i).1.1.2.1
  have loc (i : I) : (t.lo i:ℝ) ≤ t.d*r i ∧ t.d*r i ≤ t.hi i := by
    obtain ⟨a,b⟩ := (co i).1.1.1
    have hm := hr i
    simp only [toLi5Box,endpoint _ _ _ hd' a,endpoint _ _ _ hd' b,
      div_le_iff₀ hd',le_div_iff₀ hd'] at hm
    rwa [mul_comm]
  refine ⟨t.field,?_,?_⟩
  · intro i
    have h0 : 0 ≤ r i :=
      nonneg_of_mul_nonneg_right ((show 0 ≤ (t.lo i:ℝ) by exact_mod_cast hlo i).trans
        (loc i).1) hd'
    have h := cap (t.c i) t.C t.d (t.hi i) (r i) hc' hd' h0 (loc i).2 (co i).1.2
    exact ⟨Rat.cast_nonneg.mpr h.1,by simpa only [field,Rat.cast_div,Rat.cast_intCast] using h.2⟩
  intro x n he hx hn hrn
  subst r
  have ls := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    lower_sound i _ _ _ _ _ _ _ hd hw (hlo i) (co i).1.1.2.2.2.2 (loc i) (co i).2)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,t.slope_sum _ hw',moments_sum] at ls
  have lp := combine_pairs pairs
    (fun i j => (t.m i j:ℝ)/t.W)
    (fun i j => (t.u i j:ℝ)/t.W*li5Radius x i+(t.v i j:ℝ)/t.W*li5Radius x j)
    (li5Pair x) (fun i j => (t.field.gamma i j:ℝ))
    (fun i j => (gramEntry (rationalRows t.W t.dip) i j:ℝ))
    (fun i j => (gramEntry (rationalRows t.W t.quad) i j:ℝ))
    (fun i j => ⟪n i,n j⟫) (by
      intro i j hij
      have ne : i ≠ j := (show ∀ p ∈ pairs, p.1 ≠ p.2 by decide +kernel) (i,j) hij
      rw [← add_assoc]
      exact t.pair_bound i j _ hd hw hc (hlo i) (hlo j) (prs (i,j) hij) _ _ _ _
        (loc i) (loc j) (abs_le.mp (by simpa [hn] using abs_real_inner_le_norm (n i) (n j)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne ne))) (pair_dist x n hrn i j))
  have h₁ := li5Gram_angular n hn (rationalRows t.W t.dip) false
  have h₂ := li5Gram_angular n hn (rationalRows t.W t.quad) true
  have ba := t.level hc' hw' bound
  simp only [bartaPotential,li5ZeroBarta,Finset.sum_sub_distrib,
    show li5Pairs = pairs from rfl, Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ ⊢
  linarith only [ba,ls,lp,h₁,h₂]

end Tensor

theorem checkMixedLeaf_sound (box : PureBox) (leaf : MixedLeaf)
    (h : checkMixedLeaf box leaf = true) (r : I → ℝ) (hm : Monotone r)
    (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  have legacy (l : Legacy.Leaf) (ok : Legacy.checkLeaf box l = true) : FibreBound r (77/2) :=
    ⟨(Legacy.toLeaf l).field,
      checkLi5Leaf_sound _ _ r hr hm (Legacy.leaf_sound box l ok)⟩
  cases leaf with
  | tensorP12 d W w ru rv covers floors =>
    exact (decodeTensor d W w ru rv floors).check_sound box covers h r hr
  | legacyP12 l | p1Gram l | triangle l | outer l =>
    exact legacy l (Bool.and_eq_true_iff.mp h).2

theorem checkMixedTreeAt_fibre (box : PureBox) (tree : MixedTree)
    (h : checkMixedTreeAt box tree = true) (r : I → ℝ)
    (hm : Monotone r) (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  induction tree generalizing box with
  | leaf w => exact checkMixedLeaf_sound box w h r hm hr
  | split i c l u il iu =>
    simp only [checkMixedTreeAt,Bool.and_eq_true] at h
    rcases li5Box_child_cover _ i (val c) r hm hr with hl|hu
    · exact il _ h.1.2 (by rwa [toLi5Box_child])
    · exact iu _ h.2 (by rwa [toLi5Box_child])

/-- Reusable at any normalized subtree root, independently of the shard layout. -/
theorem checkMixedTreeAt_sound (box : PureBox) (tree : MixedTree)
    (h : checkMixedTreeAt box tree = true) :
    ∀ r : Fin 5 → ℝ, Monotone r → (toLi5Box box).Mem r → AngularFibreBound r (77 / 2) :=
  fun r hm hr => (checkMixedTreeAt_fibre box tree h r hm hr).toAngular

end W4Ionization.Unconditional
