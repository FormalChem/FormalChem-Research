module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureCore
public import Mathlib
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Box
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5BartaForm
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Leaf
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tree
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tail

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

set_option autoImplicit true

namespace AtomicIonization.Unconditional
open AtomicIonization LithiumDianion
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

open AtomicIonization.HeliumDianion.Bernstein

noncomputable def coeffPoly (f : A → ℝ) : List A → Polynomial ℝ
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

def ratCoeffs (p : Poly) := p.rationals.map val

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


@[simp] private theorem minQuad_spec (a b c l u : Q) :
    val (minQuad a b c l u) = LithiumDianion.minQuad (val a) (val b) (val c) (val l) (val u) := by
  simp [minQuad,LithiumDianion.minQuad,quadratic,apply_ite val, and_assoc]

def angular (p : Angular) : PairCertificate :=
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

def coords (v : Vec) : Index → ℚ := fun i => val (v i)
def field (f : Field) : BartaField := ⟨coords f.c,fun i => coords (f.edges i),coords f.s⟩
def support : Support → Li5PairProof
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

def cell (c : Cell) : ScreenCell := ⟨val c.lo,val c.hi,val c.m,val c.c⟩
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

def guards : ℕ → ℕ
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

structure Degree where
  x : ℕ
  y : ℕ
  t : ℕ

def Degree.plus (d e : Degree) : Degree := ⟨d.x+e.x,d.y+e.y,d.t+e.t⟩
def Degree.fits (i d : Degree) := i.x ≤ d.x ∧ i.y ≤ d.y ∧ i.t ≤ d.t
def Degree.slot (i : Degree) := i.x+5*i.y+25*i.t

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Weights.good (w : Weights) :=
  0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ 0 ≤ w.d ∧ 0 ≤ w.e ∧ 0 ≤ w.f

noncomputable def bernsteinWeight (w : Weights) (d i : Degree) :=
  w.a^(d.x-i.x)*w.b^i.x * (w.c^(d.y-i.y)*w.d^i.y) * (w.e^(d.t-i.t)*w.f^i.t)

theorem wt_mul {d e i j : Degree} (w : Weights) (a : i.fits d) (b : j.fits e) :
    bernsteinWeight w (d.plus e) (i.plus j) = bernsteinWeight w d i * bernsteinWeight w e j := by
  unfold Degree.fits at a b
  simp only [bernsteinWeight, Degree.plus, show d.x+e.x-(i.x+j.x) = d.x-i.x+(e.x-j.x) by omega,
    show d.y+e.y-(i.y+j.y) = d.y-i.y+(e.y-j.y) by omega,
    show d.t+e.t-(i.t+j.t) = d.t-i.t+(e.t-j.t) by omega, pow_add]
  ring

/-- A finite expansion before collection of like monomials. -/
def Bern (w : Weights) (d : Degree) (p : ℤ) (r : ℝ) (s : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (i : ι → Degree) (c : ι → ℤ),
    (∀ j, (i j).fits d) ∧ (∑ j, c j * (base : ℤ)^(i j).slot) = p ∧
    (∑ j, (c j : ℝ) * bernsteinWeight w d (i j)) = r ∧ (∑ j, |c j|) ≤ s

namespace Bern
variable {w : Weights} {d e : Degree} {p q s t : ℤ} {r u : ℝ}

theorem add (h : Bern w d p r s) (k : Bern w d q u t) :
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

theorem sub (h : Bern w d p r s) (k : Bern w d q u t) :
    Bern w d (p-q) (r-u) (s+t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  apply h.add
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := k
  exact ⟨ι, inferInstance, i, fun a => -c a, hi, by simp [hp], by simp [hr], by simpa⟩

end Bern
end AtomicIonization.Unconditional
