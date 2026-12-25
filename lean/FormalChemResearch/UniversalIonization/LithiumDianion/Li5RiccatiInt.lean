module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Riccati

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion
set_option autoImplicit true

open AtomicIonization.HeliumDianion.Bernstein

abbrev ratVal (q : ℚ) : ℝ := q
abbrev intVal (z : ℤ) : ℝ := z

private theorem eval_map (f : B → ℝ) (g : A → ℝ) (φ : A → B) (s x : ℝ)
    (h : ∀ a, f (φ a) = s * g a) (p : List A) :
    horner f x (p.map φ) = s * horner g x p := by
  induction p with
  | nil => simp [horner]
  | cons a p ih => simp only [List.map_cons, horner, h, ih]; ring

private theorem eval_add {A} [Add A] (f : A → ℝ)
    (h : ∀ a b, f (a+b) = f a + f b) (p q : List A) (x : ℝ) :
    horner f x (addPoly p q) = horner f x p + horner f x q := by
  unfold addPoly
  induction p generalizing q with
  | nil => simp [addWith, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addWith, horner]
    | cons b q => simp only [addWith, horner, h, ih]; ring

private theorem eval_mul {A} [Zero A] [Add A] [Mul A] (f : A → ℝ) (hf : f 0=0)
    (ha : ∀ a b, f (a+b)=f a+f b) (hm : ∀ a b, f (a*b)=f a*f b)
    (p q : List A) (x : ℝ) :
    horner f x (mulPoly p q) = horner f x p * horner f x q := by
  induction p with
  | nil => simp [mulPoly,horner]
  | cons a p ih =>
    rw [mulPoly,eval_add f ha,horner,eval_map f f _ (f a) x (hm a),ih,horner,hf]
    ring

private theorem clear_correct (p : List ℚ) (x : ℝ) :
    0 < (clearDen p).2 ∧ horner intVal x (clearDen p).1 = (clearDen p).2 * horner ratVal x p := by
  induction p with
  | nil => simp [clearDen,horner]
  | cons a p ih =>
    obtain ⟨hd,he⟩ := ih
    refine ⟨Nat.mul_pos a.den_pos hd, ?_⟩
    simp only [clearDen, horner, Int.cast_mul, Int.cast_natCast, intVal, Nat.cast_mul]
    rw [eval_map intVal intVal _ (a.den : ℝ) x (fun z => by simp [intVal]), he]
    have h : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    unfold ratVal
    rw [Rat.cast_def]
    field_simp

/-- Keep a single positive denominator per polynomial throughout the residual.
    No coefficient GCDs are needed in the convolution or Bernstein transform. -/
inductive Expr where
  | lit (p : List ℚ)
  | add (p q : Expr)
  | mul (p q : Expr)
  | scale (s : ℚ) (p : Expr)
  | shift (p : Expr)

def Expr.rat : Expr → List ℚ
  | .lit p => p
  | .add p q => addPoly p.rat q.rat
  | .mul p q => mulPoly p.rat q.rat
  | .scale s p => p.rat.map (s*·)
  | .shift p => 0::p.rat

def Expr.ints : Expr → List ℤ × ℕ
  | .lit p => clearDen p
  | .add p q =>
    let (v,d) := p.ints
    let (w,e) := q.ints
    (addPoly (v.map ((e:ℤ)*·)) (w.map ((d:ℤ)*·)),d*e)
  | .mul p q =>
    let (v,d) := p.ints
    let (w,e) := q.ints
    (mulPoly v w,d*e)
  | .scale s p =>
    let (v,d) := p.ints
    (v.map (s.num*·),s.den*d)
  | .shift p =>
    let (v,d) := p.ints
    (0::v,d)

private theorem Expr.correct (p : Expr) (x : ℝ) :
    0 < p.ints.2 ∧ horner intVal x p.ints.1 = p.ints.2 * horner ratVal x p.rat := by
  induction p with
  | lit p => exact clear_correct p x
  | add p q hp hq =>
    refine ⟨Nat.mul_pos hp.1 hq.1, ?_⟩
    simp only [ints,rat,Nat.cast_mul,eval_add intVal (fun _ _ => Int.cast_add ..),
      eval_add ratVal (fun _ _ => Rat.cast_add ..)]
    rw [eval_map intVal intVal _ (q.ints.2:ℝ) x (fun z => by simp [intVal]),
        eval_map intVal intVal _ (p.ints.2:ℝ) x (fun z => by simp [intVal]),hp.2,hq.2]
    ring
  | mul p q hp hq =>
    refine ⟨Nat.mul_pos hp.1 hq.1, ?_⟩
    simp only [ints,rat,Nat.cast_mul,
      eval_mul intVal (by simp [intVal]) (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..),
      eval_mul ratVal (by simp [ratVal]) (fun _ _ => Rat.cast_add ..) (fun _ _ => Rat.cast_mul ..),
      hp.2,hq.2]
    ring
  | scale s p hp =>
    refine ⟨Nat.mul_pos s.den_pos hp.1, ?_⟩
    simp only [ints,rat,Nat.cast_mul]
    rw [eval_map intVal intVal _ (s.num:ℝ) x (fun _ => Int.cast_mul ..),
        eval_map ratVal ratVal _ (s:ℝ) x (fun _ => Rat.cast_mul ..),hp.2,Rat.cast_def]
    field_simp [show (s.den:ℝ) ≠ 0 by exact_mod_cast s.den_pos.ne']
  | shift p hp =>
    refine ⟨hp.1, ?_⟩
    simp only [ints,rat,horner,intVal,ratVal,Int.cast_zero,Rat.cast_zero,zero_add]
    rw [hp.2]
    ring

def segmentExpr (s : RiccatiCert) (l u : ℚ × ℚ) : Expr :=
  let deriv (p : List ℚ) := p.tail.zipIdx.map (fun (a,k) => ((k+1 : ℕ):ℚ)*a)
  let a := Expr.lit [5/2,0,1]
  let q := s.cuts.foldr (fun c p => mulPoly [-c,1] p) [1]
  let p := Expr.lit q
  let pd := Expr.lit (deriv q)
  let bend := segmentBend s l.1
  let z := Expr.lit (correctionCoeffs l u bend)
  let gs := (li5ScreenRat u.1-li5ScreenRat l.1)/(u.1-l.1)
  let g := Expr.lit [li5ScreenRat l.1-gs*l.1-s.tau,gs]
  let pot := ((a.scale (-15)).add ((a.shift.mul g).scale 2)).add (.lit [0,0,0,-1])
  let first := (pd.add (z.mul p)).scale (2*(s.ell+1))
  let second := ((Expr.lit (deriv (deriv q))).add ((z.mul pd).scale 2)).add
    (((Expr.lit (correctionDerivative l u bend)).add (z.mul z)).mul p)
  ((pot.mul p).mul p).add (((((a.mul a).mul p).mul (first.add second.shift))).scale (-1))

private theorem segmentExpr_rat (s : RiccatiCert) (l u : ℚ × ℚ) :
    (segmentExpr s l u).rat = riccatiSegmentPoly s l u := rfl

def checkIntegerSegment (s : RiccatiCert) (p : (ℚ × ℚ) × (ℚ × ℚ)) : Bool :=
  li5ScreenKnots.all (fun k => decide (k.1 ≤ p.1.1 ∨ p.2.1 ≤ k.1)) &&
    checkBernstein1D (((segmentExpr s p.1 p.2).ints.1).map (fun z : ℤ => (z : ℚ))) p.1.1 p.2.1

def checkIntegerRiccati (s : RiccatiCert) : Bool :=
  decide (riccatiStructure s) && ((riccatiSegments s).all (checkIntegerSegment s) && checkRiccatiTail s)

theorem li5RiccatiValid_of_integer_check (s : RiccatiCert) (h : checkIntegerRiccati s = true) :
    RiccatiCertValid s := by
  simp only [checkIntegerRiccati, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, checkShiftTail_sound _ _ h.2.2⟩
  intro p hp
  have ok := h.2.1 p hp
  simp only [checkIntegerSegment, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1, ?_⟩
  intro r hr hu
  have pos := checkBernstein1D_sound _ _ _ ok.2 r hr hu
  let e := segmentExpr s p.1 p.2
  change 0 ≤ horner ratVal r (e.ints.1.map (fun z : ℤ => (z:ℚ))) at pos
  rw [eval_map ratVal intVal _ 1 r (fun z => by simp [intVal,ratVal]),one_mul] at pos
  have ⟨hd,eqn⟩ := e.correct r
  rw [eqn] at pos
  change 0 ≤ horner ratVal r (riccatiSegmentPoly s p.1 p.2)
  rw [← segmentExpr_rat]
  exact nonneg_of_mul_nonneg_right pos (by exact_mod_cast hd)

end AtomicIonization.LithiumDianion
