import Conjectures.CoupledCluster.CCBeH2IntegralEnvelopes

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch
open W4_CoupledCluster.CCBeH2Integrals Bank

namespace Precise

-- Adapted from CCBeH2MixedERI1. Here we certify the smaller error after
-- retaining the T₈ quotient, which the degree-seven check discards.
-- The two natural numbers encode their difference. Keeping them separate lets
-- the kernel compute products and divisions directly on natural numbers.
open Packed Atom Sym
noncomputable section

structure Signed where
  pos : ℕ
  neg : ℕ

def signed (v : ℤ) : Signed := ⟨v.toNat, (-v).toNat⟩
def Signed.val (v : Signed) := (v.pos : ℤ) - v.neg

-- Apply the original low-bit mask and round negative quotients down.
def mulDown (n : ℕ) (u v : Signed) : Signed :=
  let a := Nat.add (Nat.mul u.pos v.pos) (Nat.mul u.neg v.neg)
  let b := Nat.add (Nat.mul u.neg v.pos) (Nat.mul u.pos v.neg)
  let m := spread n
  let t := Nat.land (Nat.sub (Nat.add a (Nat.mul H m)) b) (Nat.mul (D-1) m)
  let r := Nat.add b t
  ⟨Nat.div (Nat.sub a r) D, Nat.div (Nat.add (Nat.sub r a) (D-1)) D⟩

def plus (u v : Signed) : Signed :=
  ⟨Nat.add u.pos v.pos, Nat.add u.neg v.neg⟩

def horner (u : Signed) (f : ℕ → I) : ℕ → Signed
  | 0 => ⟨0,0⟩
  | n+1 => plus (signed (f 0).lo)
      (mulDown (3*(n+1)+1) u (horner u (fun i => f (i+1)) n))

def modelAt (m : Option ℕ) (a b : ℕ) (p : TM) : TM :=
  let u := (((TM.rat a).sub p).mul (TM.rat (1/b))).quad
  { Series.atCenter m a b p with
    c := (horner (signed u.c) (Series.coeff m a b) (Series.length a)).val }

def cached (m : Option ℕ) (p : TM) : TM :=
  if p.c = 0 ∧ p.e = 0 ∧ p.m < H then
    { TM.fixed ((Series.box m 0).rescale D) with ok := p.ok }
  else
    Series.bindNat (Series.grid (Series.choose p)).1 fun a =>
    Series.bindNat (Series.grid (Series.choose p)).2 fun b => modelAt m a b p

private theorem signed_val (v : ℤ) : (signed v).val = v := by
  simp only [signed, Signed.val]
  omega

private theorem plus_val (u v : Signed) : (plus u v).val = u.val + v.val := by
  change (↑(u.pos + v.pos) : ℤ) - ↑(u.neg + v.neg) =
    (↑u.pos - ↑u.neg) + (↑v.pos - ↑v.neg)
  omega

private theorem split_div (a b : ℕ) :
    (↑((a-b)/D) : ℤ) - ↑(((b-a)+(D-1))/D) = ((a:ℤ)-b) / D := by
  norm_num [D]
  omega

private theorem mulDown_val (n : ℕ) (u v : Signed) :
    (mulDown n u v).val = shrink n (u.val*v.val) := by
  let a := u.pos*v.pos + u.neg*v.neg
  let b := u.neg*v.pos + u.pos*v.neg
  have hp : u.val*v.val = (a:ℤ) - b := by
    simp only [Signed.val,a,b,Nat.cast_add,Nat.cast_mul]
    ring
  let t := ((a + H*spread n - b) &&& ((D-1)*spread n))
  have ht : low n (u.val*v.val) = (t:ℤ) := by
    unfold low
    rw [hp, show ((a:ℤ) - b + ↑(H*spread n)).toNat = a + H*spread n - b by omega]
  change ↑((a-(b+t))/D) - (↑(((b+t-a)+(D-1))/D) : ℤ) = _
  rw [split_div, shrink, ht, hp, Nat.cast_add b t, sub_add_eq_sub_sub]

private theorem horner_val (u : Signed) (f : ℕ → I) (n : ℕ) :
    (horner u f n).val = Series.code u.val f n := by
  induction n generalizing f with
  | zero => simp [horner, Series.code, Signed.val]
  | succ n ih => rw [horner, Series.code, plus_val, mulDown_val, signed_val, ih]

private theorem modelAt_eq (m : Option ℕ) (a b : ℕ) (p : TM) :
    modelAt m a b p = Series.atCenter m a b p := by
  simp only [modelAt, horner_val, signed_val]
  rfl

private theorem cached_eq (m : Option ℕ) : cached m = Series.model m := by
  funext p
  simp only [cached, Series.model, modelAt_eq]

-- Mass and error are stored as naturals. Conversion rejects a negative
-- input, and every operation propagates the input flags.
structure NatTM where
  n : ℕ
  c : Signed
  m : ℕ
  e : ℕ
  ok : Bool

def ofTM (p : TM) : NatTM :=
  ⟨p.n, signed p.c, p.m.toNat, p.e.toNat, p.ok && decide (0 ≤ p.m ∧ 0 ≤ p.e)⟩

def toTM (p : NatTM) : TM := ⟨p.n, p.c.val, p.m, p.e, p.ok⟩

def fastAdd (p q : NatTM) : NatTM :=
  ⟨max p.n q.n, plus p.c q.c, Nat.add p.m q.m, Nat.add p.e q.e, p.ok && q.ok⟩

def fastMul (p q : NatTM) : NatTM :=
  let n := Nat.add p.n q.n
  let m := Nat.mul p.m q.m
  ⟨n, mulDown n p.c q.c, Nat.add (Nat.div m D) n,
    Nat.add (Nat.add (Nat.div (Nat.add (Nat.mul p.e (Nat.add q.m q.e)) (Nat.mul p.m q.e)) D) 1) n,
    p.ok && q.ok && decide (m < H)⟩

def minus (q : NatTM) := {q with c := ⟨q.c.neg,q.c.pos⟩}
local instance : Add NatTM := ⟨fastAdd⟩
local instance : Mul NatTM := ⟨fastMul⟩
local instance : Sub NatTM := ⟨fun a b => fastAdd a (minus b)⟩

def scalar (x : ℚ) := ofTM (TM.rat x)
def chooseAxis (i j : ℕ) (f : NatTM) := if i = j then f else scalar 0

-- Same angular recurrence as Atom.angular, with the packed arithmetic above.
def fastAngular (P Q : Site) (p q r : ℚ) (a b : Shape) : NatTM :=
  let f := fun m => ofTM (Series.memo (distance r P Q).tm (cached (some m)))
  let u := fun i => ofTM (pos P i).tm
  let v := fun i => ofTM (pos Q i).tm
  let d := fun i => scalar (r/p)*(v i-u i)
  let e := fun i => scalar (r/q)*(u i-v i)
  let s := scalar (1/(2*p))
  let t := scalar (1/(2*q))
  let k := scalar (r/(2*p*q))
  let L := fun i j => chooseAxis i j (s * (f 0-scalar (r/p)*f 1)) + d i*d j*f 2
  let R := fun i j => chooseAxis i j (t * (f 0-scalar (r/q)*f 1)) + e i*e j*f 2
  match a,b with
  | .s,.s => f 0
  | .p i,.s => u i*f 0 + d i*f 1
  | .s,.p i => v i*f 0 + e i*f 1
  | .pp i j,.s => L i j
  | .s,.pp i j => R i j
  | .p i,.p j => u i*v j*f 0 + (u i*e j+d i*v j+chooseAxis i j k)*f 1 + d i*e j*f 2
  | .pp i j,.p l =>
    v l*L i j + e l*(chooseAxis i j (s*(f 1-scalar (r/p)*f 2))+d i*d j*f 3) +
      k*(chooseAxis i l (d j)+chooseAxis j l (d i))*f 2
  | .p l,.pp i j =>
    u l*R i j + d l*(chooseAxis i j (t*(f 1-scalar (r/q)*f 2))+e i*e j*f 3) +
      k*(chooseAxis i l (e j)+chooseAxis j l (e i))*f 2
  | .pp i j,.pp l m =>
    chooseAxis i j (chooseAxis l m (s*t*(f 0-scalar (r/p+r/q)*f 1+scalar (r*r/(p*q))*f 2))) +
      chooseAxis i l (chooseAxis j m (k*k*f 2)) + chooseAxis i m (chooseAxis j l (k*k*f 2))

def kernelERI (a b : Pair) : NatTM :=
  let r := a.w*b.w/(a.w+b.w)
  ofTM a.radial.tm * ofTM b.radial.tm * ofTM (factor r).tm * fastAngular a.loc b.loc a.w b.w r a.ang b.ang

def collect (f : Prim → NatTM) := f 0 + f 1 + f 2

def assembled (a b c d : AO) :=
  canon a fun u => canon b fun v => canon c fun s => canon d fun t =>
    collect fun i => collect fun j => collect fun k => collect fun l =>
      kernelERI (pair u v i j) (pair s t k l)

def chooseAO (i : AO) (f : AO → NatTM) : NatTM :=
  if i = 3 then f 5 + f 6 else if i = 5 then f 5 - f 6
  else f (![0,1,4,5,3,5,2] i)

def integral (x : Quartet) : NatTM :=
  if allowed x.1.1 x.1.2 x.2.1 x.2.2 then
    chooseAO x.1.1 fun a => chooseAO x.1.2 fun b =>
      chooseAO x.2.1 fun c => chooseAO x.2.2 fun d =>
        let r := sort4 a b c d
        assembled r.1.1 r.1.2 r.2.1 r.2.2
  else scalar 0



-- A successful evaluation recovers every field of the original Taylor model.
private def Matches (q : NatTM) (f : F) := q.ok = true → toTM q = f.tm

private theorem ofTM_matches (f : F) : Matches (ofTM f.tm) f := by
  intro h
  simp only [ofTM, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simp only [toTM, ofTM, signed_val, Int.toNat_of_nonneg h.2.1, Int.toNat_of_nonneg h.2.2,
    decide_eq_true h.2, Bool.and_true]

private theorem scalar_matches (x : ℚ) : Matches (scalar x) (F.rat x) :=
  ofTM_matches (F.rat x)

variable {p q : NatTM} {a b : F}

private theorem add_matches (ha : Matches p a) (hb : Matches q b) : Matches (p+q) (a+b) := by
  intro h
  change (p.ok && q.ok) = true at h
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
  change toTM (fastAdd p q) = a.tm.add b.tm
  rw [← ha hp, ← hb hq]
  change (⟨max p.n q.n, (plus p.c q.c).val, ↑(p.m+q.m), ↑(p.e+q.e), p.ok && q.ok⟩ : TM) = _
  simp only [toTM, TM.add, plus_val, Nat.cast_add]

private theorem neg_matches (hb : Matches q b) : Matches (minus q) (-b) := by
  intro h
  change toTM (minus q) = b.tm.neg
  rw [← hb h]
  simp only [toTM, minus, TM.neg, Signed.val, neg_sub]

private theorem sub_matches (ha : Matches p a) (hb : Matches q b) : Matches (p-q) (a-b) := by
  intro h
  exact add_matches ha (neg_matches hb) h

private theorem mul_matches (ha : Matches p a) (hb : Matches q b) : Matches (p*q) (a*b) := by
  intro h
  change ((p.ok && q.ok) && decide (p.m*q.m < H)) = true at h
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  change toTM (fastMul p q) = a.tm.mul b.tm
  rw [← ha hp, ← hb hq]
  change (⟨p.n+q.n, (mulDown (p.n+q.n) p.c q.c).val, ↑(p.m*q.m/D+(p.n+q.n)),
    ↑((p.e*(q.m+q.e)+p.m*q.e)/D+1+(p.n+q.n)), p.ok && q.ok && decide (p.m*q.m < H)⟩ : TM) = _
  have hh : decide ((p.m:ℤ)*q.m < H) = decide (p.m*q.m < H) := by
    simp only [← Nat.cast_mul, Nat.cast_lt]
  simp only [mulDown_val, toTM, TM.mul, Nat.cast_add, Nat.cast_mul, Int.natCast_ediv,
    Nat.cast_one]
  rw [← hh]
  rfl

private theorem axis_matches (i j : ℕ) (ha : Matches p a) :
    Matches (chooseAxis i j p) (delta i j a) := by
  unfold chooseAxis delta
  split
  · exact ha
  · exact scalar_matches _

private theorem aux_matches (r : ℚ) (P Q : Site) (m : ℕ) :
    Matches (ofTM (Series.memo (distance r P Q).tm (cached (some m))))
      (F.aux (some m) (distance r P Q)) := by
  rw [cached_eq]
  exact ofTM_matches (F.aux (some m) (distance r P Q))

private theorem angular_matches (P Q : Site) (p q r : ℚ) (a b : Shape) :
    Matches (fastAngular P Q p q r a b) (angular P Q p q r a b) := by
  cases a <;> cases b <;> simp only [fastAngular,angular]
  all_goals
    with_reducible
      repeat' first
        | apply add_matches
        | apply sub_matches
        | apply mul_matches
        | apply axis_matches
        | exact aux_matches _ _ _ _
        | exact scalar_matches _
        | exact ofTM_matches _

private theorem eri_matches (a b : Pair) : Matches (kernelERI a b) (eri a b) :=
  mul_matches (mul_matches (mul_matches (ofTM_matches _) (ofTM_matches _)) (ofTM_matches _))
    (angular_matches _ _ _ _ _ _ _)

private theorem total_matches {g : Prim → NatTM} {f : Prim → F}
    (h : ∀ i, Matches (g i) (f i)) : Matches (collect g) (F.total f) :=
  add_matches (add_matches (h 0) (h 1)) (h 2)

private theorem assembled_matches (a b c d : AO) :
    Matches (assembled a b c d) (two a b c d) := by
  simp only [assembled,two,canon_eq]
  apply total_matches
  intro i
  apply total_matches
  intro j
  apply total_matches
  intro k
  apply total_matches
  intro l
  exact eri_matches _ _

private theorem select_matches (i : AO) {g : AO → NatTM} {f : AO → F}
    (h : ∀ j, Matches (g j) (f j)) : Matches (chooseAO i g) (select i f) := by
  unfold chooseAO select
  split
  · exact add_matches (h _) (h _)
  split
  · exact sub_matches (h _) (h _)
  · exact h _

private theorem integral_matches (x : Quartet) :
    Matches (integral x) (quartet x) := by
  unfold integral quartet
  split
  · apply select_matches
    intro a
    apply select_matches
    intro b
    apply select_matches
    intro c
    apply select_matches
    intro d
    exact assembled_matches _ _ _ _
  · exact scalar_matches _


def radius (p : PolyEnv) (u : TM) := (p.residual u).rad

def limit (a : ℕ) : ℤ := (a:ℤ)*D / 1000000000000

def coreLimit : AO → AO → ℕ := ![
  ![4, 2, 4, 153, 0, 0, 0],
  ![2, 2, 2, 2, 0, 0, 0],
  ![4, 2, 5, 3, 0, 0, 0],
  ![153, 2, 3, 3, 0, 0, 0],
  ![0, 0, 0, 0, 7, 4, 0],
  ![0, 0, 0, 0, 4, 3, 0],
  ![0, 0, 0, 0, 0, 0, 2]]

def eriLimit : Fin 138 → ℕ := ![
  2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 9, 2, 2, 4, 3, 14, 7, 3, 18, 7, 3, 2, 2, 2,
  2, 2, 2, 2, 9, 2, 4, 2, 14, 18, 7, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2]

def fineCheck (i : Fin 138) :=
  let v := integral (representative i)
  v.ok && decide (radius (integralEnv i) (toTM v) ≤ limit (eriLimit i))

def verified (i : Fin 138) :=
  radius (integralEnv i) (quartet (representative i)).tm ≤ limit (eriLimit i)

theorem check_batch {xs : List (Fin 138)} (h : ∀ i ∈ xs, fineCheck i = true) :
    ∀ i ∈ xs, verified i := by
  intro i hi
  have hv := Bool.and_eq_true_iff.mp (h i hi)
  unfold verified
  rw [← integral_matches _ hv.1]
  exact of_decide_eq_true hv.2

end
end Precise
end W4_CoupledCluster.CCBeH2RHFBranch
