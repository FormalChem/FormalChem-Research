import Stage7CClosure.PhaseHorner

namespace Stage7C.Phase
set_option exponentiation.threshold 1024

/-- Tabulation affects evaluation cost only. -/
structure Table (α : Type) where
  xs : Array α
  fallback : Nat → α

def Table.get {α : Type} (t : Table α) (i : Nat) : α :=
  match t.xs[i]? with
    | some x => x
    | none => t.fallback i

instance {α : Type} : CoeFun (Table α) (fun _ => Nat → α) := ⟨Table.get⟩

def tab {α : Type} (n : Nat) (f : Nat → α) : Table α :=
  ⟨Array.ofFn fun i : Fin n => f i.val, f⟩

theorem tab_eq {α : Type} (n : Nat) (f : Nat → α) : (tab n f).get = f := by
  funext i
  simp only [Table.get,tab,Array.getElem?_ofFn]
  by_cases h : i < n <;> simp [h]

def weight (r : Box) (c : Int) : Box :=
  if c < 0 then ⟨r.hi*c,r.lo*c⟩ else ⟨r.lo*c,r.hi*c⟩

def gram (imag : Bool) (b : Block) (i j : Nat) :=
  Signed.isum (fun l =>
    let r := row b l
    if imag then Signed.re r i * Signed.im r j - Signed.im r i * Signed.re r j
    else Signed.re r i * Signed.re r j + Signed.im r i * Signed.im r j) b.rows.length

def waves (bs : List Block) (t : Box) :=
  tab bs.length fun i => phase t (block bs i).freq

def amplitude (bs : List Block) (v : Nat → Box × Box) (i j : Nat) : Box :=
  (Signed.sum (fun b =>
    let g := block bs b
    (weight (v b).1 (gram false g i j)).add
      (weight (v b).2 (gram true g i j))) bs.length).down (2^104)

/-- The integer Gram matrices are independent of t, and therefore shared
by all seventeen nodes and every panel in a band. -/
def bank (bs : List Block) (n : Nat) :=
  tab bs.length fun b => tab n fun i => tab n fun j =>
    let g := block bs b
    (gram false g i j, gram true g i j)

def usingBank (rows : Table (Table (Table (Int × Int)))) (len : Nat)
    (v : Nat → Box × Box) (i j : Nat) : Box :=
  (Signed.sum (fun b =>
    let g := rows b i j
    (weight (v b).1 g.1).add (weight (v b).2 g.2)) len).down (2^104)

theorem cached_eq (bs : List Block) (n : Nat) (v : Nat → Box × Box) :
    usingBank (bank bs n) bs.length v = amplitude bs v := by
  funext i j
  simp only [usingBank,bank,tab_eq,amplitude]

@[noinline] def bankE := bank blocksE 57
@[noinline] def bankY := bank blocksY 15

structure Gaussian where
  rate : Box
  degree : Nat
  coeff : Table Box

def polynomial (p : Box) (n : Nat) (w : Nat → Box) : Gaussian :=
  let a := pref p
  ⟨p,n,tab n fun k =>
    mul a ((Signed.sum (fun j => weight (w j) (Signed.component (k%2) (coeffN j k))) n).down 4096)⟩

def ix (i k : Nat) := 7*i+k+1

def direct (m : Nat → Nat → Box) (i : Nat) :=
  polynomial (gaussianRate i) 7 (tab 7 fun k => m (ix i k) 0)

def reverseCol (m : Nat → Nat → Box) (t : Box) (j : Nat) :=
  polynomial (mul (gaussianRate j) (mul t t)) 7 (tab 7 fun k => m 0 (ix j k))

def pair (m : Nat → Nat → Box) (t : Box) (i j : Nat) :=
  let p := gaussianRate i
  let q := mul (gaussianRate j) (mul t t)
  let den := p.add q
  let v := tab 7 (powers (div q den))
  let z := tab 7 (powers (div p den))
  let terms := tab 13 (fun r =>
    Signed.sum (fun k => if k ≤ r ∧ r-k < 7 then
      mul (m (ix i k) (ix j (r-k))) (mul (v k) (z (r-k))) else point 0) 7)
  polynomial (div (mul p q) den) 13 terms

def signedDiv (w d : Box) : Box :=
  if d.lo > 0 then div w d else if d.hi < 0 then div w.neg d.neg else point 0

def confluent (d : Box) := decide (d.lo ≤ 0 ∧ 0 ≤ d.hi)

def yPair (m : Nat → Nat → Box) (t : Box) (i j : Nat) : Box :=
  let p := screenRate i
  let q := mul (screenRate j) t
  mul (m (i+1) (j+1)) (div (mul (mul p p) (mul q q)) (mul (circle.scale 4) (p.add q)))

def ySingle (r v : Box) := mul v (div (mul r r) (circle.scale 4))

def ySep (t : Box) (i j : Nat) := (mul (screenRate j) t).sub (screenRate i)

structure Frame where
  t : Box
  left : Table Gaussian
  right : Table Gaussian
  both : Table (Table Gaussian)
  yl : Table Box
  yr : Table Box
  exceptional : Table (Table Box)

def frame (t : Box) : Frame :=
  let e := usingBank bankE blocksE.length (waves blocksE t)
  let y := usingBank bankY blocksY.length (waves blocksY t)
  let w := tab 14 (fun i => tab 14 (yPair y t i))
  let quot := tab 14 (fun i => tab 14 fun j => signedDiv (w i j) (ySep t i j))
  ⟨t, tab 8 (direct e), tab 8 (reverseCol e t), tab 8 (fun i => tab 8 (pair e t i)),
    tab 14 (fun i => (ySingle (screenRate i) (y (i+1) 0)).add (Signed.sum (quot i) 14)),
    tab 14 (fun j => (ySingle (mul (screenRate j) t) (y 0 (j+1))).sub
      (Signed.sum (fun i => quot i j) 14)),w⟩

def tailWeight (g : Gaussian) :=
  total (fun k => (g.coeff k).radius * 256^k) g.degree / unit + 1

def evaluateG (g : Gaussian) (uu : Box) :=
  let x := mul g.rate uu
  if x.lo ≥ 256*unit then (point 0).inflate (tailWeight g)
  else mul (Horner.eval x g.coeff g.degree) (expBall x)

def hull (x y : Box) : Box := ⟨min x.lo y.lo,max x.hi y.hi⟩

def gaussValue (r : Frame) (u : Box) :=
  let f := fun g => evaluateG g (mul u u)
  let row := fun i => ((f (r.left i)).add (f (r.right i))).add (Signed.sum (fun j => f (r.both i j)) 8)
  mul (Signed.sum row 8) u

def screenedValue (r : Frame) (u : Box) :=
  let p := tab 14 fun i => expBall (mul (screenRate i) u)
  let q := tab 14 fun j => expBall (mul (mul (screenRate j) r.t) u)
  let v := (Signed.sum (fun i => mul (r.yl i) (p i)) 14).add
    (Signed.sum (fun j => mul (r.yr j) (q j)) 14)
  v.add (Signed.sum (fun i => Signed.sum (fun j =>
    if confluent (ySep r.t i j) then mul (mul (r.exceptional i j) u) (hull (p i) (q j))
    else point 0) 14) 14)

def value (r : Frame) (u : Box) :=
  let a := point (51222766366769*2^210)
  let g := (gaussValue r u).add (screenedValue r u)
  mul (mul r.t r.t) ((mul r.t (one.sub (mul (mul a (one.add r.t)) u))).add (g.scale 2))

structure Prices where
  sd : Box
  yd : Box
  ss : Box
  ys : Box

def residual (r : Frame) (u : Box) (w : Prices) :=
  let t6 := powers r.t 6
  let slope := w.sd.add (mul (mul r.t t6) w.ss)
  let bias := w.yd.add (mul t6 w.ys)
  (value r u).sub (bias.add (mul slope u))

end Stage7C.Phase
