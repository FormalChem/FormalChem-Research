module

public import Init

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- The entire certificate format reduces in Init. The integer tensor path
   decodes its own radial endpoints and checks them against the current
   normalized box. Legacy uses rational lines and the far/near split. -/
namespace AtomicIonization.Unconditional

/-- The actual denominator is strictly positive, including for unreduced entries. -/
structure Q where
  n : Int
  d : Nat
  pos : 0 < d := by decide

instance (n : Nat) : OfNat Q n := ⟨⟨n, 1, by decide⟩⟩
instance : Add Q := ⟨fun a b => ⟨a.n*b.d+b.n*a.d, a.d*b.d, Nat.mul_pos a.pos b.pos⟩⟩
instance : Neg Q := ⟨fun a => ⟨-a.n, a.d, a.pos⟩⟩
instance : Sub Q := ⟨fun a b => a + -b⟩
instance : Mul Q := ⟨fun a b => ⟨a.n*b.n, a.d*b.d, Nat.mul_pos a.pos b.pos⟩⟩
def Q.inv (a : Q) : Q :=
  match a.n with
  | .ofNat 0 => 0
  | .ofNat (n+1) => ⟨a.d, n+1, Nat.zero_lt_succ _⟩
  | .negSucc n => ⟨-(a.d:Int), n+1, Nat.zero_lt_succ _⟩
instance : Div Q := ⟨fun a b => a * b.inv⟩
def Q.le (a b : Q) := decide (a.n*b.d ≤ b.n*a.d)
def Q.lt (a b : Q) := decide (a.n*b.d < b.n*a.d)
def Q.eqv (a b : Q) := decide (a.n*b.d = b.n*a.d)
def Q.min (a b : Q) := if a.le b then a else b
def Q.max (a b : Q) := if a.le b then b else a

def Q.toRat (q : Q) : Rat := q.n / (q.d : Rat)

def Q.reduced (q : Q) : Q :=
  let r := q.toRat
  ⟨r.num,r.den,r.den_pos⟩

abbrev I := Fin 5
abbrev Vec := I → Q
structure PureBox where
  lo : Vec
  hi : Vec

def pureRoot : PureBox := ⟨fun _ => 0, fun _ => 700⟩
def PureBox.mid (b : PureBox) (i : I) := (b.lo i+b.hi i)/2
def vec {α} (a b c d e : α) (i : I) :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

def pureNormalize (box : PureBox) : PureBox :=
  let l := box.lo
  let h := box.hi
  ⟨vec (l 0) ((l 0).max (l 1)) ((l 0).max ((l 1).max (l 2)))
     ((l 0).max ((l 1).max ((l 2).max (l 3))))
     ((l 0).max ((l 1).max ((l 2).max ((l 3).max (l 4))))),
   vec ((h 0).min ((h 1).min ((h 2).min ((h 3).min (h 4)))))
     ((h 1).min ((h 2).min ((h 3).min (h 4)))) ((h 2).min ((h 3).min (h 4)))
     ((h 3).min (h 4)) (h 4)⟩

def pureChild (box : PureBox) (i : I) (cut : Q) (upper : Bool) : PureBox :=
  pureNormalize (if upper then ⟨fun j => if j=i then cut else box.lo j, box.hi⟩
   else ⟨box.lo, fun j => if j=i then cut else box.hi j⟩ : PureBox)

def pairs : List (I × I) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

/- Certificate format for the one-dimensional corner and distance estimates. -/
namespace Legacy

def sq (a : Q) := a*a
def cube (a : Q) := a*a*a

def sum5 (f : Vec) := f 0 + f 1 + f 2 + f 3 + f 4
def qsum := List.foldr (· + ·) (0 : Q)
def beta : Q := ⟨5,2,by decide⟩

structure Field where
  c : Vec
  edges : I → Vec
  s : Vec

def Field.K (f : Field) (i j : I) := if i=j then 0 else if i ≤ j then f.edges i j else f.edges j i
def Field.constant (f : Field) :=
  -(sum5 fun i => f.c i * (sum5 (fun j => sq (f.K i j)) + sq (f.s i)))
def Field.gamma (f : Field) (i j : I) :=
  -2*(f.c i*(1-f.s i)+f.c j*(1-f.s j))*f.K i j - 2*sum5 (fun m => f.c m*f.K m i*f.K m j)
def gram (rows : List Vec) (i j : I) := qsum (rows.map fun v => v i*v j)

structure Line where
  z : Q
  u : Q
  v : Q

structure Angular extends Line where
  cut : Q
  dl : Q
  du : Q

/-- Integer monomial coefficients divided by a shared positive denominator. -/
structure Poly where
  coeff : List Int
  denPred : Nat

def Poly.rationals (p : Poly) : List Q :=
  p.coeff.map fun z => ⟨z,p.denPred+1,Nat.zero_lt_succ _⟩

def evalNat (t : Nat) (p : List Nat) : Nat := p.foldr (fun a n => a+t*n) 0

/-- Homogeneous Horner evaluation, with the denominator power shared. -/
def homogeneous (x y : Int) : List Int → Int × Int
  | [] => (0,1)
  | [a] => (a,1)
  | a::b::p =>
    let (v,d) := homogeneous x y (b::p)
    let e := y*d
    (a*e+x*v,e)

inductive Intervals where
  | direct
  | segment (a b : Int) (denPred scalePred point : Nat) (bern : List Nat)
  | split (l r : Intervals)

/-- A bound for the absolute numerator and denominator at integer points 0,…,7. -/
def envelope (x y : Nat) : List Int → Nat × Nat
  | [] => (0,1)
  | [a] => (a.natAbs,1)
  | a::b::p =>
    let (v,d) := envelope x y (b::p)
    let e := y*d
    (a.natAbs*e+x*v,e)

/-- If both degree-seven forms agree at T, their difference at i is divisible
    by T-i. The checked magnitude bound forces equality at each i = 0,…,7. -/
def checkSegment (p : Poly) (lo hi : Q) (a b : Int) (d s t : Nat) (w : List Nat) :=
  let h := d+1
  let peak := (envelope (a.natAbs+7*b.natAbs) (8*h) p.coeff).1
  lo.eqv ⟨a,h,Nat.zero_lt_succ _⟩ && hi.eqv ⟨b,h,Nat.zero_lt_succ _⟩ &&
    decide (a < b) && decide (w.length = 8) && decide (8 + peak + (s+1)*evalNat 7 w ≤ t) &&
    decide ((homogeneous (a+b*t) ((h:Int)*(1+t)) p.coeff).1 = ((s+1)*evalNat t w : Nat))

def checkIntervals (p : Poly) (lo hi : Q) : Nat → Intervals → Bool
  | _, .direct => false
  | _, .segment a b d s t w => checkSegment p lo hi a b d s t w
  | 0, .split _ _ => false
  | n+1, .split l r =>
    let mid := (lo+hi)/2
    checkIntervals p lo mid n l && checkIntervals p mid hi n r

structure Corner where
  poly : Poly
  cover : Intervals

def farPoly (a b r s g B m u v : Q) : List Q :=
  let A := sq a+sq b+beta
  let t := (sq a+sq b)/(2*a*b)
  let w := -1/(2*a*b)
  [-A*(sq r+sq s-2*r*s*t), 0, 2*(A+2*a*(r-a)+2*b*(s-b))+A*(1+2*r*s*w),
   2*(g*t-3*B*sq t+B-m-u*r-v*s), 0, 2*(g*w-6*B*t*w), 0, -6*B*sq w]

/-- Compute a Bernstein row in the kernel. The input contains no corner literals.
    Integer specialization of the degree-preserving homogeneous substitution. -/
def addRow : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: addRow p q

def linearRow (a b : Int) (p : List Int) :=
  addRow (p.map (a * ·)) (0 :: p.map (b * ·))

def transformRow (a b h : Int) : List Int → List Int × List Int
  | [] => ([],[1])
  | [u] => ([u],[1])
  | u::v::p =>
    let (num,den) := transformRow a b h (v::p)
    let den' := linearRow h h den
    (addRow (den'.map (· * u)) (linearRow a b num), den')

def clearRow : List Rat → List Int × Nat
  | [] => ([],1)
  | a::p =>
    let (l,d) := clearRow p
    (a.num * (d : Int) :: l.map ((a.den : Int) * ·), a.den*d)

def directBern (p : List Int) (lo hi : Rat) :=
  let h : Int := lo.den * (hi.den : Int)
  decide (lo < hi) && (transformRow (lo.num * hi.den) (hi.num * lo.den) h p).1.all (fun z => decide (0 ≤ z))

def directCover (p : List Int) (lo hi : Rat) : Nat → Bool
  | 0 => directBern p lo hi
  | k+1 => directBern p lo hi ||
      (directCover p lo ((lo+hi)/2) k && directCover p ((lo+hi)/2) hi k)

def computedCorner : Corner := ⟨⟨[],0⟩, .direct⟩

def checkCorner (p : List Q) (lo hi : Q) (w : Corner) :=
  match w.cover with
  | .direct => directCover (clearRow (p.map Q.toRat)).1 lo.toRat hi.toRat 8
  | _ => List.isEqv p w.poly.rationals Q.eqv && checkIntervals w.poly lo hi 8 w.cover

def minQuad (a b c l u : Q) : Q :=
  let q := fun x => a*sq x+b*x+c
  let p := -b/(2*a)
  if (0:Q).lt a && l.le p && p.le u then q p else (q l).min (q u)

def checkAngular (l h L H g B : Q) (p : Angular) (w : Bool → Bool → Corner) :=
  let a := (l+h)/2
  let b := (L+H)/2
  let gap := (h-L).max (H-l)
  (0:Q).le l && (0:Q).le L && (0:Q).lt a && (0:Q).lt b && (-1:Q).le p.cut &&
    p.cut.le 1 && (0:Q).lt p.dl && (sq p.dl).le (sq a+sq b-2*a*b*p.cut) &&
    [false,true].all (fun i => [false,true].all fun j =>
      checkCorner (farPoly a b (if i then h else l) (if j then H else L)
        g B p.z p.u p.v) p.dl (a+b) (w i j)) &&
    (p.cut.eqv 1 || ((0:Q).lt p.du && (sq gap+2*h*H*(1-p.cut)).le (sq p.du) &&
      (p.z+(p.u*l).max (p.u*h)+(p.v*L).max (p.v*H)).le
        ((sq l+sq L+beta)/p.du + minQuad (-3*B) g B p.cut 1)))

inductive Support where
  | triangle
  | gram (k p : Q)
  | angular (p : Angular) (w : Bool → Bool → Corner)

structure Leaf where
  outer : Bool
  field : Field
  dist : List Vec
  dip : List Vec
  quad : List Vec
  support : I → I → Support
  lower : Vec
  line : I → I → Line
  g : I → I → Q
  B : I → I → Q
  slope : Vec
  quadCoeff : Vec

def exterior (l : Leaf) (i : I) := l.outer && decide (2 ≤ i)
def pairLine (b : PureBox) (l : Leaf) (i j : I) : Line :=
  let a := b.mid i
  let t := b.mid j
  let cap := b.hi i+b.hi j
  match l.support i j with
  | .triangle =>
    let s := (sq a+sq t)/sq (a+t)
    ⟨5/cap, (if exterior l i then 0 else 2*a/(a+t)-s)-beta/sq cap,
      (if exterior l i then 0 else 2*t/(a+t)-s)-beta/sq cap⟩
  | .gram k p =>
    let q := p+⟨1,1000000,by decide⟩
    let u := 2*k/q*a
    let v := 2*k/q*t
    ⟨(3/2)*k*sq p-u*a-v*t-2*k*(1/p-1/q)*(a*(a-b.lo i)+t*(t-b.lo j)),u,v⟩
  | .angular p _ => p.toLine

def checkPair (b : PureBox) (l : Leaf) (i j : I) : Bool :=
  let a := b.mid i
  let t := b.mid j
  let k := gram l.dist i j
  let g := l.g i j
  let B := l.B i j
  let z := l.line i j
  let v := pairLine b l i j
  g.eqv (l.field.gamma i j-2*gram l.dip i j) && B.eqv (gram l.quad i j) &&
  z.z.eqv v.z && z.u.eqv v.u && z.v.eqv v.v &&
  match l.support i j with
  | .triangle => k.eqv 0 && g.eqv 0 && B.eqv 0 && (0:Q).lt (b.hi i+b.hi j) && (0:Q).lt (a+t)
  | .gram h p =>
    !(exterior l i) && g.eqv 0 && B.eqv 0 && (0:Q).le a && (0:Q).le t && (0:Q).le h &&
    (cube h).le k && (0:Q).lt p && (cube p).le (beta+sq a+sq t) &&
    (beta+sq a+sq t).le (cube (p+⟨1,1000000,by decide⟩))
  | .angular p w => !(exterior l i) && k.eqv 0 && checkAngular (b.lo i) (b.hi i) (b.lo j) (b.hi j) g B p w

def moments (i : I) : Q × Q × Q :=
  if i=0 then (23/20,22189/6250,2407/10000) else
  if i=1 then (2,126409/200000,5161/10000) else (0,1,0)

structure Cell where
  lo : Q
  hi : Q
  m : Q
  c : Q
def screenCells : List Cell := [
  ⟨0, 3/25, -5/3, 0⟩,
  ⟨3/25, 27/100, -431/150, 181/1250⟩,
  ⟨27/100, 43/100, -87/20, 1087/2000⟩,
  ⟨43/100, 31/50, -1249/190, 14247/9500⟩,
  ⟨31/50, 17/20, -734/115, 3971/2875⟩,
  ⟨17/20, 28/25, -251/54, -2513/27000⟩,
  ⟨28/25, 29/20, -538/165, -10871/6600⟩,
  ⟨29/20, 37/20, -431/200, -13001/4000⟩,
  ⟨37/20, 47/20, -153/125, -24863/5000⟩,
  ⟨47/20, 3, -236/325, -79853/13000⟩,
  ⟨3, 4, -183/500, -7223/1000⟩,
  ⟨4, 11/2, -271/1500, -23893/3000⟩,
  ⟨11/2, 8, 3/625, -22461/2500⟩,
  ⟨8, 12, 333/4000, -2403/250⟩,
  ⟨12, 20, 813/8000, -3933/400⟩,
  ⟨20, 700, 0, -39/5⟩]

def checkQuadratic (a b c l u f : Q) := u.lt l || f.le (minQuad a b c l u)
def checkCoordinate (lo hi q m b d lam f : Q) :=
  (0:Q).le lo && hi.le 700 && screenCells.all fun C =>
    let l := lo.max C.lo
    let u := hi.min C.hi
    checkQuadratic q (m-C.m) (-C.c) l (u.min b) f &&
    checkQuadratic (q+lam) (m-C.m-2*lam*b) (lam*sq b-lam/(2*d)-C.c) (l.max b) u f

def slope (l : Leaf) (i : I) :=
  -3 + (if exterior l i then 15/13 else 0) +
    qsum (pairs.map fun (j,k) => if i=j then (l.line j k).u else if i=k then (l.line j k).v else 0)
/-- Fill derived fields from the small certificate. Reduction keeps the same
    checkLeaf obligations as an explicitly supplied field. -/
def compactP12 (box : PureBox) (field : Field) (dip quad : List Vec)
    (support : I → I → Support) (lower : Vec) : Leaf :=
  let seed : Leaf := ⟨false,field,[],dip,quad,support,lower,(fun _ _ => ⟨0,0,0⟩),
    (fun _ _ => 0),(fun _ _ => 0),(fun _ => 0),(fun _ => 0)⟩
  let lines := { seed with
    line := pairLine box seed
    g := fun i j => (field.gamma i j-2*gram dip i j).reduced
    B := fun i j => (gram quad i j).reduced }
  { lines with slope := fun i => (slope lines i).reduced }

/-- Signed fixed-width grid words for the ten edges, five shifts, ten
    six-component pair certificates, five radial bounds and the Gram factors. -/
def gridP12 (box : PureBox) (denPred width words triangular dipRows quadRows : Nat) : Leaf :=
  let q := fun (i : Nat) =>
    let n := (words >>> (i*width)) &&& ((1 <<< width)-1)
    (⟨if n%2=0 then Int.ofNat (n/2) else Int.negSucc (n/2),
       denPred+1,Nat.zero_lt_succ _⟩ : Q)
  let pair := fun (i j : I) => i.val*(9-i.val)/2+j.val-i.val-1
  let factors := fun (offset n : Nat) =>
    (List.range n).map fun k (i : I) => q (offset+5*k+i.val)
  compactP12 box
    ⟨fun i => (1+beta/sq (box.hi i))/4, fun i j => q (pair i j), fun i => q (10+i.val)⟩
    (factors 80 dipRows) (factors (80+5*dipRows) quadRows)
    (fun i j =>
      let k := pair i j
      let p := 15+6*k
      if triangular.testBit k then .triangle else
        .angular ⟨⟨q p,q (p+1),q (p+2)⟩,q (p+3),q (p+4),q (p+5)⟩ (fun _ _ => computedCorner))
    (fun i => q (75+i.val))

def total (l : Leaf) :=
  l.field.constant - sum5 (fun i => gram l.dip i i + gram l.quad i i) +
    qsum (pairs.map fun (i,j) => (l.line i j).z)

def checkLeaf (b : PureBox) (l : Leaf) :=
  (pairs.all fun (i,j) => checkPair b l i j) &&
  ((List.finRange 5).all fun i =>
    let (m,d,v) := moments i
    let c := l.field.c i
    (l.slope i).eqv (slope l i) && (l.quadCoeff i).eqv (-(sum5 (gram l.dist i))/2) &&
    (0:Q).le c && (0:Q).le (b.lo i) && ((4*c).le 1 || ((4*c-1)*sq (b.hi i)).le beta) &&
    checkCoordinate (b.lo i) (b.hi i) (l.quadCoeff i) (l.slope i) m d v (l.lower i)) &&
  (77/2:Q).le (total l + sum5 l.lower)

end Legacy

def isq (x : Int) := x*x
def base : Nat := 1 <<< 384
def mask : Nat := (((1 <<< 57600)-1) / (base-1)) <<< 383

/-- Product of the three homogeneous substitutions at strides 1, 5 and 25. -/
def checkSeg (l h L H d q u v m g b a z : Int) : Bool :=
  let X : Int := base
  let Y : Int := (1 : Nat) <<< 1920
  let T : Int := (1 : Nat) <<< 9600
  let x := (l+h*X)*(1+Y)
  let y := (L+H*Y)*(1+X)
  let r := d*(1+X)*(1+Y)
  let t := a+z*T
  let w := 512*(1+T)
  let n := isq x+isq y
  let D := n*w-2*x*y*t
  let A := 2*n+5*isq r
  let P := (m*r+u*x+v*y)*isq w - g*r*t*w + b*r*(3*isq t-isq w)
  let F := isq (A*q*isq w)*w - 4*D*isq P
  let xx := 2*(l+h)
  let yy := 2*(L+H)
  let rr := 4*d
  let tt : Int := 1024
  let nn := isq xx+isq yy
  let boundP := (m.natAbs*rr+u.natAbs*xx+v.natAbs*yy+(g.natAbs+4*b.natAbs : Nat)*rr)*isq tt
  let bound := isq ((2*nn+5*isq rr)*q*isq tt)*tt + 4*isq (xx+yy)*tt*isq boundP
  decide (bound < (base : Int)/2) && (((F + mask).toNat &&& mask) == mask)

/-- Each greedy cover supplies just successive right endpoints, in 11-bit
    words. The verifier checks adjacency, progress and the final endpoint. -/
def cover (f : Int → Int → Bool) (w a : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let b := w % 2048
    decide (a < b) && decide (b ≤ 1024) && f (Int.ofNat a-512) (Int.ofNat b-512) &&
      (b == 1024 || cover f (w >>> 11) b n)

/-- Little-endian 64-bit words with zigzag-encoded signs. -/
def readZ (w i : Nat) : Int :=
  let n := (w >>> (i*64)) % 18446744073709551616
  if n%2=0 then Int.ofNat (n/2) else Int.negSucc (n/2)

def scaleS : Int := 4732569107337357000000000000
def loGrid : Int := 1000000000000
/-- Cell endpoints are in hundredths. Slopes and intercepts use scaleS. -/
def screenCells : List (Int × Int × Int × Int) := [(0, 12, -7887615178895595000000000000, 0),
  (12, 27, -13598248568416005780000000000, 685276006742449293600000000),
  (27, 43, -20586675616917502950000000000, 2572151309837853529500000000),
  (43, 62, -31110414816128204700000000000, 7097359165498455282000000000),
  (62, 85, -30206136737266261200000000000, 6536706756604050312000000000),
  (85, 112, -21997682332253270500000000000, -440479487656991783000000000),
  (112, 145, -15431043513621200400000000000, -7795114964524910295000000000),
  (145, 185, -10198686426312004335000000000, -15382032741123244589250000000),
  (185, 235, -5792664587380924968000000000, -23533173143145741418200000000),
  (235, 300, -3436573259481896160000000000, -29069987763708459117000000000),
  (300, 400, -1732120293285472662000000000, -34183346662297729611000000000),
  (400, 550, -855017485392282498000000000, -37691757893870490267000000000),
  (550, 800, 22716331715219313600000000, -42519293887961750230800000000),
  (800, 1200, 393986378185834970250000000, -45489454259726675484000000000),
  (1200, 2000, 480947335533158905125000000, -46532985747894562702500000000),
  (2000, 70000, 0, -36914039037231384600000000000)]

/-- The three words are 100 b, scaleS λ and scaleS λ/(2 d). -/
def moments (i : Nat) : Int × Int × Int :=
  if i=0 then (115, 1139129384136101829900000000, 160429912363122187500000000) else
  if i=1 then (200, 2442478916296809947700000000, 1932203337022530000000000000) else (0, 0, 0)

def radialTest (p c b a j r s : Int) : Bool :=
  let f := fun z => p*z+c
  let g := fun z => f z + a*isq (z-b)-j
  let v := max b r
  decide (s < r) ||
    ((decide (b ≤ r) || (decide (0 ≤ f r) && decide (0 ≤ f (min s b)))) &&
      (decide (s < v) || (decide (0 ≤ g v) && decide (0 ≤ g s) &&
        (decide (a = 0) || decide (-p < 2*a*(v-b)) || decide (2*a*(s-b) < -p) ||
          decide (isq p ≤ 4*a*(f b-j))))))

def lower (i : Nat) (d W l h slope floor : Int) : Bool :=
  let D := d*100
  let (B,A,J) := moments i
  let b := B*d
  let a := A*W
  let j := J*W*isq D
  let low := floor * (scaleS / loGrid) * W * isq D
  screenCells.all fun (x,y,m,t) =>
    let r := max (x*d) (l*100)
    let s := min (y*d) (h*100)
    let p := (slope*scaleS-m*W)*D
    let c := -(t*W*isq D)-low
    radialTest p c b a j r s

def sum5 (f : I → Int) := f 0 + f 1 + f 2 + f 3 + f 4

def idx (i j : I) := i.val*(9-i.val)/2+j.val-i.val-1

/-- All coefficients are integers. The radii use d, the field and the two
    Gram factors use W, the kinetic caps use C, and the floors use loGrid. -/
structure Tensor where
  d : Int
  W : Int
  C : Int
  lo : I → Int
  hi : I → Int
  c : I → Int
  edges : I → I → Int
  s : I → Int
  u : I → I → Int
  v : I → I → Int
  m : I → I → Int
  dip : List (I → Int)
  quad : List (I → Int)
  floor : I → Int

/-- Words 0–9 hold the box, 10–19 the upper triangle of K, 20–24 the
    shifts and 25–54 the ten (u,v,m) triples. Gram rows follow at 55. -/
def decodeTensor (d W : Int) (w rowsU rowsV floors : Nat) : Tensor :=
  let z := readZ w
  let h := fun i : I => z (2*i.val+1)
  let C := 8*isq (h 0*h 1*h 2*h 3*h 4)
  let rows := fun off n => (List.range n).map fun k (i : I) => z (off+5*k+i.val)
  ⟨d, W, C, fun i => z (2*i.val), h,
   fun i => C/(8*isq (h i))*(2*isq (h i)+5*isq d),
   fun i j => z (10+idx i j), fun i => z (20+i.val),
   fun i j => z (25+3*idx i j), fun i j => z (26+3*idx i j),
   fun i j => z (27+3*idx i j), rows 55 rowsU, rows (55+5*rowsU) rowsV,
   fun i => readZ floors i.val⟩

def dot (rows : List (I → Int)) (i j : I) :=
  (rows.map fun row => row i * row j).sum

namespace Tensor

def K (t : Tensor) (i j : I) := if i=j then 0 else if i ≤ j then t.edges i j else t.edges j i

def constant (t : Tensor) :=
  -(sum5 fun i => t.c i * (sum5 (fun j => isq (t.K i j))+isq (t.s i)) +
    t.C*(dot t.dip i i + dot t.quad i i))

def slope (t : Tensor) (i : I) :=
  -3*t.W + (pairs.map fun (j,k) =>
    if i=j then t.u j k else if i=k then t.v j k else 0).sum

def total (t : Tensor) :=
  (t.constant + t.C*t.W*(pairs.map fun (i,j) => t.m i j).sum)*loGrid +
    t.C*t.W*t.W*sum5 t.floor

def g (t : Tensor) (i j : I) :=
  -2*(t.c i*(t.W-t.s i)+t.c j*(t.W-t.s j))*t.K i j -
    2*sum5 (fun k => t.c k*t.K k i*t.K k j) - 2*t.C*dot t.dip i j

def b (t : Tensor) (i j : I) := t.C*dot t.quad i j

def checkCoord (t : Tensor) (box : PureBox) (i : I) :=
  let l := t.lo i
  let h := t.hi i
  decide ((box.lo i).n*t.d = l*(box.lo i).d ∧ (box.hi i).n*t.d = h*(box.hi i).d) &&
  decide (0 ≤ l ∧ l ≤ h ∧ 0 < h ∧ h ≤ 700*t.d) &&
  decide (0 ≤ t.c i ∧ 8*t.c i*isq h ≤ t.C*(2*isq h+5*isq t.d)) &&
  lower i.val t.d t.W l h (t.slope i) (t.floor i)

def checkPair (t : Tensor) (i j : I) (code : Nat) :=
  let G := t.g i j
  let B := t.b i j
  let red : Int := Nat.gcd (t.C*t.W).natAbs (Nat.gcd G.natAbs B.natAbs)
  let scale := t.C*t.W/red
  cover (checkSeg (t.lo i) (t.hi i) (t.lo j) (t.hi j) t.d (scale*t.W)
    (t.u i j*scale) (t.v i j*scale) (t.m i j*scale) (G/red) (B/red)) code 0 1024

def check (t : Tensor) (box : PureBox) (covers : List Nat) :=
  decide (0 < t.d ∧ 0 < t.W ∧ 0 < t.C ∧ covers.length = 10) &&
  (List.finRange 5).all (t.checkCoord box) &&
  decide (77*t.C*t.W*t.W*loGrid ≤ 2*t.total) &&
  pairs.all fun (i,j) => t.checkPair i j (covers.getD (idx i j) 0)

end Tensor

/-- Reconstruct a single box directly from the compact radial words with denominator denPred + 1. -/
def packedBox (denPred : Nat) (w : Nat) : PureBox :=
  let q := fun k => (⟨readZ w k, denPred+1, Nat.zero_lt_succ _⟩ : Q)
  ⟨fun i => q (2*i.val), fun i => q (2*i.val+1)⟩

inductive MixedLeaf where
  | tensorP12 (d W : Int) (w rowsU rowsV : Nat) (covers : List Nat) (floors : Nat)
  | legacyP12 (w : Legacy.Leaf)
  | p1Gram (w : Legacy.Leaf)
  | triangle (w : Legacy.Leaf)
  | outer (w : Legacy.Leaf)

def checkMixedLeaf (box : PureBox) : MixedLeaf → Bool
  | .tensorP12 d W w ru rv covers floors => (decodeTensor d W w ru rv floors).check box covers
  | .legacyP12 l => (!l.outer && l.dist.isEmpty) && Legacy.checkLeaf box l
  | .p1Gram l => (!l.outer && !l.dist.isEmpty) && Legacy.checkLeaf box l
  | .triangle l => (!l.outer && l.dist.isEmpty &&
      pairs.all fun (i,j) => match l.support i j with | .triangle => true | _ => false) &&
      Legacy.checkLeaf box l
  | .outer l => l.outer && Legacy.checkLeaf box l

inductive MixedTree where
  | leaf (w : MixedLeaf)
  | split (axis : I) (cut : Q) (lower upper : MixedTree)

def checkMixedTreeAt (box : PureBox) : MixedTree → Bool
  | .leaf w => checkMixedLeaf box w
  | .split i c l u => (box.lo i).lt c && c.lt (box.hi i) &&
      checkMixedTreeAt (pureChild box i c false) l && checkMixedTreeAt (pureChild box i c true) u

end AtomicIonization.Unconditional
