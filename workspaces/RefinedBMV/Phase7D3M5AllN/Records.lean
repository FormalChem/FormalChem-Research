import Std

namespace RefinedBMV.Phase7H.Newton

structure Powers where
  s : Nat
  v : Nat
  w : Nat

def Powers.degree (a : Powers) := a.s+a.v+a.w

structure Donor where
  stage : Nat
  k : Nat
  l : Nat
  d : Nat
  center : Powers
  left : Powers
  right : Powers
  a : Nat
  b : Nat
  c : Nat
  /-- Zero denotes initial/finite, otherwise the start of the top group. -/
  start : Nat
  leftY : Nat
  rightY : Nat

def donor (q : Donor) : Bool :=
  (if q.start == 0 then
     q.k == 5 && ((q.leftY == q.l && q.rightY == q.l) ||
       (14 ≤ q.l && q.l ≤ 29 && q.leftY == q.l+1 && q.rightY+1 == q.l)) &&
     6*(q.l+1) ≤ 10*q.l
   else q.start < q.k && 1 ≤ q.d && q.leftY == q.l && q.rightY == q.l &&
     q.k-q.start+1 ≤ 2*(q.k-q.start)) &&
  q.center.degree == 5 && q.left.degree == 5 && q.right.degree == 5 &&
  q.left.s+q.right.s == 2*q.center.s &&
  q.left.v+q.right.v == 2*q.center.v &&
  q.left.w+q.right.w == 2*q.center.w &&
  0 < q.a && 0 < q.b && 0 < q.c && q.c*q.c ≤ 2*q.a*q.b

abbrev Rate := Nat × Nat

def spaced (xs : List Rate) (d k : Nat) : Bool :=
  let a := xs.headD (0,0)
  0 < d && (List.range (k+1)).all
    (fun i => xs[i]? == some (a.1, a.2+i*d))

structure Record where
  xs : List Rate
  ys : List Rate
  moves : List Donor

def unpackAxis : Nat → Nat → List Rate
  | 0, _ => []
  | n+1, a => (0,a%1024) :: unpackAxis n (a/1024)

def Record.checkOne (r : Record) (n : Nat) (q : Donor) :=
  q.stage == n && donor q &&
  q.k+1 < r.xs.length && q.leftY < r.ys.length &&
  q.rightY < r.ys.length && q.l < r.ys.length &&
  if q.start == 0 then
    spaced r.xs (if n == 51 then 5 else 1) 6 &&
      (q.leftY == q.l || spaced r.ys 1 (q.l+1))
  else
    q.start ≤ r.xs.length && spaced (r.xs.drop q.start) 5 (q.k-q.start+1)

def Record.check (r : Record) (n : Nat) := r.moves.all (r.checkOne n)

def selectRecord (rs : List Record) (n : Nat) :=
  rs[n-1]?.getD ⟨[],[],[]⟩

def checkRecords (rs : List Record) :=
  rs.length == 51 && (List.range 51).all (fun i => (selectRecord rs (i+1)).check (i+1))

end RefinedBMV.Phase7H.Newton
