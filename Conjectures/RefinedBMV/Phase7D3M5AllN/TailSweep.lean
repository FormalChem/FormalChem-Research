import Records

namespace RefinedBMV.Phase7H.Newton.Sweep

abbrev Stream := List (Nat × Int)

def rate (B : Nat) (r : Rate) := r.1 * B + r.2

/-- Each input point contributes one successive product to every column
up to and including the first node equal to the point. -/
def accumulate (x v : Nat) : List Nat → List Nat → List Nat
  | _, [] => []
  | [], z => z
  | r::rs, z::zs =>
    if Nat.beq r x then Nat.add z v :: zs
    else Nat.add z v :: accumulate x (Nat.mul v (Nat.sub x r)) rs zs

def totals (rs : List Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate rs.length 0
  | x::l => accumulate x.1 x.2 rs (totals rs l)

def parts (rs : List Nat) (l : Stream) :=
  (totals rs (l.filterMap fun x => match x.2 with
     | .ofNat v => some (x.1, v)
     | .negSucc _ => none),
   totals rs (l.filterMap fun x => match x.2 with
     | .ofNat _ => none
     | .negSucc v => some (x.1, v+1)))

def project (rs : List Nat) (l : Stream) :=
  let p := parts rs l
  List.zipWith (fun (a b : Nat) => (a:Int) - b) p.1 p.2

def ordered (rs : List Nat) : Bool :=
  rs.Pairwise (· ≤ ·) |> decide

def fits (rs : List Nat) (l : Stream) := l.all fun a => rs.contains a.1

def mask (B n : Nat) := (B/2-1)*((B^n-1)/(B-1))

def direct (m : Nat) : Nat → List Nat → List Nat → Bool
  | skip, u::us, v::vs =>
    let z := Nat.sub u v
    (skip % 2 == 1 || (Nat.ble v u && Nat.beq (Nat.land z m) z)) && direct m (skip/2) us vs
  | _, [], [] => true
  | _, _, _ => false

def check (rs : List Nat) (m skip : Nat) (l : Stream) :=
  let p := parts rs l
  fits rs l && direct m skip p.1 p.2

end RefinedBMV.Phase7H.Newton.Sweep
