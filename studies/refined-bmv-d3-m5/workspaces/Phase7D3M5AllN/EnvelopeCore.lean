import RadixCore

namespace RefinedBMV.Phase7H.Envelope

/-- The denominator clears six generalized binomial coefficients with
denominator five in the exponent. -/
def den : Nat := 11250000

structure Pair where
  lo : Form
  hi : Form

def pair (t : Form) (a b c d e g : Nat) : Pair :=
  let u := Form.lit den + .times a t + .times b (t^2) + .times c (t^3) +
    .times d (t^4) + .times e (t^5)
  ⟨u,u + .times g (t^6)⟩

def bracket (t : Form) : Nat → Pair
  | 1 => pair t 58500000 122850000 131040000 72072000 17297280 576576
  | 2 => pair t 60750000 133650000 151470000 90882000 25446960 1696464
  | 3 => pair t 63000000 144900000 173880000 113022000 36167040 3616704
  | 4 => pair t 65250000 156600000 198360000 138852000 49986720 6664896

  | _ => ⟨.lit den,.lit den⟩

def bounds (t : Form) (m : Nat) : Pair :=
  if m%5 = 0 then
    let u := Form.times den ((t+1)^(m/5))
    ⟨u,u⟩
  else
    let a := bracket t (m%5)
    let b := (t+1)^(m/5-5)
    ⟨b*a.lo,b*a.hi⟩

def majorant (a b : Pair) (negative : Bool) : Form :=
  if negative then a.hi*b.hi - (a.hi-a.lo)*(b.hi-b.lo)
  else a.hi*b.hi

def kernel (n : Nat) (u : List Form) (a b : Nat) (negative : Bool) : Form :=
  .times (den^2) (complete u n) -
    .times (chooseCoeff (n+4) 4) (majorant (bounds .X (a*n)) (bounds .Y (b*n)) negative)

def negative (k m : Nat) : Bool :=
  if k == 113 then m == 131 || m == 221 || m == 311 else
  if k == 122 then m == 122 || m == 212 || m == 221 || m == 311 else
  if k == 131 then m == 113 || m == 212 || m == 311 else
  if k == 212 then m == 122 || m == 131 || m == 212 || m == 221 else
  if k == 221 then m == 113 || m == 122 || m == 212 || m == 221 else
  if k == 311 then m == 113 || m == 122 || m == 131 else
  false

def weights (n k : Nat) : Payload :=
  let r := rootsX
  let t := r*rootsY
  ⟨kernel n [r,t,t,t,t] 5 4 (negative k 14),
   kernel n [r,r,t,t,t] 5 3 (negative k 23),
   kernel n [r,r,r,t,t] 5 2 (negative k 32),
   kernel n [r,r,r,r,t] 5 1 (negative k 41),
   kernel n [1,t,t,t,t] 4 4 (negative k 104),
   kernel n [1,r,t,t,t] 4 3 (negative k 113),
   kernel n [1,r,r,t,t] 4 2 (negative k 122),
   kernel n [1,r,r,r,t] 4 1 (negative k 131),
   kernel n [1,r,r,r,r] 4 0 (negative k 140),
   kernel n [1,1,t,t,t] 3 3 (negative k 203),
   kernel n [1,1,r,t,t] 3 2 (negative k 212),
   kernel n [1,1,r,r,t] 3 1 (negative k 221),
   kernel n [1,1,r,r,r] 3 0 (negative k 230),
   kernel n [1,1,1,t,t] 2 2 (negative k 302),
   kernel n [1,1,1,r,t] 2 1 (negative k 311),
   kernel n [1,1,1,r,r] 2 0 (negative k 320),
   kernel n [1,1,1,1,t] 1 1 (negative k 401),
   kernel n [1,1,1,1,r] 1 0 (negative k 410)⟩

def scales (n h l : Nat) : Chart → Form × Form × Form
  | .first | .second =>
    (Form.X*(.lit n : Form)*rootsY^h, rootsX*Form.Y*(.lit n : Form)*rootsY^h, rootsX*rootsY)
  | .c102 =>
    (rootsX*Form.Y*rootsY^(n/5)*Form.X,
     rootsX*Form.Y*rootsY^(n/5)*(Form.X+Form.Y)*(.lit l : Form),
     (rootsX*rootsY-1)*(Form.X+Form.Y))
  | .c120 => (rootsX*Form.Y,Form.X,Form.X)
  | _ => (1,1,1)

def Accept (n h k : Nat) (q : Chart) (g : Payload → Form × Form × Form → Grid) : Prop :=
  ∃ l f p, 0 < l ∧ checkSlot f (g (weights n k) (scales n h l q)) p = true

end RefinedBMV.Phase7H.Envelope
