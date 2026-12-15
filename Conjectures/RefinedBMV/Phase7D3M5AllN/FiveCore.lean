import RadixCore

namespace RefinedBMV.Phase7H

def fiveForm (n : Nat) (a b c d e : Form) : Form :=
  .add (complete [a,b,c,d,e] (5*n))
    (.neg (.times (chooseCoeff (5*n+4) 4) ((a*b*c*d*e)^n)))

def fiveWeights (n : Nat) (r s : Form) : Payload :=
  ⟨fiveForm n r (r*s) (r*s) (r*s) (r*s),
   fiveForm n r r (r*s) (r*s) (r*s),
   fiveForm n r r r (r*s) (r*s),
   fiveForm n r r r r (r*s),
   fiveForm n (.lit 1) (r*s) (r*s) (r*s) (r*s),
   fiveForm n (.lit 1) r (r*s) (r*s) (r*s),
   fiveForm n (.lit 1) r r (r*s) (r*s),
   fiveForm n (.lit 1) r r r (r*s),
   fiveForm n (.lit 1) r r r r,
   fiveForm n (.lit 1) (.lit 1) (r*s) (r*s) (r*s),
   fiveForm n (.lit 1) (.lit 1) r (r*s) (r*s),
   fiveForm n (.lit 1) (.lit 1) r r (r*s),
   fiveForm n (.lit 1) (.lit 1) r r r,
   fiveForm n (.lit 1) (.lit 1) (.lit 1) (r*s) (r*s),
   fiveForm n (.lit 1) (.lit 1) (.lit 1) r (r*s),
   fiveForm n (.lit 1) (.lit 1) (.lit 1) r r,
   fiveForm n (.lit 1) (.lit 1) (.lit 1) (.lit 1) (r*s),
   fiveForm n (.lit 1) (.lit 1) (.lit 1) (.lit 1) r⟩

def fiveScales (n : Nat) (r s : Form) : Chart → Form × Form × Form
  | .first | .second =>
    ((r-1)*(.lit (5*n) : Form)*s^n, r*(s-1)*(.lit (5*n) : Form)*s^n, r*s)
  | .c102 => (r*(s-1)*s^n*Form.X, r*(s-1)*s^n*(Form.X+Form.Y),
      (r*s-1)*(Form.X+Form.Y))
  | .c120 => (r*(s-1),r-1,r-1)
  | _ => (1,1,1)

def AcceptFive (m : Nat) (q : Chart) (g : Payload → Form × Form × Form → Grid) : Prop :=
  ∃ f p, checkSlot f (g (fiveWeights m rootsX rootsY) (fiveScales m rootsX rootsY q)) p = true

end RefinedBMV.Phase7H
