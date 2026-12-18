import Phase4APositiveDigits
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

inductive Expression where
  | constant (v : Int)
  | coord
  | add (a b : Expression)
  | sub (a b : Expression)
  | mul (a b : Expression)
  | pow (a : Expression) (n : Nat)

namespace Expression

def integer (x : Int) : Expression → Int
  | .constant c => c
  | .coord => x
  | .add a b => a.integer x+b.integer x
  | .sub a b => a.integer x-b.integer x
  | .mul a b => a.integer x*b.integer x
  | .pow a n => a.integer x^n

def degree : Expression → Nat
  | .constant _ => 0
  | .coord => 1
  | .add a b | .sub a b => max a.degree b.degree
  | .mul a b => a.degree+b.degree
  | .pow a n => n*a.degree

def bound : Expression → Nat
  | .constant c => c.natAbs
  | .coord => 1
  | .add a b | .sub a b => a.bound+b.bound
  | .mul a b => a.bound*b.bound
  | .pow a n => a.bound^n

def listSum (xs : List Expression) := xs.foldr Expression.add (.constant 0)

def check (p : Expression) (B : Int) : Bool :=
  decide (2*(p.bound:Int)<B) && smallDigits B (p.degree+1) (p.integer B)

end Expression
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
