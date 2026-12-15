import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Lemmas

namespace RefinedBMV.AllNCubic.Interior
inductive Phase4AHorner where
  | constant (c : Int)
  | shift (axis : Fin 5) (degree : Nat) (lo hi : Phase4AHorner)

namespace Phase4AHorner

def eval {R : Type*} [CommRing R] (x : Fin 5 → R) : Phase4AHorner → R
  | .constant c => c
  | .shift j n lo hi => eval x lo + x j^n*eval x hi

def weight : Phase4AHorner → Nat
  | .constant c => c.natAbs
  | .shift _ _ lo hi => lo.weight+hi.weight

def extent (i : Fin 5) : Phase4AHorner → Nat
  | .constant _ => 0
  | .shift j n lo hi => max (extent i lo) (extent i hi + if i=j then n else 0)

theorem map_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 5 → R)
    (t : Phase4AHorner) : f (t.eval x) = t.eval (fun i => f (x i)) := by
  induction t with
  | constant c => simp [eval]
  | shift j n lo hi hl hh => simp [eval,hl,hh]

end Phase4AHorner
end RefinedBMV.AllNCubic.Interior
