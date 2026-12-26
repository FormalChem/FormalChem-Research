module

public import FormalChemResearch.PerdewSunFx.WordSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Coarse
open Blocks

@[expose] def blendNat (z j : ℕ) :=
  Nat.add (Nat.mul (61-j) (get82 z j)) (Nat.mul j (get82 z (j-1)))

@[expose] def cmp (q : Edge) (x y z a b c credit j : ℕ) :=
  let w := a*blendNat x j + b*blendNat y j + c*blendNat z j
  let u := (61-j)*q.1 + j*q.2
  Nat.ble (3*2^40*w)
    (credit + 2*2^44*61*62*2^80*u + 3*2^40*61*(a+b+c)*(2^81-2^44-220))

@[expose] def testAt (p q : Edge) (ws : List ℕ) (credit i : ℕ) :=
  let a := (62-i)*(61-i)*(2^40+p.1)*(2^40-p.1)
  let b := i*(62-i)*((2^40+p.1)*(2^40-p.2)+(2^40+p.2)*(2^40-p.1))
  let c := i*(i-1)*(2^40+p.2)*(2^40-p.2)
  (List.range 62).all (cmp q (ws[i]?.getD 0) (ws[i-1]?.getD 0) (ws[i-2]?.getD 0)
    a b c credit)

@[expose] def passes (p q : Edge) (ws : List ℕ) (credit : ℕ) :=
  (List.range 63).all (testAt p q ws credit)

end Coarse

end FormalChemResearch.PerdewSunFx.D128
