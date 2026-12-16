import Stage7CClosure.Sign80Row
import Stage7CClosure.PhaseData

namespace Stage7C.Sign80.Packed
open Phase
set_option exponentiation.threshold 4096

def allowance (d : Data) := (d.cell.negTop - d.cell.err) / (34*2^20)

def fee (t : Box) (p : Prices) (u : Box) :=
  let t6 := powers t 6
  let slope := p.sd.add (mul (mul t t6) p.ss)
  let bias := p.yd.add (mul t6 p.ys)
  bias.add (mul slope u)

def nodeOK (w : Row) (d : Data) (i j : Nat) :=
  let u := argU d.panel j
  let z := (smooth w (narrow u)).sub (narrow (fee w.t d.panel.prices u))
  let diff := z.add (narrow (collocate d.panel i j))
  smallArg (narrow u) && Nat.ble diff.radius (allowance d)

def batch (w : Row) (i : Nat) (ds : List Data) :=
  ds.all fun d => each (nodeOK w d i) 17

end Stage7C.Sign80.Packed
