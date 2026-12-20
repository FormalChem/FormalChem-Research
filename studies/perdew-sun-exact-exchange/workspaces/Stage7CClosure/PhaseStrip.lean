import Stage7CClosure.PhaseBudget
import Stage7CClosure.Cover

namespace Stage7C.Phase.Mass

def cells (p : Nat × Nat) (a b lo : Nat) : List Cell → Bool
  | [] => true
  | c::cs => charge p a b lo c.hi c.err && cells p a b c.hi cs

def strip (s : Strip) := cells (budget s.right) s.left s.right 0 s.cells

end Stage7C.Phase.Mass
