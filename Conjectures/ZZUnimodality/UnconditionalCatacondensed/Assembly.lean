import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rules

namespace ZZCatacondensedUnimod.Bounds

def part (s : Slab) := handles s (dummy::s.cells) (dummy::s.cells) s.lo s.hi

theorem assemble (s : Slab) (zero : part s 0 0) (one : part s 1 1)
    (short : part s 2 3) (middle : part s 4 7) (long : part s 8 16) : SlabClosed s := by
  apply close
  exact bisectL s _ _ _ _ 0 7 16
    (bisectL s _ _ _ _ 0 3 7
      (bisectL s _ _ _ _ 0 1 3 (bisectL s _ _ _ _ 0 0 1 zero one) short) middle) long

end ZZCatacondensedUnimod.Bounds
