import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Data

namespace ZZCatacondensedUnimod.Decode
open Lean Elab Tactic

/-- Leave conversion of the two closed expressions to the kernel, avoiding
a second reduction of the same large expression in the elaborator. -/
elab "by_conversion" : tactic => do
  let goal ← getMainGoal
  let some (_,_,rhs) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← Meta.mkEqRefl rhs)
  replaceMainGoal []

end ZZCatacondensedUnimod.Decode
