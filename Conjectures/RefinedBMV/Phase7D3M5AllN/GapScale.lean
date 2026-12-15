import RadixCore

namespace RefinedBMV.Phase7H

def aligned (n : Nat) (l : Nat) : Form × Form × Form :=
  let d := gapScales n .c102
  (d.1, .mul d.2.1 (.lit l), d.2.2)

def AcceptAligned (n : Nat) (g : Payload → Form × Form × Form → Grid) : Prop :=
  ∃ l f p, 0 < l ∧ checkSlot f (g (finiteWeights n) (aligned n l)) p = true

end RefinedBMV.Phase7H
