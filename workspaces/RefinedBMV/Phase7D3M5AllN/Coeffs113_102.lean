import RadixCore

namespace RefinedBMV.Phase7H

def grid113_102 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add w.w032 (.add (.times 3 w.w041) w.w122)) (.add (.neg (.times 2 w.w131)) (.add w.w140 w.w212))) (.add (.add (.neg (.times 2 w.w221)) (.add w.w230 w.w302)) (.add (.add (.neg (.times 2 w.w311)) w.w320) (.add (.times 3 w.w401) w.w410)))) (.pow d.2.2 5)),
    (.mul (.mul (.add (.add (.add (.times 3 w.w032) (.add (.times 12 w.w041) (.times 3 w.w122))) (.add (.neg (.times 8 w.w131)) (.add (.times 5 w.w140) (.times 3 w.w212)))) (.add (.add (.neg (.times 8 w.w221)) (.add (.times 5 w.w230) (.times 3 w.w302))) (.add (.add (.neg (.times 8 w.w311)) (.times 5 w.w320)) (.add (.times 12 w.w401) (.times 5 w.w410))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.add (.add (.add (.times 3 w.w032) (.add (.times 18 w.w041) (.times 3 w.w122))) (.add (.neg (.times 12 w.w131)) (.add (.times 10 w.w140) (.times 3 w.w212)))) (.add (.add (.neg (.times 12 w.w221)) (.add (.times 10 w.w230) (.times 3 w.w302))) (.add (.add (.neg (.times 12 w.w311)) (.times 10 w.w320)) (.add (.times 18 w.w401) (.times 10 w.w410))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.add (.add (.add w.w032 (.add (.times 12 w.w041) w.w122)) (.add (.neg (.times 8 w.w131)) (.add (.times 10 w.w140) w.w212))) (.add (.add (.neg (.times 8 w.w221)) (.add (.times 10 w.w230) w.w302)) (.add (.add (.neg (.times 8 w.w311)) (.times 10 w.w320)) (.add (.times 12 w.w401) (.times 10 w.w410))))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.add (.add (.add (.times 3 w.w041) (.neg (.times 2 w.w131))) (.add (.times 5 w.w140) (.neg (.times 2 w.w221)))) (.add (.add (.times 5 w.w230) (.neg (.times 2 w.w311))) (.add (.times 5 w.w320) (.add (.times 3 w.w401) (.times 5 w.w410))))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.mul (.add (.add w.w140 w.w230) (.add w.w320 w.w410)) (.pow d.2.1 5))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 3 w.w032) (.times 12 w.w041)) (.add (.times 2 w.w122) (.add (.neg (.times 6 w.w131)) (.times 4 w.w140)))) (.add (.add w.w212 (.add (.neg (.times 4 w.w221)) (.times 3 w.w230))) (.add (.neg (.times 2 w.w311)) (.add (.times 2 w.w320) w.w410)))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.mul (.add (.add (.add (.times 6 w.w032) (.times 36 w.w041)) (.add (.times 4 w.w122) (.add (.neg (.times 18 w.w131)) (.times 16 w.w140)))) (.add (.add (.times 2 w.w212) (.add (.neg (.times 12 w.w221)) (.times 12 w.w230))) (.add (.neg (.times 6 w.w311)) (.add (.times 8 w.w320) (.times 4 w.w410))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 3 w.w032) (.times 36 w.w041)) (.add (.times 2 w.w122) (.add (.neg (.times 18 w.w131)) (.times 24 w.w140)))) (.add (.add w.w212 (.add (.neg (.times 12 w.w221)) (.times 18 w.w230))) (.add (.neg (.times 6 w.w311)) (.add (.times 12 w.w320) (.times 6 w.w410))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.add (.times 12 w.w041) (.neg (.times 6 w.w131))) (.add (.times 16 w.w140) (.neg (.times 4 w.w221)))) (.add (.add (.times 12 w.w230) (.neg (.times 2 w.w311))) (.add (.times 8 w.w320) (.times 4 w.w410)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.add (.times 4 w.w140) (.times 3 w.w230)) (.add (.times 2 w.w320) w.w410)) (.pow d.1 1)) (.pow d.2.1 4)),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 3 w.w032) (.times 18 w.w041)) (.add w.w122 (.neg (.times 6 w.w131)))) (.add (.add (.times 6 w.w140) (.neg (.times 2 w.w221))) (.add (.times 3 w.w230) w.w320))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 3 w.w032) (.times 36 w.w041)) (.add w.w122 (.neg (.times 12 w.w131)))) (.add (.add (.times 18 w.w140) (.neg (.times 4 w.w221))) (.add (.times 9 w.w230) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 18 w.w041) (.add (.neg (.times 6 w.w131)) (.times 18 w.w140))) (.add (.neg (.times 2 w.w221)) (.add (.times 9 w.w230) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 6 w.w140) (.add (.times 3 w.w230) w.w320)) (.pow d.1 2)) (.pow d.2.1 3)),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add w.w032 (.times 12 w.w041)) (.add (.neg (.times 2 w.w131)) (.add (.times 4 w.w140) w.w230))) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 12 w.w041) (.neg (.times 2 w.w131))) (.add (.times 8 w.w140) (.times 2 w.w230))) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 4 w.w140) w.w230) (.pow d.1 3)) (.pow d.2.1 2)),
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.times 3 w.w041) w.w140) (.pow d.1 4)) (.pow d.2.2 1)),
    (.mul (.mul w.w140 (.pow d.1 4)) (.pow d.2.1 1)),
    .zero,
    .zero,
    .zero,
    .zero⟩,
   ⟨.zero,
    .zero,
    .zero,
    .zero,
    .zero,
    .zero⟩⟩

end RefinedBMV.Phase7H
