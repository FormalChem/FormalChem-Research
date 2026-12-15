import RadixCore

namespace RefinedBMV.Phase7H

def grid212_102 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add w.w023 (.add (.times 2 w.w032) (.times 3 w.w041))) (.add (.add (.times 2 w.w113) (.neg w.w122)) (.add (.neg (.times 4 w.w131)) (.times 3 w.w140)))) (.add (.add (.times 3 w.w203) (.add (.neg (.times 4 w.w212)) (.neg w.w221))) (.add (.add (.times 2 w.w230) (.times 3 w.w302)) (.add (.times 2 w.w311) w.w320)))) (.pow d.2.2 5)),
    (.mul (.mul (.add (.add (.add (.times 2 w.w023) (.add (.times 6 w.w032) (.times 12 w.w041))) (.add (.add (.times 4 w.w113) (.neg (.times 3 w.w122))) (.add (.neg (.times 16 w.w131)) (.times 15 w.w140)))) (.add (.add (.times 6 w.w203) (.add (.neg (.times 12 w.w212)) (.neg (.times 4 w.w221)))) (.add (.add (.times 10 w.w230) (.times 9 w.w302)) (.add (.times 8 w.w311) (.times 5 w.w320))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.add (.add (.add w.w023 (.add (.times 6 w.w032) (.times 18 w.w041))) (.add (.add (.times 2 w.w113) (.neg (.times 3 w.w122))) (.add (.neg (.times 24 w.w131)) (.times 30 w.w140)))) (.add (.add (.times 3 w.w203) (.add (.neg (.times 12 w.w212)) (.neg (.times 6 w.w221)))) (.add (.add (.times 20 w.w230) (.times 9 w.w302)) (.add (.times 12 w.w311) (.times 10 w.w320))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.add (.add (.add (.times 2 w.w032) (.times 12 w.w041)) (.add (.neg w.w122) (.add (.neg (.times 16 w.w131)) (.times 30 w.w140)))) (.add (.add (.neg (.times 4 w.w212)) (.add (.neg (.times 4 w.w221)) (.times 20 w.w230))) (.add (.times 3 w.w302) (.add (.times 8 w.w311) (.times 10 w.w320))))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.add (.add (.times 3 w.w041) (.add (.neg (.times 4 w.w131)) (.times 15 w.w140))) (.add (.add (.neg w.w221) (.times 10 w.w230)) (.add (.times 2 w.w311) (.times 5 w.w320)))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.mul (.add (.times 3 w.w140) (.add (.times 2 w.w230) w.w320)) (.pow d.2.1 5))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 2 w.w023) (.add (.times 6 w.w032) (.times 12 w.w041))) (.add (.times 2 w.w113) (.add (.neg (.times 2 w.w122)) (.neg (.times 12 w.w131))))) (.add (.add (.times 12 w.w140) (.add (.neg (.times 4 w.w212)) (.neg (.times 2 w.w221)))) (.add (.times 6 w.w230) (.add (.times 2 w.w311) (.times 2 w.w320))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.mul (.add (.add (.add (.times 2 w.w023) (.add (.times 12 w.w032) (.times 36 w.w041))) (.add (.times 2 w.w113) (.add (.neg (.times 4 w.w122)) (.neg (.times 36 w.w131))))) (.add (.add (.times 48 w.w140) (.add (.neg (.times 8 w.w212)) (.neg (.times 6 w.w221)))) (.add (.times 24 w.w230) (.add (.times 6 w.w311) (.times 8 w.w320))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 6 w.w032) (.times 36 w.w041)) (.add (.neg (.times 2 w.w122)) (.add (.neg (.times 36 w.w131)) (.times 72 w.w140)))) (.add (.add (.neg (.times 4 w.w212)) (.neg (.times 6 w.w221))) (.add (.times 36 w.w230) (.add (.times 6 w.w311) (.times 12 w.w320))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 12 w.w041) (.add (.neg (.times 12 w.w131)) (.times 48 w.w140))) (.add (.add (.neg (.times 2 w.w221)) (.times 24 w.w230)) (.add (.times 2 w.w311) (.times 8 w.w320)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 12 w.w140) (.add (.times 6 w.w230) (.times 2 w.w320))) (.pow d.1 1)) (.pow d.2.1 4)),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w023 (.times 6 w.w032)) (.add (.times 18 w.w041) (.neg w.w122))) (.add (.add (.neg (.times 12 w.w131)) (.times 18 w.w140)) (.add (.neg w.w221) (.add (.times 6 w.w230) w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 6 w.w032) (.times 36 w.w041)) (.add (.neg w.w122) (.neg (.times 24 w.w131)))) (.add (.add (.times 54 w.w140) (.neg (.times 2 w.w221))) (.add (.times 18 w.w230) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 18 w.w041) (.add (.neg (.times 12 w.w131)) (.times 54 w.w140))) (.add (.neg w.w221) (.add (.times 18 w.w230) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 18 w.w140) (.add (.times 6 w.w230) w.w320)) (.pow d.1 2)) (.pow d.2.1 3)),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.times 2 w.w032) (.times 12 w.w041)) (.add (.neg (.times 4 w.w131)) (.add (.times 12 w.w140) (.times 2 w.w230)))) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 12 w.w041) (.neg (.times 4 w.w131))) (.add (.times 24 w.w140) (.times 4 w.w230))) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 12 w.w140) (.times 2 w.w230)) (.pow d.1 3)) (.pow d.2.1 2)),
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.times 3 w.w041) (.times 3 w.w140)) (.pow d.1 4)) (.pow d.2.2 1)),
    (.mul (.mul (.times 3 w.w140) (.pow d.1 4)) (.pow d.2.1 1)),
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
