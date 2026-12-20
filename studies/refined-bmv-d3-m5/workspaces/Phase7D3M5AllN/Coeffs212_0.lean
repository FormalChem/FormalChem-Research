import RadixCore

namespace RefinedBMV.Phase7H

def grid212_0 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add w.w023 (.add (.times 2 w.w032) (.times 3 w.w041))) (.add (.add (.times 2 w.w113) (.neg w.w122)) (.add (.neg (.times 4 w.w131)) (.times 3 w.w140)))) (.add (.add (.times 3 w.w203) (.add (.neg (.times 4 w.w212)) (.neg w.w221))) (.add (.add (.times 2 w.w230) (.times 3 w.w302)) (.add (.times 2 w.w311) w.w320)))) (.pow d.2.2 5)),
    (.add (.mul (.mul (.add (.add (.add (.times 2 w.w023) (.add (.times 6 w.w032) (.times 12 w.w041))) (.add (.add (.times 4 w.w113) (.neg (.times 3 w.w122))) (.add (.neg (.times 16 w.w131)) (.times 15 w.w140)))) (.add (.add (.times 6 w.w203) (.add (.neg (.times 12 w.w212)) (.neg (.times 4 w.w221)))) (.add (.add (.times 10 w.w230) (.times 9 w.w302)) (.add (.times 8 w.w311) (.times 5 w.w320))))) (.pow d.2.1 1)) (.pow d.2.2 4)) (.mul (.mul (.add (.add (.add (.times 2 w.w113) (.neg w.w122)) (.add (.neg (.times 4 w.w131)) (.add (.times 3 w.w140) (.times 6 w.w203)))) (.add (.add (.neg (.times 8 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 4 w.w230))) (.add (.times 9 w.w302) (.add (.times 6 w.w311) (.times 3 w.w320))))) (.pow d.1 1)) (.pow d.2.2 4))),
    (.add (.mul (.mul (.add (.add (.add w.w023 (.add (.times 6 w.w032) (.times 18 w.w041))) (.add (.add (.times 2 w.w113) (.neg (.times 3 w.w122))) (.add (.neg (.times 24 w.w131)) (.times 30 w.w140)))) (.add (.add (.times 3 w.w203) (.add (.neg (.times 12 w.w212)) (.neg (.times 6 w.w221)))) (.add (.add (.times 20 w.w230) (.times 9 w.w302)) (.add (.times 12 w.w311) (.times 10 w.w320))))) (.pow d.2.1 2)) (.pow d.2.2 3)) (.add (.mul (.mul (.mul (.add (.add (.add (.times 2 w.w113) (.neg (.times 2 w.w122))) (.add (.neg (.times 12 w.w131)) (.add (.times 12 w.w140) (.times 6 w.w203)))) (.add (.add (.neg (.times 16 w.w212)) (.add (.neg (.times 6 w.w221)) (.times 16 w.w230))) (.add (.times 18 w.w302) (.add (.times 18 w.w311) (.times 12 w.w320))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)) (.mul (.mul (.add (.add (.times 3 w.w203) (.add (.neg (.times 4 w.w212)) (.neg w.w221))) (.add (.add (.times 2 w.w230) (.times 9 w.w302)) (.add (.times 6 w.w311) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)))),
    (.add (.add (.mul (.mul (.add (.add (.add (.times 2 w.w032) (.times 12 w.w041)) (.add (.neg w.w122) (.add (.neg (.times 16 w.w131)) (.times 30 w.w140)))) (.add (.add (.neg (.times 4 w.w212)) (.add (.neg (.times 4 w.w221)) (.times 20 w.w230))) (.add (.times 3 w.w302) (.add (.times 8 w.w311) (.times 10 w.w320))))) (.pow d.2.1 3)) (.pow d.2.2 2)) (.mul (.mul (.mul (.add (.add (.add (.neg w.w122) (.neg (.times 12 w.w131))) (.add (.times 18 w.w140) (.neg (.times 8 w.w212)))) (.add (.add (.neg (.times 6 w.w221)) (.times 24 w.w230)) (.add (.times 9 w.w302) (.add (.times 18 w.w311) (.times 18 w.w320))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2))) (.add (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 6 w.w230))) (.add (.times 9 w.w302) (.add (.times 12 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)) (.mul (.mul (.add (.times 3 w.w302) (.add (.times 2 w.w311) w.w320)) (.pow d.1 3)) (.pow d.2.2 2)))),
    (.add (.add (.mul (.mul (.add (.add (.times 3 w.w041) (.add (.neg (.times 4 w.w131)) (.times 15 w.w140))) (.add (.add (.neg w.w221) (.times 10 w.w230)) (.add (.times 2 w.w311) (.times 5 w.w320)))) (.pow d.2.1 4)) (.pow d.2.2 1)) (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w131)) (.add (.times 12 w.w140) (.neg (.times 2 w.w221)))) (.add (.times 16 w.w230) (.add (.times 6 w.w311) (.times 12 w.w320)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1))) (.add (.mul (.mul (.mul (.add (.add (.neg w.w221) (.times 6 w.w230)) (.add (.times 6 w.w311) (.times 9 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)) (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 2 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)))),
    (.add (.add (.mul (.add (.times 3 w.w140) (.add (.times 2 w.w230) w.w320)) (.pow d.2.1 5)) (.mul (.mul (.add (.times 3 w.w140) (.add (.times 4 w.w230) (.times 3 w.w320))) (.pow d.1 1)) (.pow d.2.1 4))) (.add (.mul (.mul (.add (.times 2 w.w230) (.times 3 w.w320)) (.pow d.1 2)) (.pow d.2.1 3)) (.mul (.mul w.w320 (.pow d.1 3)) (.pow d.2.1 2))))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 2 w.w113) (.neg w.w122)) (.add (.neg (.times 4 w.w131)) (.add (.times 3 w.w140) (.times 6 w.w203)))) (.add (.add (.neg (.times 8 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 4 w.w230))) (.add (.times 9 w.w302) (.add (.times 6 w.w311) (.times 3 w.w320))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.add (.mul (.mul (.mul (.add (.add (.add (.times 2 w.w113) (.neg (.times 2 w.w122))) (.add (.neg (.times 12 w.w131)) (.add (.times 12 w.w140) (.times 6 w.w203)))) (.add (.add (.neg (.times 16 w.w212)) (.add (.neg (.times 6 w.w221)) (.times 16 w.w230))) (.add (.times 18 w.w302) (.add (.times 18 w.w311) (.times 12 w.w320))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)) (.times 2 (.mul (.mul (.add (.add (.times 3 w.w203) (.add (.neg (.times 4 w.w212)) (.neg w.w221))) (.add (.add (.times 2 w.w230) (.times 9 w.w302)) (.add (.times 6 w.w311) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)))),
    (.add (.mul (.mul (.mul (.add (.add (.add (.neg w.w122) (.neg (.times 12 w.w131))) (.add (.times 18 w.w140) (.neg (.times 8 w.w212)))) (.add (.add (.neg (.times 6 w.w221)) (.times 24 w.w230)) (.add (.times 9 w.w302) (.add (.times 18 w.w311) (.times 18 w.w320))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)) (.add (.times 2 (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 6 w.w230))) (.add (.times 9 w.w302) (.add (.times 12 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2))) (.times 3 (.mul (.mul (.add (.times 3 w.w302) (.add (.times 2 w.w311) w.w320)) (.pow d.1 3)) (.pow d.2.2 2))))),
    (.add (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w131)) (.add (.times 12 w.w140) (.neg (.times 2 w.w221)))) (.add (.times 16 w.w230) (.add (.times 6 w.w311) (.times 12 w.w320)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)) (.add (.times 2 (.mul (.mul (.mul (.add (.add (.neg w.w221) (.times 6 w.w230)) (.add (.times 6 w.w311) (.times 9 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1))) (.times 3 (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 2 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1))))),
    (.add (.mul (.mul (.add (.times 3 w.w140) (.add (.times 4 w.w230) (.times 3 w.w320))) (.pow d.1 1)) (.pow d.2.1 4)) (.add (.times 2 (.mul (.mul (.add (.times 2 w.w230) (.times 3 w.w320)) (.pow d.1 2)) (.pow d.2.1 3))) (.times 3 (.mul (.mul w.w320 (.pow d.1 3)) (.pow d.2.1 2))))),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.times 3 w.w203) (.add (.neg (.times 4 w.w212)) (.neg w.w221))) (.add (.add (.times 2 w.w230) (.times 9 w.w302)) (.add (.times 6 w.w311) (.times 3 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.add (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 6 w.w230))) (.add (.times 9 w.w302) (.add (.times 12 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)) (.times 3 (.mul (.mul (.add (.times 3 w.w302) (.add (.times 2 w.w311) w.w320)) (.pow d.1 3)) (.pow d.2.2 2)))),
    (.add (.mul (.mul (.mul (.add (.add (.neg w.w221) (.times 6 w.w230)) (.add (.times 6 w.w311) (.times 9 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)) (.times 3 (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 2 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)))),
    (.add (.mul (.mul (.add (.times 2 w.w230) (.times 3 w.w320)) (.pow d.1 2)) (.pow d.2.1 3)) (.times 3 (.mul (.mul w.w320 (.pow d.1 3)) (.pow d.2.1 2)))),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.times 3 w.w302) (.add (.times 2 w.w311) w.w320)) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 2 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul w.w320 (.pow d.1 3)) (.pow d.2.1 2)),
    .zero,
    .zero,
    .zero⟩,
   ⟨.zero,
    .zero,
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
