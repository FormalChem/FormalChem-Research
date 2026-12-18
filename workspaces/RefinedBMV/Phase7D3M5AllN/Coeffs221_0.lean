import RadixCore

namespace RefinedBMV.Phase7H

def grid221_0 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add (.times 3 w.w014) (.add (.times 2 w.w023) w.w032)) (.add (.add (.times 3 w.w104) (.neg (.times 4 w.w113))) (.add (.neg w.w122) (.times 2 w.w131)))) (.add (.add (.times 2 w.w203) (.add (.neg w.w212) (.neg (.times 4 w.w221)))) (.add (.add (.times 3 w.w230) w.w302) (.add (.times 2 w.w311) (.times 3 w.w320))))) (.pow d.2.2 5)),
    (.add (.mul (.mul (.add (.add (.add (.times 3 w.w014) (.add (.times 4 w.w023) (.times 3 w.w032))) (.add (.add (.times 3 w.w104) (.neg (.times 8 w.w113))) (.add (.neg (.times 3 w.w122)) (.times 8 w.w131)))) (.add (.add (.times 4 w.w203) (.add (.neg (.times 3 w.w212)) (.neg (.times 16 w.w221)))) (.add (.add (.times 15 w.w230) (.times 3 w.w302)) (.add (.times 8 w.w311) (.times 15 w.w320))))) (.pow d.2.1 1)) (.pow d.2.2 4)) (.mul (.mul (.add (.add (.add (.times 3 w.w104) (.neg (.times 4 w.w113))) (.add (.neg w.w122) (.add (.times 2 w.w131) (.times 4 w.w203)))) (.add (.add (.neg (.times 2 w.w212)) (.add (.neg (.times 8 w.w221)) (.times 6 w.w230))) (.add (.times 3 w.w302) (.add (.times 6 w.w311) (.times 9 w.w320))))) (.pow d.1 1)) (.pow d.2.2 4))),
    (.add (.mul (.mul (.add (.add (.add (.times 2 w.w023) (.add (.times 3 w.w032) (.neg (.times 4 w.w113)))) (.add (.neg (.times 3 w.w122)) (.add (.times 12 w.w131) (.times 2 w.w203)))) (.add (.add (.neg (.times 3 w.w212)) (.add (.neg (.times 24 w.w221)) (.times 30 w.w230))) (.add (.times 3 w.w302) (.add (.times 12 w.w311) (.times 30 w.w320))))) (.pow d.2.1 2)) (.pow d.2.2 3)) (.add (.mul (.mul (.mul (.add (.add (.add (.neg (.times 4 w.w113)) (.neg (.times 2 w.w122))) (.add (.times 6 w.w131) (.add (.times 4 w.w203) (.neg (.times 4 w.w212))))) (.add (.add (.neg (.times 24 w.w221)) (.times 24 w.w230)) (.add (.times 6 w.w302) (.add (.times 18 w.w311) (.times 36 w.w320))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)) (.mul (.mul (.add (.add (.times 2 w.w203) (.add (.neg w.w212) (.neg (.times 4 w.w221)))) (.add (.add (.times 3 w.w230) (.times 3 w.w302)) (.add (.times 6 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)))),
    (.add (.add (.mul (.mul (.add (.add (.add w.w032 (.neg w.w122)) (.add (.times 8 w.w131) (.neg w.w212))) (.add (.add (.neg (.times 16 w.w221)) (.times 30 w.w230)) (.add w.w302 (.add (.times 8 w.w311) (.times 30 w.w320))))) (.pow d.2.1 3)) (.pow d.2.2 2)) (.mul (.mul (.mul (.add (.add (.add (.neg w.w122) (.times 6 w.w131)) (.add (.neg (.times 2 w.w212)) (.neg (.times 24 w.w221)))) (.add (.add (.times 36 w.w230) (.times 3 w.w302)) (.add (.times 18 w.w311) (.times 54 w.w320)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2))) (.add (.mul (.mul (.mul (.add (.add (.neg w.w212) (.add (.neg (.times 8 w.w221)) (.times 9 w.w230))) (.add (.times 3 w.w302) (.add (.times 12 w.w311) (.times 27 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)) (.mul (.mul (.add w.w302 (.add (.times 2 w.w311) (.times 3 w.w320))) (.pow d.1 3)) (.pow d.2.2 2)))),
    (.add (.add (.mul (.mul (.add (.add (.times 2 w.w131) (.neg (.times 4 w.w221))) (.add (.times 15 w.w230) (.add (.times 2 w.w311) (.times 15 w.w320)))) (.pow d.2.1 4)) (.pow d.2.2 1)) (.mul (.mul (.mul (.add (.add (.times 2 w.w131) (.neg (.times 8 w.w221))) (.add (.times 24 w.w230) (.add (.times 6 w.w311) (.times 36 w.w320)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1))) (.add (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w221)) (.times 9 w.w230)) (.add (.times 6 w.w311) (.times 27 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)) (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 6 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)))),
    (.add (.add (.mul (.add (.times 3 w.w230) (.times 3 w.w320)) (.pow d.2.1 5)) (.mul (.mul (.add (.times 6 w.w230) (.times 9 w.w320)) (.pow d.1 1)) (.pow d.2.1 4))) (.add (.mul (.mul (.add (.times 3 w.w230) (.times 9 w.w320)) (.pow d.1 2)) (.pow d.2.1 3)) (.mul (.mul (.times 3 w.w320) (.pow d.1 3)) (.pow d.2.1 2))))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 3 w.w104) (.neg (.times 4 w.w113))) (.add (.neg w.w122) (.add (.times 2 w.w131) (.times 4 w.w203)))) (.add (.add (.neg (.times 2 w.w212)) (.add (.neg (.times 8 w.w221)) (.times 6 w.w230))) (.add (.times 3 w.w302) (.add (.times 6 w.w311) (.times 9 w.w320))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.add (.mul (.mul (.mul (.add (.add (.add (.neg (.times 4 w.w113)) (.neg (.times 2 w.w122))) (.add (.times 6 w.w131) (.add (.times 4 w.w203) (.neg (.times 4 w.w212))))) (.add (.add (.neg (.times 24 w.w221)) (.times 24 w.w230)) (.add (.times 6 w.w302) (.add (.times 18 w.w311) (.times 36 w.w320))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)) (.times 2 (.mul (.mul (.add (.add (.times 2 w.w203) (.add (.neg w.w212) (.neg (.times 4 w.w221)))) (.add (.add (.times 3 w.w230) (.times 3 w.w302)) (.add (.times 6 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)))),
    (.add (.mul (.mul (.mul (.add (.add (.add (.neg w.w122) (.times 6 w.w131)) (.add (.neg (.times 2 w.w212)) (.neg (.times 24 w.w221)))) (.add (.add (.times 36 w.w230) (.times 3 w.w302)) (.add (.times 18 w.w311) (.times 54 w.w320)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)) (.add (.times 2 (.mul (.mul (.mul (.add (.add (.neg w.w212) (.add (.neg (.times 8 w.w221)) (.times 9 w.w230))) (.add (.times 3 w.w302) (.add (.times 12 w.w311) (.times 27 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2))) (.times 3 (.mul (.mul (.add w.w302 (.add (.times 2 w.w311) (.times 3 w.w320))) (.pow d.1 3)) (.pow d.2.2 2))))),
    (.add (.mul (.mul (.mul (.add (.add (.times 2 w.w131) (.neg (.times 8 w.w221))) (.add (.times 24 w.w230) (.add (.times 6 w.w311) (.times 36 w.w320)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)) (.add (.times 2 (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w221)) (.times 9 w.w230)) (.add (.times 6 w.w311) (.times 27 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1))) (.times 3 (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 6 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1))))),
    (.add (.mul (.mul (.add (.times 6 w.w230) (.times 9 w.w320)) (.pow d.1 1)) (.pow d.2.1 4)) (.add (.times 2 (.mul (.mul (.add (.times 3 w.w230) (.times 9 w.w320)) (.pow d.1 2)) (.pow d.2.1 3))) (.times 3 (.mul (.mul (.times 3 w.w320) (.pow d.1 3)) (.pow d.2.1 2))))),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.times 2 w.w203) (.add (.neg w.w212) (.neg (.times 4 w.w221)))) (.add (.add (.times 3 w.w230) (.times 3 w.w302)) (.add (.times 6 w.w311) (.times 9 w.w320)))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.add (.mul (.mul (.mul (.add (.add (.neg w.w212) (.add (.neg (.times 8 w.w221)) (.times 9 w.w230))) (.add (.times 3 w.w302) (.add (.times 12 w.w311) (.times 27 w.w320)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)) (.times 3 (.mul (.mul (.add w.w302 (.add (.times 2 w.w311) (.times 3 w.w320))) (.pow d.1 3)) (.pow d.2.2 2)))),
    (.add (.mul (.mul (.mul (.add (.add (.neg (.times 4 w.w221)) (.times 9 w.w230)) (.add (.times 6 w.w311) (.times 27 w.w320))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)) (.times 3 (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 6 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)))),
    (.add (.mul (.mul (.add (.times 3 w.w230) (.times 9 w.w320)) (.pow d.1 2)) (.pow d.2.1 3)) (.times 3 (.mul (.mul (.times 3 w.w320) (.pow d.1 3)) (.pow d.2.1 2)))),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add w.w302 (.add (.times 2 w.w311) (.times 3 w.w320))) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.times 2 w.w311) (.times 6 w.w320)) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul (.times 3 w.w320) (.pow d.1 3)) (.pow d.2.1 2)),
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
