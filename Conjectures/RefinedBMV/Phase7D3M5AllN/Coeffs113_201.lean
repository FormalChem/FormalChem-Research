import RadixCore

namespace RefinedBMV.Phase7H

def grid113_201 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add w.w032 (.add (.times 3 w.w041) w.w122)) (.add (.neg (.times 2 w.w131)) (.add w.w140 w.w212))) (.add (.add (.neg (.times 2 w.w221)) (.add w.w230 w.w302)) (.add (.add (.neg (.times 2 w.w311)) w.w320) (.add (.times 3 w.w401) w.w410)))) (.pow d.2.2 5)),
    (.mul (.mul (.add (.add (.add (.times 2 w.w032) (.add (.times 3 w.w041) (.times 3 w.w122))) (.add (.neg (.times 4 w.w131)) (.add w.w140 (.times 4 w.w212)))) (.add (.add (.neg (.times 6 w.w221)) (.add (.times 2 w.w230) (.times 5 w.w302))) (.add (.add (.neg (.times 8 w.w311)) (.times 3 w.w320)) (.add (.times 15 w.w401) (.times 4 w.w410))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.add (.add (.add w.w032 (.times 3 w.w122)) (.add (.neg (.times 2 w.w131)) (.add (.times 6 w.w212) (.neg (.times 6 w.w221))))) (.add (.add w.w230 (.add (.times 10 w.w302) (.neg (.times 12 w.w311)))) (.add (.times 3 w.w320) (.add (.times 30 w.w401) (.times 6 w.w410))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.add (.add (.add w.w122 (.times 4 w.w212)) (.add (.neg (.times 2 w.w221)) (.times 10 w.w302))) (.add (.add (.neg (.times 8 w.w311)) w.w320) (.add (.times 30 w.w401) (.times 4 w.w410)))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.add (.add w.w212 (.times 5 w.w302)) (.add (.neg (.times 2 w.w311)) (.add (.times 15 w.w401) w.w410))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.mul (.add w.w302 (.times 3 w.w401)) (.pow d.2.1 5))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 2 w.w032) (.times 3 w.w041)) (.add (.times 2 w.w122) (.neg (.times 2 w.w131)))) (.add (.add (.times 2 w.w212) (.neg (.times 2 w.w221))) (.add (.times 2 w.w302) (.add (.neg (.times 2 w.w311)) (.times 3 w.w401))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.mul (.add (.add (.add (.times 2 w.w032) (.times 4 w.w122)) (.add (.neg (.times 2 w.w131)) (.times 6 w.w212))) (.add (.add (.neg (.times 4 w.w221)) (.times 8 w.w302)) (.add (.neg (.times 6 w.w311)) (.times 12 w.w401)))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.times 2 w.w122) (.add (.times 6 w.w212) (.neg (.times 2 w.w221)))) (.add (.times 12 w.w302) (.add (.neg (.times 6 w.w311)) (.times 18 w.w401)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 2 w.w212) (.times 8 w.w302)) (.add (.neg (.times 2 w.w311)) (.times 12 w.w401))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 2 w.w302) (.times 3 w.w401)) (.pow d.1 1)) (.pow d.2.1 4)),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add w.w032 w.w122) (.add w.w212 w.w302)) (.pow d.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add w.w122 (.add (.times 2 w.w212) (.times 3 w.w302))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add w.w212 (.times 3 w.w302)) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)),
    (.mul (.mul w.w302 (.pow d.1 2)) (.pow d.2.1 3)),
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
    .zero⟩,
   ⟨.zero,
    .zero,
    .zero,
    .zero,
    .zero,
    .zero⟩⟩

end RefinedBMV.Phase7H
