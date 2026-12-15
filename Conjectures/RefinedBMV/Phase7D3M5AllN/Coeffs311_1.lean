import RadixCore

namespace RefinedBMV.Phase7H

def grid311_1 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add w.w014 (.add w.w023 w.w032)) (.add w.w041 (.add (.times 3 w.w104) (.neg (.times 2 w.w113))))) (.add (.add (.neg (.times 2 w.w122)) (.add (.neg (.times 2 w.w131)) (.times 3 w.w140))) (.add (.add w.w203 w.w212) (.add w.w221 w.w230)))) (.pow d.2.2 5)),
    (.add (.mul (.mul (.add (.add (.add w.w014 (.add (.times 2 w.w023) (.times 3 w.w032))) (.add (.times 4 w.w041) (.add (.times 3 w.w104) (.neg (.times 4 w.w113))))) (.add (.add (.neg (.times 6 w.w122)) (.add (.neg (.times 8 w.w131)) (.times 15 w.w140))) (.add (.add (.times 2 w.w203) (.times 3 w.w212)) (.add (.times 4 w.w221) (.times 5 w.w230))))) (.pow d.2.1 1)) (.pow d.2.2 4)) (.mul (.mul (.add (.add (.add (.times 3 w.w104) (.neg (.times 2 w.w113))) (.add (.neg (.times 2 w.w122)) (.neg (.times 2 w.w131)))) (.add (.add (.times 3 w.w140) (.times 2 w.w203)) (.add (.times 2 w.w212) (.add (.times 2 w.w221) (.times 2 w.w230))))) (.pow d.1 1)) (.pow d.2.2 4))),
    (.add (.mul (.mul (.add (.add (.add w.w023 (.times 3 w.w032)) (.add (.times 6 w.w041) (.add (.neg (.times 2 w.w113)) (.neg (.times 6 w.w122))))) (.add (.add (.neg (.times 12 w.w131)) (.add (.times 30 w.w140) w.w203)) (.add (.times 3 w.w212) (.add (.times 6 w.w221) (.times 10 w.w230))))) (.pow d.2.1 2)) (.pow d.2.2 3)) (.add (.mul (.mul (.mul (.add (.add (.add (.neg (.times 2 w.w113)) (.neg (.times 4 w.w122))) (.add (.neg (.times 6 w.w131)) (.times 12 w.w140))) (.add (.add (.times 2 w.w203) (.times 4 w.w212)) (.add (.times 6 w.w221) (.times 8 w.w230)))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)) (.mul (.mul (.add (.add w.w203 w.w212) (.add w.w221 w.w230)) (.pow d.1 2)) (.pow d.2.2 3)))),
    (.add (.mul (.mul (.add (.add (.add w.w032 (.times 4 w.w041)) (.add (.neg (.times 2 w.w122)) (.neg (.times 8 w.w131)))) (.add (.add (.times 30 w.w140) w.w212) (.add (.times 4 w.w221) (.times 10 w.w230)))) (.pow d.2.1 3)) (.pow d.2.2 2)) (.add (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w122)) (.add (.neg (.times 6 w.w131)) (.times 18 w.w140))) (.add (.times 2 w.w212) (.add (.times 6 w.w221) (.times 12 w.w230)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)) (.mul (.mul (.mul (.add w.w212 (.add (.times 2 w.w221) (.times 3 w.w230))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)))),
    (.add (.mul (.mul (.add (.add w.w041 (.neg (.times 2 w.w131))) (.add (.times 15 w.w140) (.add w.w221 (.times 5 w.w230)))) (.pow d.2.1 4)) (.pow d.2.2 1)) (.add (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w131)) (.times 12 w.w140)) (.add (.times 2 w.w221) (.times 8 w.w230))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)) (.mul (.mul (.mul (.add w.w221 (.times 3 w.w230)) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)))),
    (.add (.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5)) (.add (.mul (.mul (.add (.times 3 w.w140) (.times 2 w.w230)) (.pow d.1 1)) (.pow d.2.1 4)) (.mul (.mul w.w230 (.pow d.1 2)) (.pow d.2.1 3))))⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w014 (.add (.times 2 w.w023) (.times 3 w.w032))) (.add (.times 4 w.w041) (.add (.times 3 w.w104) (.neg (.times 4 w.w113))))) (.add (.add (.neg (.times 6 w.w122)) (.add (.neg (.times 8 w.w131)) (.times 15 w.w140))) (.add (.add (.times 2 w.w203) (.times 3 w.w212)) (.add (.times 4 w.w221) (.times 5 w.w230))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.add (.times 2 (.mul (.mul (.add (.add (.add w.w023 (.times 3 w.w032)) (.add (.times 6 w.w041) (.add (.neg (.times 2 w.w113)) (.neg (.times 6 w.w122))))) (.add (.add (.neg (.times 12 w.w131)) (.add (.times 30 w.w140) w.w203)) (.add (.times 3 w.w212) (.add (.times 6 w.w221) (.times 10 w.w230))))) (.pow d.2.1 2)) (.pow d.2.2 3))) (.mul (.mul (.mul (.add (.add (.add (.neg (.times 2 w.w113)) (.neg (.times 4 w.w122))) (.add (.neg (.times 6 w.w131)) (.times 12 w.w140))) (.add (.add (.times 2 w.w203) (.times 4 w.w212)) (.add (.times 6 w.w221) (.times 8 w.w230)))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3))),
    (.add (.times 3 (.mul (.mul (.add (.add (.add w.w032 (.times 4 w.w041)) (.add (.neg (.times 2 w.w122)) (.neg (.times 8 w.w131)))) (.add (.add (.times 30 w.w140) w.w212) (.add (.times 4 w.w221) (.times 10 w.w230)))) (.pow d.2.1 3)) (.pow d.2.2 2))) (.add (.times 2 (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w122)) (.add (.neg (.times 6 w.w131)) (.times 18 w.w140))) (.add (.times 2 w.w212) (.add (.times 6 w.w221) (.times 12 w.w230)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2))) (.mul (.mul (.mul (.add w.w212 (.add (.times 2 w.w221) (.times 3 w.w230))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)))),
    (.add (.times 4 (.mul (.mul (.add (.add w.w041 (.neg (.times 2 w.w131))) (.add (.times 15 w.w140) (.add w.w221 (.times 5 w.w230)))) (.pow d.2.1 4)) (.pow d.2.2 1))) (.add (.times 3 (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w131)) (.times 12 w.w140)) (.add (.times 2 w.w221) (.times 8 w.w230))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1))) (.times 2 (.mul (.mul (.mul (.add w.w221 (.times 3 w.w230)) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1))))),
    (.add (.times 5 (.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5))) (.add (.times 4 (.mul (.mul (.add (.times 3 w.w140) (.times 2 w.w230)) (.pow d.1 1)) (.pow d.2.1 4))) (.times 3 (.mul (.mul w.w230 (.pow d.1 2)) (.pow d.2.1 3))))),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w023 (.times 3 w.w032)) (.add (.times 6 w.w041) (.add (.neg (.times 2 w.w113)) (.neg (.times 6 w.w122))))) (.add (.add (.neg (.times 12 w.w131)) (.add (.times 30 w.w140) w.w203)) (.add (.times 3 w.w212) (.add (.times 6 w.w221) (.times 10 w.w230))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.add (.times 3 (.mul (.mul (.add (.add (.add w.w032 (.times 4 w.w041)) (.add (.neg (.times 2 w.w122)) (.neg (.times 8 w.w131)))) (.add (.add (.times 30 w.w140) w.w212) (.add (.times 4 w.w221) (.times 10 w.w230)))) (.pow d.2.1 3)) (.pow d.2.2 2))) (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w122)) (.add (.neg (.times 6 w.w131)) (.times 18 w.w140))) (.add (.times 2 w.w212) (.add (.times 6 w.w221) (.times 12 w.w230)))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2))),
    (.add (.times 6 (.mul (.mul (.add (.add w.w041 (.neg (.times 2 w.w131))) (.add (.times 15 w.w140) (.add w.w221 (.times 5 w.w230)))) (.pow d.2.1 4)) (.pow d.2.2 1))) (.add (.times 3 (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w131)) (.times 12 w.w140)) (.add (.times 2 w.w221) (.times 8 w.w230))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1))) (.mul (.mul (.mul (.add w.w221 (.times 3 w.w230)) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)))),
    (.add (.times 10 (.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5))) (.add (.times 6 (.mul (.mul (.add (.times 3 w.w140) (.times 2 w.w230)) (.pow d.1 1)) (.pow d.2.1 4))) (.times 3 (.mul (.mul w.w230 (.pow d.1 2)) (.pow d.2.1 3))))),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w032 (.times 4 w.w041)) (.add (.neg (.times 2 w.w122)) (.neg (.times 8 w.w131)))) (.add (.add (.times 30 w.w140) w.w212) (.add (.times 4 w.w221) (.times 10 w.w230)))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.add (.times 4 (.mul (.mul (.add (.add w.w041 (.neg (.times 2 w.w131))) (.add (.times 15 w.w140) (.add w.w221 (.times 5 w.w230)))) (.pow d.2.1 4)) (.pow d.2.2 1))) (.mul (.mul (.mul (.add (.add (.neg (.times 2 w.w131)) (.times 12 w.w140)) (.add (.times 2 w.w221) (.times 8 w.w230))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1))),
    (.add (.times 10 (.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5))) (.add (.times 4 (.mul (.mul (.add (.times 3 w.w140) (.times 2 w.w230)) (.pow d.1 1)) (.pow d.2.1 4))) (.mul (.mul w.w230 (.pow d.1 2)) (.pow d.2.1 3)))),
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add w.w041 (.neg (.times 2 w.w131))) (.add (.times 15 w.w140) (.add w.w221 (.times 5 w.w230)))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.add (.times 5 (.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5))) (.mul (.mul (.add (.times 3 w.w140) (.times 2 w.w230)) (.pow d.1 1)) (.pow d.2.1 4))),
    .zero,
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.add (.times 3 w.w140) w.w230) (.pow d.2.1 5)),
    .zero,
    .zero,
    .zero,
    .zero,
    .zero⟩⟩

end RefinedBMV.Phase7H
