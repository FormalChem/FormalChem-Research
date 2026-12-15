import RadixCore

namespace RefinedBMV.Phase7H

def grid221_201 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add (.times 3 w.w014) (.add (.times 2 w.w023) w.w032)) (.add (.add (.times 3 w.w104) (.neg (.times 4 w.w113))) (.add (.neg w.w122) (.times 2 w.w131)))) (.add (.add (.times 2 w.w203) (.add (.neg w.w212) (.neg (.times 4 w.w221)))) (.add (.add (.times 3 w.w230) w.w302) (.add (.times 2 w.w311) (.times 3 w.w320))))) (.pow d.2.2 5)),
    (.mul (.mul (.add (.add (.add (.times 12 w.w014) (.add (.times 6 w.w023) (.times 2 w.w032))) (.add (.add (.times 15 w.w104) (.neg (.times 16 w.w113))) (.add (.neg (.times 3 w.w122)) (.times 4 w.w131)))) (.add (.add (.times 10 w.w203) (.add (.neg (.times 4 w.w212)) (.neg (.times 12 w.w221)))) (.add (.add (.times 6 w.w230) (.times 5 w.w302)) (.add (.times 8 w.w311) (.times 9 w.w320))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.add (.add (.add (.times 18 w.w014) (.add (.times 6 w.w023) w.w032)) (.add (.add (.times 30 w.w104) (.neg (.times 24 w.w113))) (.add (.neg (.times 3 w.w122)) (.times 2 w.w131)))) (.add (.add (.times 20 w.w203) (.add (.neg (.times 6 w.w212)) (.neg (.times 12 w.w221)))) (.add (.add (.times 3 w.w230) (.times 10 w.w302)) (.add (.times 12 w.w311) (.times 9 w.w320))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.add (.add (.add (.times 12 w.w014) (.times 2 w.w023)) (.add (.times 30 w.w104) (.add (.neg (.times 16 w.w113)) (.neg w.w122)))) (.add (.add (.times 20 w.w203) (.add (.neg (.times 4 w.w212)) (.neg (.times 4 w.w221)))) (.add (.times 10 w.w302) (.add (.times 8 w.w311) (.times 3 w.w320))))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.add (.add (.times 3 w.w014) (.add (.times 15 w.w104) (.neg (.times 4 w.w113)))) (.add (.add (.times 10 w.w203) (.neg w.w212)) (.add (.times 5 w.w302) (.times 2 w.w311)))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.mul (.add (.times 3 w.w104) (.add (.times 2 w.w203) w.w302)) (.pow d.2.1 5))⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 12 w.w014) (.add (.times 6 w.w023) (.times 2 w.w032))) (.add (.times 12 w.w104) (.add (.neg (.times 12 w.w113)) (.neg (.times 2 w.w122))))) (.add (.add (.times 2 w.w131) (.add (.times 6 w.w203) (.neg (.times 2 w.w212)))) (.add (.neg (.times 4 w.w221)) (.add (.times 2 w.w302) (.times 2 w.w311))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.mul (.add (.add (.add (.times 36 w.w014) (.add (.times 12 w.w023) (.times 2 w.w032))) (.add (.times 48 w.w104) (.add (.neg (.times 36 w.w113)) (.neg (.times 4 w.w122))))) (.add (.add (.times 2 w.w131) (.add (.times 24 w.w203) (.neg (.times 6 w.w212)))) (.add (.neg (.times 8 w.w221)) (.add (.times 8 w.w302) (.times 6 w.w311))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 36 w.w014) (.times 6 w.w023)) (.add (.times 72 w.w104) (.add (.neg (.times 36 w.w113)) (.neg (.times 2 w.w122))))) (.add (.add (.times 36 w.w203) (.neg (.times 6 w.w212))) (.add (.neg (.times 4 w.w221)) (.add (.times 12 w.w302) (.times 6 w.w311))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 12 w.w014) (.add (.times 48 w.w104) (.neg (.times 12 w.w113)))) (.add (.add (.times 24 w.w203) (.neg (.times 2 w.w212))) (.add (.times 8 w.w302) (.times 2 w.w311)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 12 w.w104) (.add (.times 6 w.w203) (.times 2 w.w302))) (.pow d.1 1)) (.pow d.2.1 4)),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add (.times 18 w.w014) (.times 6 w.w023)) (.add w.w032 (.times 18 w.w104))) (.add (.add (.neg (.times 12 w.w113)) (.neg w.w122)) (.add (.times 6 w.w203) (.add (.neg w.w212) w.w302)))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 36 w.w014) (.times 6 w.w023)) (.add (.times 54 w.w104) (.neg (.times 24 w.w113)))) (.add (.add (.neg w.w122) (.times 18 w.w203)) (.add (.neg (.times 2 w.w212)) (.times 3 w.w302)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 18 w.w014) (.add (.times 54 w.w104) (.neg (.times 12 w.w113)))) (.add (.times 18 w.w203) (.add (.neg w.w212) (.times 3 w.w302)))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 18 w.w104) (.add (.times 6 w.w203) w.w302)) (.pow d.1 2)) (.pow d.2.1 3)),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.times 12 w.w014) (.times 2 w.w023)) (.add (.times 12 w.w104) (.add (.neg (.times 4 w.w113)) (.times 2 w.w203)))) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 12 w.w014) (.times 24 w.w104)) (.add (.neg (.times 4 w.w113)) (.times 4 w.w203))) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.times 12 w.w104) (.times 2 w.w203)) (.pow d.1 3)) (.pow d.2.1 2)),
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.times 3 w.w014) (.times 3 w.w104)) (.pow d.1 4)) (.pow d.2.2 1)),
    (.mul (.mul (.times 3 w.w104) (.pow d.1 4)) (.pow d.2.1 1)),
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
