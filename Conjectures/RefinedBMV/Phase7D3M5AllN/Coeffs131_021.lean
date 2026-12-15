import RadixCore

namespace RefinedBMV.Phase7H

def grid131_021 (w : Payload) (d : Form × Form × Form) : Grid :=
  ⟨⟨(.mul (.add (.add (.add (.times 3 w.w014) (.add w.w023 w.w104)) (.add (.neg (.times 2 w.w113)) (.add w.w122 w.w203))) (.add (.add (.neg (.times 2 w.w212)) (.add w.w221 w.w302)) (.add (.add (.neg (.times 2 w.w311)) w.w320) (.add w.w401 (.times 3 w.w410))))) (.pow d.2.2 5)),
    (.mul (.mul (.add (.add (.add (.times 12 w.w014) (.add (.times 3 w.w023) (.times 5 w.w104))) (.add (.neg (.times 8 w.w113)) (.add (.times 3 w.w122) (.times 5 w.w203)))) (.add (.add (.neg (.times 8 w.w212)) (.add (.times 3 w.w221) (.times 5 w.w302))) (.add (.add (.neg (.times 8 w.w311)) (.times 3 w.w320)) (.add (.times 5 w.w401) (.times 12 w.w410))))) (.pow d.2.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.add (.add (.add (.times 18 w.w014) (.add (.times 3 w.w023) (.times 10 w.w104))) (.add (.neg (.times 12 w.w113)) (.add (.times 3 w.w122) (.times 10 w.w203)))) (.add (.add (.neg (.times 12 w.w212)) (.add (.times 3 w.w221) (.times 10 w.w302))) (.add (.add (.neg (.times 12 w.w311)) (.times 3 w.w320)) (.add (.times 10 w.w401) (.times 18 w.w410))))) (.pow d.2.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.add (.add (.add (.times 12 w.w014) (.add w.w023 (.times 10 w.w104))) (.add (.neg (.times 8 w.w113)) (.add w.w122 (.times 10 w.w203)))) (.add (.add (.neg (.times 8 w.w212)) (.add w.w221 (.times 10 w.w302))) (.add (.add (.neg (.times 8 w.w311)) w.w320) (.add (.times 10 w.w401) (.times 12 w.w410))))) (.pow d.2.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.add (.add (.add (.times 3 w.w014) (.times 5 w.w104)) (.add (.neg (.times 2 w.w113)) (.times 5 w.w203))) (.add (.add (.neg (.times 2 w.w212)) (.times 5 w.w302)) (.add (.neg (.times 2 w.w311)) (.add (.times 5 w.w401) (.times 3 w.w410))))) (.pow d.2.1 4)) (.pow d.2.2 1)),
    (.mul (.add (.add w.w104 w.w203) (.add w.w302 w.w401)) (.pow d.2.1 5))⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w104 (.neg (.times 2 w.w113))) (.add w.w122 (.add (.times 2 w.w203) (.neg (.times 4 w.w212))))) (.add (.add (.times 2 w.w221) (.add (.times 3 w.w302) (.neg (.times 6 w.w311)))) (.add (.times 3 w.w320) (.add (.times 4 w.w401) (.times 12 w.w410))))) (.pow d.1 1)) (.pow d.2.2 4)),
    (.mul (.mul (.mul (.add (.add (.add (.times 4 w.w104) (.neg (.times 6 w.w113))) (.add (.times 2 w.w122) (.add (.times 8 w.w203) (.neg (.times 12 w.w212))))) (.add (.add (.times 4 w.w221) (.add (.times 12 w.w302) (.neg (.times 18 w.w311)))) (.add (.times 6 w.w320) (.add (.times 16 w.w401) (.times 36 w.w410))))) (.pow d.1 1)) (.pow d.2.1 1)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 6 w.w104) (.neg (.times 6 w.w113))) (.add w.w122 (.add (.times 12 w.w203) (.neg (.times 12 w.w212))))) (.add (.add (.times 2 w.w221) (.add (.times 18 w.w302) (.neg (.times 18 w.w311)))) (.add (.times 3 w.w320) (.add (.times 24 w.w401) (.times 36 w.w410))))) (.pow d.1 1)) (.pow d.2.1 2)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.add (.times 4 w.w104) (.neg (.times 2 w.w113))) (.add (.times 8 w.w203) (.neg (.times 4 w.w212)))) (.add (.add (.times 12 w.w302) (.neg (.times 6 w.w311))) (.add (.times 16 w.w401) (.times 12 w.w410)))) (.pow d.1 1)) (.pow d.2.1 3)) (.pow d.2.2 1)),
    (.mul (.mul (.add (.add w.w104 (.times 2 w.w203)) (.add (.times 3 w.w302) (.times 4 w.w401))) (.pow d.1 1)) (.pow d.2.1 4)),
    .zero⟩,
   ⟨(.mul (.mul (.add (.add (.add w.w203 (.neg (.times 2 w.w212))) (.add w.w221 (.times 3 w.w302))) (.add (.add (.neg (.times 6 w.w311)) (.times 3 w.w320)) (.add (.times 6 w.w401) (.times 18 w.w410)))) (.pow d.1 2)) (.pow d.2.2 3)),
    (.mul (.mul (.mul (.add (.add (.add (.times 3 w.w203) (.neg (.times 4 w.w212))) (.add w.w221 (.times 9 w.w302))) (.add (.add (.neg (.times 12 w.w311)) (.times 3 w.w320)) (.add (.times 18 w.w401) (.times 36 w.w410)))) (.pow d.1 2)) (.pow d.2.1 1)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 3 w.w203) (.add (.neg (.times 2 w.w212)) (.times 9 w.w302))) (.add (.neg (.times 6 w.w311)) (.add (.times 18 w.w401) (.times 18 w.w410)))) (.pow d.1 2)) (.pow d.2.1 2)) (.pow d.2.2 1)),
    (.mul (.mul (.add w.w203 (.add (.times 3 w.w302) (.times 6 w.w401))) (.pow d.1 2)) (.pow d.2.1 3)),
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add (.add w.w302 (.neg (.times 2 w.w311))) (.add w.w320 (.add (.times 4 w.w401) (.times 12 w.w410)))) (.pow d.1 3)) (.pow d.2.2 2)),
    (.mul (.mul (.mul (.add (.add (.times 2 w.w302) (.neg (.times 2 w.w311))) (.add (.times 8 w.w401) (.times 12 w.w410))) (.pow d.1 3)) (.pow d.2.1 1)) (.pow d.2.2 1)),
    (.mul (.mul (.add w.w302 (.times 4 w.w401)) (.pow d.1 3)) (.pow d.2.1 2)),
    .zero,
    .zero,
    .zero⟩,
   ⟨(.mul (.mul (.add w.w401 (.times 3 w.w410)) (.pow d.1 4)) (.pow d.2.2 1)),
    (.mul (.mul w.w401 (.pow d.1 4)) (.pow d.2.1 1)),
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
