import BoxUpperPBetaGroupsCheck0
import BoxUpperPBetaGroupsCheck1
import BoxUpperPBetaGroupsCheck2
import BoxUpperPBetaGroupsCheck3
import BoxUpperPBetaGroupsCheck4
import BoxUpperPBetaGroupsCheck5
import BoxUpperPBetaGroupsCheck6
import BoxUpperPBetaGroupsCheck7
import BoxUpperPBetaGroupsCheck8
import BoxUpperPBetaGroupsCheck9
import BoxUpperPBetaGroupsCheck10
import BoxUpperPBetaGroupsCheck11
import BoxUpperPBetaGroupsCheck12

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem BoxUpperPBetaGroups_at (i : Fin 104) : boxUpperBetaGroup BoxLeading18PSource.terms i.val=BoxUpperPBetaGroups[i.val]?.getD [] := by
  have hi := i.isLt
  by_cases hh0 : i.val<8
  · have E : 0+(i.val-0)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part0 (⟨i.val-0,by omega⟩ : Fin 8)
  by_cases hh8 : i.val<16
  · have E : 8+(i.val-8)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part8 (⟨i.val-8,by omega⟩ : Fin 8)
  by_cases hh16 : i.val<24
  · have E : 16+(i.val-16)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part16 (⟨i.val-16,by omega⟩ : Fin 8)
  by_cases hh24 : i.val<32
  · have E : 24+(i.val-24)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part24 (⟨i.val-24,by omega⟩ : Fin 8)
  by_cases hh32 : i.val<40
  · have E : 32+(i.val-32)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part32 (⟨i.val-32,by omega⟩ : Fin 8)
  by_cases hh40 : i.val<48
  · have E : 40+(i.val-40)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part40 (⟨i.val-40,by omega⟩ : Fin 8)
  by_cases hh48 : i.val<56
  · have E : 48+(i.val-48)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part48 (⟨i.val-48,by omega⟩ : Fin 8)
  by_cases hh56 : i.val<64
  · have E : 56+(i.val-56)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part56 (⟨i.val-56,by omega⟩ : Fin 8)
  by_cases hh64 : i.val<72
  · have E : 64+(i.val-64)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part64 (⟨i.val-64,by omega⟩ : Fin 8)
  by_cases hh72 : i.val<80
  · have E : 72+(i.val-72)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part72 (⟨i.val-72,by omega⟩ : Fin 8)
  by_cases hh80 : i.val<88
  · have E : 80+(i.val-80)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part80 (⟨i.val-80,by omega⟩ : Fin 8)
  by_cases hh88 : i.val<96
  · have E : 88+(i.val-88)=i.val := by omega
    simpa only [E] using BoxUpperPBetaGroups_part88 (⟨i.val-88,by omega⟩ : Fin 8)
  have E : 96+(i.val-96)=i.val := by omega
  simpa only [E] using BoxUpperPBetaGroups_part96 (⟨i.val-96,by omega⟩ : Fin 8)

end RefinedBMV.AllNCubic.Interior
