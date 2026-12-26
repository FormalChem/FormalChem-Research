module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Levels

@[expose] public section
set_option warningAsError false

/-! Edge augmentation data derived from the v2 census, CC BY 4.0,
doi:10.5281/zenodo.25106407. Each 58-bit entry stores a permutation,
its inverse and an index into the next level. -/

namespace Pure3DLJ8.Census
noncomputable section
set_option maxHeartbeats 160000000
set_option maxRecDepth 32768

theorem step1_0 : Step level1 level2 0 1 :=
  verified [
    0x51fac62c68fc0015ceb18d1a3e8007a3ac63c68ea0015f1b18d5a3e0007ac6c63d68e8001f91b18f9a3600057d4c63588f6001eb5318f62398007e54c63e88d6001faa318faa3180057d616358cf4001eb5858f63390007e56163e8cd4001faa858fab310007eb1163eb0b40005f58c1d635c1003ad6307d8d60400f958c1fa3541003eaa307ead40400fac4c1fac4c1003eb1a07eb1a04005f58c8d635c8003ad6323d8d62000f958c8fa3548003eaa323ead42000fac4c8fac4c8003eb1a23eb1a2000000000000000] rfl (by decide +kernel)

theorem step1 : Step level1 level2 0 level1.size :=
  step1_0

end
end Pure3DLJ8.Census
