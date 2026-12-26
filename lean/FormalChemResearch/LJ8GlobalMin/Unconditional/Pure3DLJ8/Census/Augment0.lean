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

theorem step0_0 : Step level0 level1 0 1 :=
  verified [
    0x8fac6ac688f8003c6b1ad1a23d00391ac6bc688d4003f0b1ad5a23c0039c2c6bd688d000f88b1af9a22c000fd446b5888ec00e7511af62233003e3446be888ac00fa911afaa223000fd606b58c8e800e7581af63232003e3606be8c8a800fa981afab222003eb086beb0868003f58c2d634390039d630bd8d0c400f8d8c2fa3429003ea630bead08400fac2c2fac419003eb190beb1844003f58d0d634780039d6343d8d1c000f8d8d0fa3468003ea6343ead18000fac2d0fac458003eb1943eb194000fac688fac688] rfl (by decide +kernel)

theorem step0 : Step level0 level1 0 level0.size :=
  step0_0

end
end Pure3DLJ8.Census
