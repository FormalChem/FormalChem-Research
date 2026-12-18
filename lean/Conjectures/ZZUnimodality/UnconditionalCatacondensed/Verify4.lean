import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Prove

open Lean Elab Command ZZCatacondensedUnimod.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

run_cmd liftCoreM (Build.verify 4 0 0)
run_cmd liftCoreM (Build.verify 4 1 1)
run_cmd liftCoreM (Build.verify 4 2 3)
run_cmd liftCoreM (Build.verify 4 4 7)
run_cmd liftCoreM (Build.verify 4 8 16)
