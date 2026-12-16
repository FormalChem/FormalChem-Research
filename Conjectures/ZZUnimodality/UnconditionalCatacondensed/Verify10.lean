import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Prove

open Lean Elab Command ZZCatacondensedUnimod.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

run_cmd liftCoreM (Build.verify 10 0 0)
run_cmd liftCoreM (Build.verify 10 1 1)
run_cmd liftCoreM (Build.verify 10 2 3)
run_cmd liftCoreM (Build.verify 10 4 7)
run_cmd liftCoreM (Build.verify 10 8 16)
