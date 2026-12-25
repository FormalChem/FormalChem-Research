module

public import FormalChemResearch.ZZUnimodality.Certificates.Search

@[expose] public section
open Lean Elab Command FormalChemResearch.ZZ.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

run_cmd liftCoreM (Search.proveRange 3 0 0)
run_cmd liftCoreM (Search.proveRange 3 1 1)
run_cmd liftCoreM (Search.proveRange 3 2 3)
run_cmd liftCoreM (Search.proveRange 3 4 7)
run_cmd liftCoreM (Search.proveRange 3 8 16)
