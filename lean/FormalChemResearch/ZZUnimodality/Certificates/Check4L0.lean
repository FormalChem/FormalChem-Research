module

public import FormalChemResearch.ZZUnimodality.Certificates.Search

@[expose] public section
open Lean Elab Command FormalChemResearch.ZZ.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

run_cmd liftCoreM (Search.proveRange 4 0 0)
run_cmd liftCoreM (Search.proveRange 4 1 1)
run_cmd liftCoreM (Search.proveRange 4 2 3)
run_cmd liftCoreM (Search.proveRange 4 4 7)
run_cmd liftCoreM (Search.proveRange 4 8 16)
