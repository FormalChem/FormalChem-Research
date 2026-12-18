import Stage7CClosure.FullCover
import Stage7CClosure.FullBatch000
import Stage7CClosure.FullBatch001
import Stage7CClosure.FullBatch002
import Stage7CClosure.FullBatch003
import Stage7CClosure.FullBatch004
import Stage7CClosure.FullBatch005
import Stage7CClosure.FullBatch006
import Stage7CClosure.FullBatch007
import Stage7CClosure.FullBatch008
import Stage7CClosure.FullBatch009
import Stage7CClosure.FullBatch012
import Stage7CClosure.FullBatch013
import Stage7CClosure.FullBatch014
import Stage7CClosure.FullBatch015
import Stage7CClosure.FullBatch016
import Stage7CClosure.FullBatch017
import Stage7CClosure.FullBatch018
import Stage7CClosure.FullBatch019
import Stage7CClosure.FullBatch021
import Stage7CClosure.FullBatch025
import Stage7CClosure.FullBatch026
import Stage7CClosure.FullBatch029
import Stage7CClosure.FullBatch030
import Stage7CClosure.FullBatch032
import Stage7CClosure.FullBatch035
import Stage7CClosure.FullBatch036
import Stage7CClosure.FullBatch038
import Stage7CClosure.FullBatch039
import Stage7CClosure.FullBatch042

namespace Stage7C.Full
open Factored
set_option maxRecDepth 32768
set_option maxHeartbeats 180000000

def completed : List Signed.RowPlan := [
  Signed.signed000,
  Signed.signed001,
  Signed.signed002,
  Signed.signed003,
  Signed.signed004,
  Signed.signed005,
  Signed.signed006,
  Signed.signed007,
  Signed.signed008,
  Signed.signed009,
  Signed.signed012,
  Signed.signed013,
  Signed.signed014,
  Signed.signed015,
  Signed.signed016,
  Signed.signed017,
  Signed.signed018,
  Signed.signed019,
  Signed.signed021,
  Signed.signed025,
  Signed.signed026,
  Signed.signed029,
  Signed.signed030,
  Signed.signed032,
  Signed.signed035,
  Signed.signed036,
  Signed.signed038,
  Signed.signed039,
  Signed.signed042]

private theorem done000 : Complete Signed.signed000 :=
  complete batch000 (by decide +kernel)

private theorem done001 : Complete Signed.signed001 :=
  complete batch001 (by decide +kernel)

private theorem done002 : Complete Signed.signed002 :=
  complete batch002 (by decide +kernel)

private theorem done003 : Complete Signed.signed003 :=
  complete batch003 (by decide +kernel)

private theorem done004 : Complete Signed.signed004 :=
  complete batch004 (by decide +kernel)

private theorem done005 : Complete Signed.signed005 :=
  complete batch005 (by decide +kernel)

private theorem done006 : Complete Signed.signed006 :=
  complete batch006 (by decide +kernel)

private theorem done007 : Complete Signed.signed007 :=
  complete batch007 (by decide +kernel)

private theorem done008 : Complete Signed.signed008 :=
  complete batch008 (by decide +kernel)

private theorem done009 : Complete Signed.signed009 :=
  complete batch009 (by decide +kernel)

private theorem done012 : Complete Signed.signed012 :=
  complete batch012 (by decide +kernel)

private theorem done013 : Complete Signed.signed013 :=
  complete batch013 (by decide +kernel)

private theorem done014 : Complete Signed.signed014 :=
  complete batch014 (by decide +kernel)

private theorem done015 : Complete Signed.signed015 :=
  complete batch015 (by decide +kernel)

private theorem done016 : Complete Signed.signed016 :=
  complete batch016 (by decide +kernel)

private theorem done017 : Complete Signed.signed017 :=
  complete batch017 (by decide +kernel)

private theorem done018 : Complete Signed.signed018 :=
  complete batch018 (by decide +kernel)

private theorem done019 : Complete Signed.signed019 :=
  complete batch019 (by decide +kernel)

private theorem done021 : Complete Signed.signed021 :=
  complete batch021 (by decide +kernel)

private theorem done025 : Complete Signed.signed025 :=
  complete batch025 (by decide +kernel)

private theorem done026 : Complete Signed.signed026 :=
  complete batch026 (by decide +kernel)

private theorem done029 : Complete Signed.signed029 :=
  complete batch029 (by decide +kernel)

private theorem done030 : Complete Signed.signed030 :=
  complete batch030 (by decide +kernel)

private theorem done032 : Complete Signed.signed032 :=
  complete batch032 (by decide +kernel)

private theorem done035 : Complete Signed.signed035 :=
  complete batch035 (by decide +kernel)

private theorem done036 : Complete Signed.signed036 :=
  complete batch036 (by decide +kernel)

private theorem done038 : Complete Signed.signed038 :=
  complete batch038 (by decide +kernel)

private theorem done039 : Complete Signed.signed039 :=
  complete batch039 (by decide +kernel)

private theorem done042 : Complete Signed.signed042 :=
  complete batch042 (by decide +kernel)

theorem all_complete : ∀ x ∈ completed, Complete x :=
  prepend done000 (
  prepend done001 (
  prepend done002 (
  prepend done003 (
  prepend done004 (
  prepend done005 (
  prepend done006 (
  prepend done007 (
  prepend done008 (
  prepend done009 (
  prepend done012 (
  prepend done013 (
  prepend done014 (
  prepend done015 (
  prepend done016 (
  prepend done017 (
  prepend done018 (
  prepend done019 (
  prepend done021 (
  prepend done025 (
  prepend done026 (
  prepend done029 (
  prepend done030 (
  prepend done032 (
  prepend done035 (
  prepend done036 (
  prepend done038 (
  prepend done039 (
  prepend done042 (
  by simp)))))))))))))))))))))))))))))

end Stage7C.Full
