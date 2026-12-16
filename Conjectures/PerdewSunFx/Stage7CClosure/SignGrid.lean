import Stage7CClosure.AdaptiveExecute

namespace Stage7C.Sign
open Factored Adaptive

/-- A zero target for each marked original cell. The radial cuts inside
each chain and the time cuts in its records may be chosen independently. -/
def matchesZero {w : Table} {a b : ℕ}
    (ps : List (List (Record w a b))) (lo code : ℕ) : List Cell → Bool
  | [] => true
  | z::zs =>
    let i := limb code 144 0
    (i == 0 || chain lo z.hi 0 (ps[i-1]?.getD [])) &&
      matchesZero ps z.hi (code >>> 144) zs

structure Proof (s : Signed.RowPlan) where
  w : Table
  a : ℕ
  b : ℕ
  code : ℕ
  ps : List (List (Record w a b))
  table_ok : w.ok = true
  ha : a = s.1.1.1.left * 2^97
  hb : b = s.1.1.1.right * 2^97
  bounds : safe w a b = true
  cells : matchesZero ps 0 code s.1.1.1.cells = true

end Stage7C.Sign
