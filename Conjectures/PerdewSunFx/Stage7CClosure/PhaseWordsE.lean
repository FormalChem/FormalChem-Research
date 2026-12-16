import Stage7CClosure.PhaseStore

namespace Stage7C.Phase.Vector
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

private def entriesE : Nat → Int
  | 0 => gramWord% 57 0
  | 1 => gramWord% 57 1
  | 2 => gramWord% 57 2
  | 3 => gramWord% 57 3
  | 4 => gramWord% 57 4
  | 5 => gramWord% 57 5
  | 6 => gramWord% 57 6
  | 7 => gramWord% 57 7
  | 8 => gramWord% 57 8
  | 9 => gramWord% 57 9
  | 10 => gramWord% 57 10
  | 11 => gramWord% 57 11
  | 12 => gramWord% 57 12
  | 13 => gramWord% 57 13
  | 14 => gramWord% 57 14
  | 15 => gramWord% 57 15
  | 16 => gramWord% 57 16
  | 17 => gramWord% 57 17
  | 18 => gramWord% 57 18
  | 19 => gramWord% 57 19
  | 20 => gramWord% 57 20
  | 21 => gramWord% 57 21
  | 22 => gramWord% 57 22
  | 23 => gramWord% 57 23
  | 24 => gramWord% 57 24
  | 25 => gramWord% 57 25
  | 26 => gramWord% 57 26
  | 27 => gramWord% 57 27
  | 28 => gramWord% 57 28
  | 29 => gramWord% 57 29
  | 30 => gramWord% 57 30
  | 31 => gramWord% 57 31
  | 32 => gramWord% 57 32
  | 33 => gramWord% 57 33
  | 34 => gramWord% 57 34
  | 35 => gramWord% 57 35
  | 36 => gramWord% 57 36
  | 37 => gramWord% 57 37
  | 38 => gramWord% 57 38
  | 39 => gramWord% 57 39
  | 40 => gramWord% 57 40
  | 41 => gramWord% 57 41
  | 42 => gramWord% 57 42
  | 43 => gramWord% 57 43
  | 44 => gramWord% 57 44
  | 45 => gramWord% 57 45
  | 46 => gramWord% 57 46
  | 47 => gramWord% 57 47
  | 48 => gramWord% 57 48
  | 49 => gramWord% 57 49
  | 50 => gramWord% 57 50
  | 51 => gramWord% 57 51
  | 52 => gramWord% 57 52
  | 53 => gramWord% 57 53
  | 54 => gramWord% 57 54
  | 55 => gramWord% 57 55
  | 56 => gramWord% 57 56
  | 57 => gramWord% 57 57
  | 58 => gramWord% 57 58
  | 59 => gramWord% 57 59
  | _ => 0

def storeE : Bank := fun i s => entriesE (2*i + s.toNat)

end Stage7C.Phase.Vector
