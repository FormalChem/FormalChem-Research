import Stage7CClosure.Cover00
import Stage7CClosure.Cover01
import Stage7CClosure.Cover02
import Stage7CClosure.Cover03
import Stage7CClosure.Cover04
import Stage7CClosure.Cover05
import Stage7CClosure.Cover06
import Stage7CClosure.Cover07
import Stage7CClosure.Cover08
import Stage7CClosure.Cover09
import Stage7CClosure.Cover10
import Stage7CClosure.Cover11
import Stage7CClosure.Cover12
import Stage7CClosure.Cover13

namespace Stage7C

def strips : List Strip :=
  strips00 ++ strips01 ++ strips02 ++ strips03 ++ strips04 ++ strips05 ++ strips06 ++ strips07 ++ strips08 ++ strips09 ++ strips10 ++ strips11 ++ strips12 ++ strips13

theorem strips_valid : strips.all Strip.valid = true :=
  concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (strips00_ok) strips01_ok) strips02_ok) strips03_ok) strips04_ok) strips05_ok) strips06_ok) strips07_ok) strips08_ok) strips09_ok) strips10_ok) strips11_ok) strips12_ok) strips13_ok

end Stage7C
