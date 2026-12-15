import Stage7CClosure.TailSlabs00
import Stage7CClosure.TailSlabs01
import Stage7CClosure.TailSlabs02
import Stage7CClosure.TailSlabs03
import Stage7CClosure.TailSlabs04
import Stage7CClosure.TailSlabs05
import Stage7CClosure.TailSlabs06
import Stage7CClosure.TailSlabs07
import Stage7CClosure.TailSlabs08
import Stage7CClosure.TailSlabs09
import Stage7CClosure.TailSlabs10
import Stage7CClosure.TailSlabs11
import Stage7CClosure.TailSlabs12
import Stage7CClosure.TailSlabs13
import Stage7CClosure.TailSlabs14
import Stage7CClosure.TailSlabs15
import Stage7CClosure.TailSlabs16

namespace Stage7C.Dyad

def inputs : List Input :=
  inputs00 ++ inputs01 ++ inputs02 ++ inputs03 ++ inputs04 ++ inputs05 ++ inputs06 ++ inputs07 ++ inputs08 ++ inputs09 ++ inputs10 ++ inputs11 ++ inputs12 ++ inputs13 ++ inputs14 ++ inputs15 ++ inputs16

theorem all_checks : inputs.all Input.check = true :=
  concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (check00) check01) check02) check03) check04) check05) check06) check07) check08) check09) check10) check11) check12) check13) check14) check15) check16

end Stage7C.Dyad
