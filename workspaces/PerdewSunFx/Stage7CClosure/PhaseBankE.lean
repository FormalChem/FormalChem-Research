import Stage7CClosure.PhaseBankFirst
import Stage7CClosure.PhaseBankMiddle
import Stage7CClosure.PhaseBankLast

namespace Stage7C.Phase.Vector

theorem validE : each (validBlock 57 blocksE storeE) blocksE.length = true :=
  validLast (validMiddle validFirst)

end Stage7C.Phase.Vector
