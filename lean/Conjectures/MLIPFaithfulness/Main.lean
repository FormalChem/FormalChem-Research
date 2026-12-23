import Conjectures.MLIPFaithfulness.Defs
import Conjectures.MLIPFaithfulness.SaddlePersistence
import Conjectures.MLIPFaithfulness.SaddleCounterexamples
import Conjectures.MLIPFaithfulness.LinearRanking
import Conjectures.MLIPFaithfulness.OERFaithfulness
import Conjectures.MLIPFaithfulness.PhysicalDRC
import Conjectures.MLIPFaithfulness.HERFaithfulness
import Conjectures.MLIPFaithfulness.KineticsCounterexamples
import Conjectures.MLIPFaithfulness.Transfer

/-! Unified entry point. The transfer theorems already live here. Re-export
the local hypotheses and persistence results from their original namespace. -/

namespace Conjectures.MLIPFaithfulness

export _root_.MLIPFaithfulness (LocalBounds EnergyBounds Continuation SplitGap HasInertia
  saddle_persistence saddle_persistence_half persistence_of_force_budget
  morse_index_preserved first_order_saddle stationary_value_error barrier_error_closed)

end Conjectures.MLIPFaithfulness
