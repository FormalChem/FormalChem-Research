import Conjectures.CatalysisHopfERK.ERK.Statement
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement
import Conjectures.CatalysisHopfERK.scripts.feliu_kaihnsa.Exclusions
import Conjectures.CatalysisHopfERK.ERK.FullSaddle2
import Conjectures.CatalysisHopfERK.ERK.FullSaddle4
import Conjectures.CatalysisHopfERK.ERK.KonZeroSaddle2

namespace CatalysisHopfERK.ERK

theorem full_saddle2_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (FullWitness.lo 1) (FullWitness.hi 1)) (hp : FullWitness.poly u = 0) :
    IndexOne (reducedJacMat erkFullNet FullWitness.rates (FullWitness.state u)) :=
  FullWitness.index_at_second_root hu hp

theorem full_saddle4_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (FullWitness.lo 3) (FullWitness.hi 3)) (hp : FullWitness.poly u = 0) :
    IndexOne (reducedJacMat erkFullNet FullWitness.rates (FullWitness.state u)) :=
  FullWitness.index_at_fourth_root hu hp

theorem konZero_saddle2_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (KonZeroWitness.lo 1) (KonZeroWitness.hi 1)) (hp : KonZeroWitness.poly u = 0) :
    IndexOne (reducedJacMat erkKonZeroNet KonZeroWitness.rates (KonZeroWitness.state u)) :=
  KonZeroWitness.index_at_second_root hu hp

end CatalysisHopfERK.ERK
