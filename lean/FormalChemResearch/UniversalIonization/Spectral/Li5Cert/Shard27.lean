module

public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard27.Part05

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Li5Cert.Shard27
open AtomicIonization.Unconditional.Legacy AtomicIonization.Unconditional.Li5Cert.Decode

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Subtree 0000000001
def box25 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 0)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0) (raw 350 0))⟩
-- triangle, certificate path 00000000010000000000
noncomputable def witness59 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-214613577722353427) 44607666578829999) (raw (-247601245964155907) 98079907005592199) (raw (-246807247) 3832919) (raw (-246807247) 3832919) (raw 122905020814 692321174))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1128351) 361249) (raw (-1128351) 361249) (raw (-276704023) 167690249) (raw (-276704023) 167690249) (raw 117504915649 121156205624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010000000001
noncomputable def witness60 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1126150090865847937355363) 77114165368154997599999) (raw 295495550028949 1698936959999) (raw (-15175597) 1179359) (raw (-15175597) 1179359) (raw 1588635319 53255474))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw (-2) 6124), (raw (-2) 6124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-896382713) 212414999) (raw (-50171) 29399) (raw (-4874921) 10319399) (raw (-4874921) 10319399) (raw 1173242614 9319708124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000001
noncomputable def witness61 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1467818818040909 22366511999999) (raw 844705188952847 5096810879999) (raw (-4313921) 147419) (raw (-4313921) 147419) (raw 960803 36854))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw (-2) 6124), (raw (-2) 6124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-229457) 110249) (raw (-229457) 110249) (raw (-5463797) 6449624) (raw (-5463797) 6449624) (raw 673334 6449624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- triangle, certificate path 000000000100000001000
noncomputable def witness62 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-271085562010140314926807) 42841202982308331999999) (raw (-511241400412037086245803) 147181160450266795124999) (raw (-16367326) 252874) (raw (-48073) 1749) (raw 42257492 252874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-146718008) 44253124) (raw (-146718008) 44253124) (raw (-146718008) 44253124) (raw (-61723) 153124) (raw 40285067 44253124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- triangle, certificate path 000000000100000001001000
noncomputable def witness63 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-23911284069373205275835651) 1480092201169650431999999) (raw (-5911666370724125457464146795252291) 644897034469180445795773493062499) (raw (-2820403067) 47911499) (raw (-259770484457) 6923211749) (raw 487885313264812 2969765633834))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 32 104), (raw 1871 18374), (raw 4707 6124)⟩ ⟨(raw 32 314), (raw (-59125403) 83845124), (raw 82766347 83845124)⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 2274), (raw (-233503139283) 243487278124), (raw 243430704467 243487278124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 174), (raw (-72003) 153124), (raw 146747 153124)⟩ ⟨(raw 16 314), (raw (-59060507) 83845124), (raw 82831243 83845124)⟩ ⟨(raw 16 1154), (raw (-300434147) 326836124), (raw 326557603 326836124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-30812146292380907) 5699793693628124) (raw (-53755248485693) 12427943653124) (raw (-3194112767) 2096128124) (raw (-313771536107) 605781028124) (raw 464721141320899 519708985921124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- p1_gram, certificate path 000000000100000001001001
noncomputable def witness64 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := [(vec (raw 164687 999999) (raw 164687 999999) (raw 135449 999999) (raw 91383 999999) (raw 1197 49999))]
  dip := []
  quad := []
  support := (vec (vec .triangle (.gram (raw 6009 19999) (raw 5156171 999999)) (.gram (raw 281499 999999) (raw 2616527 249999)) (.gram (raw 61723 249999) (raw 3271423 199999)) (.gram (raw 157977 999999) (raw 41010911 999999))) (vec .triangle .triangle (.gram (raw 281499 999999) (raw 2616527 249999)) (.gram (raw 61723 249999) (raw 3271423 199999)) (.gram (raw 157977 999999) (raw 41010911 999999))) (vec .triangle .triangle .triangle (.gram (raw 5783 24999) (raw 3505743 199999)) (.gram (raw 148013 999999) (raw 41209989 999999))) (vec .triangle .triangle .triangle .triangle (.gram (raw 16227 124999) (raw 5229307 124999))) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 353608790057570925579630618255347399587 71958634005300559274104892620799999999) (raw 2566269828687132657685906356028099698247 409942717832080688506932505804799999999) (raw 2145302361544640571124528195367 537619895049482693657599999999) (raw 1935133348910354287854023337097 25385701071544795091199999999) (raw 18487114396938419028697338309 31174035273791315119999999))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw (-2232117530683373439448045669) 602859513319999999999999999), (raw 1251875 1309503), (raw 1251875 1309503)⟩ ⟨(raw (-5812867819029317208363285216649) 380345233103374999999999999999), (raw 16420775 37212831), (raw 16420775 9303207)⟩ ⟨(raw (-2938930237273784924342877546661) 89185075826779999999999999999), (raw 10801525 43618975), (raw 10801525 5452371)⟩ ⟨(raw (-1551444046820052005286113018263461) 11679825430977999999999999999999), (raw 9215325 145816575), (raw 9215325 4556767)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-5812867819029317208363285216649) 380345233103374999999999999999), (raw 16420775 37212831), (raw 16420775 9303207)⟩ ⟨(raw (-2938930237273784924342877546661) 89185075826779999999999999999), (raw 10801525 43618975), (raw 10801525 5452371)⟩ ⟨(raw (-1551444046820052005286113018263461) 11679825430977999999999999999999), (raw 9215325 145816575), (raw 9215325 4556767)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-363291531285201846908287650101) 10241862235997999999999999999), (raw 15180375 17528715), (raw 15180375 8764357)⟩ ⟨(raw (-14227434319288364702604551476647697) 113217548972673999999999999999999), (raw 15541365 65935983), (raw 15541365 8241997)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-1540653286136845886247714603363) 13564311683488281249999999999), (raw 270450 664038), (raw 1081800 664038)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-6109902510789703573081119) 4729355743434283456130047) (raw (-6109902510789703573081119) 4729355743434283456130047) (raw 548326771058281308827 336012434405926683535) (raw 12302053864627104026 3966515792428874232) (raw 28427153300137603173 6234807054758263023))
  quadCoeff := (vec (raw (-47771252151) 999999999999) (raw (-47771252151) 999999999999) (raw (-39290097777) 999999999999) (raw (-26507740959) 999999999999) (raw (-347217381) 49999999999))
-- triangle, certificate path 00000000010000000100101
noncomputable def witness65 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-20477570946566185792651) 806805626058431999999) (raw 94007698743116327 5891913377279999) (raw (-2143627) 31499) (raw (-1059674201) 23955749) (raw 2200958606092 13493662874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 16 104), (raw (-56149) 440999), (raw 384851 440999)⟩ ⟨(raw 16 174), (raw (-72003) 153124), (raw 146747 153124)⟩ ⟨(raw 16 314), (raw (-59060507) 83845124), (raw 82831243 83845124)⟩ ⟨(raw 16 1154), (raw (-300434147) 326836124), (raw 326557603 326836124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-519106775622469) 99423549224999) (raw (-9777392581) 3186224999) (raw (-2389327) 1378124) (raw (-1246529051) 2096128124) (raw 2095708035667 2361391003124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000010011
noncomputable def witness66 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-17031156239496619) 2872854207999999) (raw 7767457053978703 654657041919999) (raw (-366451) 73709) (raw 738239 102374) (raw 8597962441 266277374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 104), (raw 677 6124), (raw 14281 18374)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-8) 55124), (raw (-8) 55124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-304694171) 88506249) (raw (-304694171) 88506249) (raw (-1882778) 6449624) (raw (-120572) 17915624) (raw 6520998916 46598540624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010000000101
noncomputable def witness67 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-63147323530557986568387367) 3470137441566974891999999) (raw 93683176502983 566312319999) (raw (-15166237) 1179359) (raw (-184189) 102374) (raw 7943319361 266277374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-8) 55124), (raw (-8) 55124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-7270926913) 1593112499) (raw (-20533) 9799) (raw (-4873049) 10319399) (raw (-1965428) 17915624) (raw 5866355836 46598540624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000011
noncomputable def witness68 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1277636899040909 22366511999999) (raw 801367127392847 5096810879999) (raw (-4312751) 147419) (raw (-1808617) 102374) (raw 24020569 921374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-8) 55124), (raw (-8) 55124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-136156) 55124) (raw (-136156) 55124) (raw (-5462627) 6449624) (raw (-5214284) 17915624) (raw 16833844 161240624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100000010000000
noncomputable def witness69 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-17753524109842184155821755341) 2532989055844031296511999999) (raw (-50267917063254353445393) 4163935640619489279999) (raw 20101589937707 1403340938999) (raw 20101589937707 1403340938999) (raw 29896656370078585147 862446700013227874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 64 104), (raw 453 6124), (raw 13609 18374)⟩ ⟨(raw 64 1154), (raw (-300528227) 326836124), (raw 326463523 326836124)⟩ ⟨(raw 64 1154), (raw (-300528227) 326836124), (raw 326463523 326836124)⟩ ⟨(raw 64 4514), (raw (-3718239399827) 3796646230124), (raw 3796366091923 3796646230124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 2274), (raw (-233503139283) 243487278124), (raw 243430704467 243487278124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-43102781839430993) 7503438499470374) (raw (-1035535958410871) 211103470134374) (raw 9155530613507 61396166081249) (raw 9155530613507 61396166081249) (raw 23169572109975407722 150928172502314878124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- p1_gram, certificate path 0000000001000000100000010
noncomputable def witness70 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := [(vec (raw 156971 999999) (raw 156971 999999) (raw 90787 999999) (raw 90787 999999) (raw 30511 999999))]
  dip := []
  quad := []
  support := (vec (vec .triangle (.gram (raw 290991 999999) (raw 3306373 999999)) (.gram (raw 48489 199999) (raw 4073499 249999)) (.gram (raw 48489 199999) (raw 4073499 249999)) (.gram (raw 168561 999999) (raw 9077449 249999))) (vec .triangle .triangle (.gram (raw 48489 199999) (raw 4073499 249999)) (.gram (raw 48489 199999) (raw 4073499 249999)) (.gram (raw 168561 999999) (raw 9077449 249999))) (vec .triangle .triangle .triangle (.gram (raw 100999 499999) (raw 512513 24999)) (.gram (raw 3511 24999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle (.gram (raw 3511 24999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 268459612232921625615074409271621549187 213344943575787841909426293964799999999) (raw 69451942891233473565697009935431786696558311143312355192667239 41012931165223631089421942558958877310673560453176648332922499) (raw 140235320369179238816958446440221 2315267781501020070131199999999) (raw 140235320369179238816958446440221 2315267781501020070131199999999) (raw 2272465929434333981205973957 4341318193071459199999999))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw (-256687780224339035676333522117) 223104198397999999999999999999), (raw 152770275 211607935), (raw 152770275 211607935)⟩ ⟨(raw (-2960030273416050634234113466193) 92185528452087499999999999999), (raw 127283625 1042815807), (raw 127283625 65175987)⟩ ⟨(raw (-2960030273416050634234113466193) 92185528452087499999999999999), (raw 127283625 1042815807), (raw 127283625 65175987)⟩ ⟨(raw (-572126081288512976062252804411047) 5150005163560203124999999999999), (raw 88494525 2323827007), (raw 147490875 72619593)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-2960030273416050634234113466193) 92185528452087499999999999999), (raw 127283625 1042815807), (raw 127283625 65175987)⟩ ⟨(raw (-2960030273416050634234113466193) 92185528452087499999999999999), (raw 127283625 1042815807), (raw 127283625 65175987)⟩ ⟨(raw (-572126081288512976062252804411047) 5150005163560203124999999999999), (raw 88494525 2323827007), (raw 147490875 72619593)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-92804938419148438879562895137) 2188913233181874999999999999), (raw 17674825 13667013), (raw 17674825 13667013)⟩ ⟨(raw (-122166124647213606772164651466503) 1246457869292862499999999999999), (raw 18432750 37363522), (raw 61442500 37363522)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-122166124647213606772164651466503) 1246457869292862499999999999999), (raw 18432750 37363522), (raw 61442500 37363522)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-249868846441681974567147) 125193967858386476401023) (raw (-249868846441681974567147) 125193967858386476401023) (raw 487006914637129036013 180880295429767192978) (raw 487006914637129036013 180880295429767192978) (raw 5902722298693132 1356661935334830))
  quadCoeff := (vec (raw (-82570984217) 1999999999999) (raw (-82570984217) 1999999999999) (raw (-47756413249) 1999999999999) (raw (-47756413249) 1999999999999) (raw (-16049609797) 1999999999999))
-- outer, certificate path 0000000001000000100000011
noncomputable def witness71 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-4203847870090423744282753) 300215597493616895999999) (raw (-865876028828905421607499) 68412192462158039039999) (raw 365445147 26298999) (raw 365445147 26298999) (raw 2925046128 60958806))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 16 34), (raw 5869 12249), (raw 5869 12249)⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 2274), (raw (-1263474079723) 1333473903124), (raw 1332981714027 1333473903124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 2274), (raw (-1263474079723) 1333473903124), (raw 1332981714027 1333473903124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-3863169458303819) 770747916006249) (raw (-3863169458303819) 770747916006249) (raw 160312947 1150581249) (raw 160312947 1150581249) (raw 8165224778 53338956124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100000010000010
noncomputable def witness72 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-21609457163995612369483451341) 2532989055844031296511999999) (raw (-8119566971277307630332379) 1044918218066958297562499) (raw 194989840609 14567552999) (raw 194989840609 14567552999) (raw 4190339824264921 121880092244624))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 64 174), (raw (-73923) 153124), (raw 144827 153124)⟩ ⟨(raw 64 1154), (raw (-300528227) 326836124), (raw 326463523 326836124)⟩ ⟨(raw 64 1154), (raw (-300528227) 326836124), (raw 326463523 326836124)⟩ ⟨(raw 64 4514), (raw (-3718239399827) 3796646230124), (raw 3796366091923 3796646230124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 1154), (raw (-652667) 741124), (raw 2219249 2223374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1182002709284199401) 187585962486759374) (raw (-2048984591) 500259374) (raw 81362927209 637330443749) (raw 81362927209 637330443749) (raw 462810729250978 3047002306115624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- p1_gram, certificate path 0000000001000000100000110
noncomputable def witness73 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := [(vec (raw 39447 249999) (raw 7791 49999) (raw 90747 999999) (raw 90747 999999) (raw 15263 499999))]
  dip := []
  quad := []
  support := (vec (vec .triangle (.gram (raw 14539 49999) (raw 884897 199999)) (.gram (raw 242829 999999) (raw 4073499 249999)) (.gram (raw 242829 999999) (raw 4073499 249999)) (.gram (raw 168881 999999) (raw 9077449 249999))) (vec .triangle .triangle (.gram (raw 30227 124999) (raw 3271423 199999)) (.gram (raw 30227 124999) (raw 3271423 199999)) (.gram (raw 10511 62499) (raw 4540319 124999))) (vec .triangle .triangle .triangle (.gram (raw 201939 999999) (raw 512513 24999)) (.gram (raw 140443 999999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle (.gram (raw 140443 999999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 4558606001511252695993955686648896691 17843219566620851979738036019199999999) (raw 10357309194838714820342773352721160003 1701350847072148980857613066239999999) (raw 47280862939282256982217644346390856213 788981326522392487613836950399999999) (raw 47280862939282256982217644346390856213 788981326522392487613836950399999999) (raw 10314101250695125211150322543567113 19710970019712788697417199999999))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw (-19713630246704015935856337837) 7830428775883999999999999999), (raw 38164875 70791775), (raw 38164875 35395887)⟩ ⟨(raw (-14823592799673042534604457482773) 460927642260437499999999999999), (raw 127485225 1042815807), (raw 127485225 65175987)⟩ ⟨(raw (-14823592799673042534604457482773) 460927642260437499999999999999), (raw 127485225 1042815807), (raw 127485225 65175987)⟩ ⟨(raw (-573212218330962440365026998307687) 5150005163560203124999999999999), (raw 88662525 2323827007), (raw 147770875 72619593)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-1439253508126220321567521986989) 44592537913389999999999999999), (raw 5289725 21809487), (raw 5289725 2726185)⟩ ⟨(raw (-1439253508126220321567521986989) 44592537913389999999999999999), (raw 5289725 21809487), (raw 5289725 2726185)⟩ ⟨(raw (-10207534298422006863418455838449) 92029005309378906249999999999), (raw 5518275 72645105), (raw 73577000 36322552)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-185555663515722102188140986357) 4377826466363749999999999999), (raw 35339325 27334027), (raw 35339325 27334027)⟩ ⟨(raw (-4886749371640165359129342109344939) 49858314771714499999999999999999), (raw 73732575 149454091), (raw 122887625 74727045)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-4886749371640165359129342109344939) 49858314771714499999999999999999), (raw 73732575 149454091), (raw 122887625 74727045)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-182460126412040002718529) 83765320873240738559167) (raw (-2384650514708271695131) 1752486438564654403951) (raw 2645621528032494845286001961 986226658152990609517296187) (raw 2645621528032494845286001961 986226658152990609517296187) (raw 428663488925761444294617 98554850098563943487085))
  quadCoeff := (vec (raw (-5183611929) 124999999999) (raw (-1023791937) 24999999999) (raw (-11924791029) 499999999999) (raw (-11924791029) 499999999999) (raw (-2005665041) 249999999999))
-- outer, certificate path 0000000001000000100000111
noncomputable def witness74 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-689037987803074953754679) 42887942499088127999999) (raw (-104632465116353192455659330547) 11696438362483027077927502499) (raw 9315922969 710072999) (raw 9315922969 710072999) (raw 9974657656710992 209031014853374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 32 104), (raw 1871 18374), (raw 4707 6124)⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 594), (raw (-1366387) 1770124), (raw 1757363 1770124)⟩ ⟨(raw 32 2274), (raw (-1263474079723) 1333473903124), (raw 1332981714027 1333473903124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 1154), (raw (-3165175427) 3528496124), (raw 3523625923 3528496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-127161930402409) 23594323959374) (raw (-45407007623) 10585488374) (raw 3777353569 31065693749) (raw 3777353569 31065693749) (raw 16688431481709334 109741282798021874))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- p1_gram, certificate path 00000000010000001000010
noncomputable def witness75 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := [(vec (raw 156163 999999) (raw 156163 999999) (raw 45369 499999) (raw 45369 499999) (raw 3823 124999))]
  dip := []
  quad := []
  support := (vec (vec .triangle (.gram (raw 289991 999999) (raw 5156171 999999)) (.gram (raw 48397 199999) (raw 3271423 199999)) (.gram (raw 48397 199999) (raw 3271423 199999)) (.gram (raw 33681 199999) (raw 4540319 124999))) (vec .triangle .triangle (.gram (raw 48397 199999) (raw 3271423 199999)) (.gram (raw 48397 199999) (raw 3271423 199999)) (.gram (raw 33681 199999) (raw 4540319 124999))) (vec .triangle .triangle .triangle (.gram (raw 100963 499999) (raw 512513 24999)) (.gram (raw 140527 999999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle (.gram (raw 140527 999999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 61459121101688220734239765572571301 15783728184234345754278297599999999) (raw 471159494431331092708053241918538081 89918666728598828809435545599999999) (raw 168792466024094732399471856701 2848329127961855369599999999) (raw 168792466024094732399471856701 2848329127961855369599999999) (raw 141978525065014300489469691 271427708886843799999999))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw (-323162254039142359999489870993) 90428926997999999999999999999), (raw 7249775 7857023), (raw 7249775 7857023)⟩ ⟨(raw (-2304414994302599824756124048179) 71348060661423999999999999999), (raw 42347375 174475903), (raw 42347375 21809487)⟩ ⟨(raw (-2304414994302599824756124048179) 71348060661423999999999999999), (raw 42347375 174475903), (raw 42347375 21809487)⟩ ⟨(raw (-32708587451731672834820379706479) 294492816990012499999999999999), (raw 88412625 1162321695), (raw 147354375 72645105)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-2304414994302599824756124048179) 71348060661423999999999999999), (raw 42347375 174475903), (raw 42347375 21809487)⟩ ⟨(raw (-2304414994302599824756124048179) 71348060661423999999999999999), (raw 42347375 174475903), (raw 42347375 21809487)⟩ ⟨(raw (-32708587451731672834820379706479) 294492816990012499999999999999), (raw 88412625 1162321695), (raw 147354375 72645105)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-5457168182569357899639838357) 128759601951874999999999999), (raw 1039325 803941), (raw 1039325 803941)⟩ ⟨(raw (-4889672172685555829926511528519871) 49858314771714499999999999999999), (raw 73776675 149454091), (raw 122961125 74727045)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-4889672172685555829926511528519871) 49858314771714499999999999999999), (raw 73776675 149454091), (raw 122961125 74727045)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-589659490550693663663) 389009254619548327295) (raw (-589659490550693663663) 389009254619548327295) (raw 19011295294418761603 7120822819904638423) (raw 19011295294418761603 7120822819904638423) (raw 5900524925912593 1357138544434218))
  quadCoeff := (vec (raw (-40944845459) 999999999999) (raw (-40944845459) 999999999999) (raw (-11895434217) 499999999999) (raw (-11895434217) 499999999999) (raw (-1002363839) 124999999999))
-- outer, certificate path 00000000010000001000011
noncomputable def witness76 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1114707691611927776183818620871) 61282373324385160003684319999) (raw (-124779315498966475097169201067) 11696438362483027077927502499) (raw 30328121 2456999) (raw 30328121 2456999) (raw 103652204944 2184307124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 34), (raw 6061 12249), (raw 6061 12249)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 1154), (raw (-3165175427) 3528496124), (raw 3523625923 3528496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 1154), (raw (-3165175427) 3528496124), (raw 3523625923 3528496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-3864352561) 846839069) (raw (-3864352561) 846839069) (raw 11163521 107493749) (raw 11163521 107493749) (raw 173229218738 1146761240624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000100010
noncomputable def witness77 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1099312348306202496537913) 54818229672950015999999) (raw 8242948491890383 654657041919999) (raw 285734139 26298999) (raw 285734139 26298999) (raw 13455778774587 402101847874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 32 174), (raw (-10341) 21874), (raw 2987 3124)⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 2274), (raw (-233503139283) 243487278124), (raw 243430704467 243487278124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-86111992700127) 14073564675624) (raw (-149408389) 44253124) (raw 80601939 1150581249) (raw 80601939 1150581249) (raw 10319384361162 70367823378124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000100011
noncomputable def witness78 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-721872485432708257) 32476175423999999) (raw 20854023966981229 1963971125759999) (raw 24388057 2456999) (raw 24388057 2456999) (raw 5656240523 170473874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 16 104), (raw 1999 18374), (raw 14249 18374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 1154), (raw (-652667) 741124), (raw 2219249 2223374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-19741693) 4002074) (raw (-472172863) 132759374) (raw 5223457 107493749) (raw 5223457 107493749) (raw 4326544298 29832928124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010000001001
noncomputable def witness79 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-29308914309000619) 2872854207999999) (raw 4969639901681743 654657041919999) (raw 328359 45499) (raw 328359 45499) (raw 106149447 3287374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-339277067) 88506249) (raw (-339277067) 88506249) (raw (-26541) 3981249) (raw (-26541) 3981249) (raw 80507922 575290624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000000101
noncomputable def witness80 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-76470990079549564030005127) 3470137441566974891999999) (raw 266603508988949 1698936959999) (raw (-81609) 45499) (raw (-81609) 45499) (raw 294202301 9862124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-15637966957) 3186224999) (raw (-73027) 29399) (raw (-436509) 3981249) (raw (-436509) 3981249) (raw 217277726 1725871874))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100000011
noncomputable def witness81 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1087454980040909 22366511999999) (raw 758029065832847 5096810879999) (raw (-803577) 45499) (raw (-803577) 45499) (raw 889669 34124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-315167) 110249) (raw (-315167) 110249) (raw (-1158477) 3981249) (raw (-1158477) 3981249) (raw 623494 5971874))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000001
noncomputable def witness82 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-207271745410078535154179) 15692904280861333343999) (raw 1077342814702103 1274202719999) (raw (-54797797) 1637999) (raw (-54797797) 1637999) (raw 31899463 1711124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-390918889) 95822999) (raw (-15493669) 11024999) (raw (-67574197) 143324999) (raw (-67574197) 143324999) (raw 2650384 42778124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100001
noncomputable def witness83 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 889934164124 2426921874) (raw 117382385086567 141578079999) (raw (-3014877) 45499) (raw (-3014877) 45499) (raw 64017 11374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-272602) 153124) (raw (-272602) 153124) (raw (-3369777) 3981249) (raw (-3369777) 3981249) (raw (-12354) 1990624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- triangle, certificate path 00000000010001000000
noncomputable def witness84 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-13344063402370266833267569767227) 1605591646591228792224674399999) (raw (-114780650180955243707557069471) 24515635032952247864215808999) (raw (-48363518921) 692321174) (raw 9197723 638819) (raw 43156669 303449))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-430108992688) 121156205624) (raw (-430108992688) 121156205624) (raw (-430108992688) 121156205624) (raw 4214927 55896749) (raw 40789759 53103749))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- triangle, certificate path 00000000010001000001
noncomputable def witness85 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-22711565541916871744301258092027) 1605591646591228792224674399999) (raw (-2020620630854898838424303288929) 245156350329522478642158089999) (raw (-10656713) 125999) (raw 404112601 47911499) (raw 14005167 101149))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-4045949659229) 969249644999) (raw (-4045949659229) 969249644999) (raw (-11639513) 5512499) (raw 30402901 4192256249) (raw 13216197 17701249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000100001
noncomputable def witness86 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-681201595060490817799090149323) 32767176461045485555605599999) (raw 266517631770709 1698936959999) (raw (-379036117) 29483999) (raw 90418961 6844499) (raw 3177402133 106510949))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 174), (raw (-8) 153124), (raw (-8) 153124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-332216241211) 69232117499) (raw (-9136867) 3674999) (raw (-609011317) 1289924999) (raw 37031861 598893749) (raw 2346616723 18639416249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100010001
noncomputable def witness87 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1086324406112909 22366511999999) (raw 757771434178127 5096810879999) (raw (-107803799) 3685499) (raw 1370609 204749) (raw 1921697 73709))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 174), (raw (-8) 153124), (raw (-8) 153124)⟩ ⟨(raw 4 314), (raw (-8) 496124), (raw (-8) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-3942772) 1378124) (raw (-3942772) 1378124) (raw (-136550699) 161240624) (raw (-226441) 35831249) (raw 1346759 12899249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000100100000
noncomputable def witness88 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-16893887626608793043657330531) 975051851192761934591999999) (raw (-24874351045499820746653438541418958651) 2154497808636016800532351916562922499) (raw 95865138959 6923211749) (raw 325756599067 15592677099) (raw 205088523675961 5939531267669))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 32 104), (raw 1871 18374), (raw 4707 6124)⟩ ⟨(raw 32 594), (raw (-7465407) 8850624), (raw 8819743 8850624)⟩ ⟨(raw 32 1154), (raw (-300452963) 326836124), (raw 326538787 326836124)⟩ ⟨(raw 32 2274), (raw (-233503139283) 243487278124), (raw 243430704467 243487278124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 314), (raw (-59060507) 83845124), (raw 82831243 83845124)⟩ ⟨(raw 16 594), (raw (-7463487) 8850624), (raw 8821663 8850624)⟩ ⟨(raw 16 1154), (raw (-300434147) 326836124), (raw 326557603 326836124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-21102292379820970667) 3754897423280128124) (raw (-3375027309115057) 718335143150624) (raw 83728174618 605781028124) (raw 204133717687 1364359246249) (raw 31752035957627 207883594368449))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- p1_gram, certificate path 00000000010001001000010
noncomputable def witness89 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := [(vec (raw 70959 499999) (raw 70959 499999) (raw 18697 199999) (raw 27089 499999) (raw 1677 49999))]
  dip := []
  quad := []
  support := (vec (vec .triangle (.gram (raw 68019 249999) (raw 5156171 999999)) (.gram (raw 236733 999999) (raw 3271423 199999)) (.gram (raw 49343 249999) (raw 25861369 999999)) (.gram (raw 33643 199999) (raw 4540319 124999))) (vec .triangle .triangle (.gram (raw 236733 999999) (raw 3271423 199999)) (.gram (raw 49343 249999) (raw 25861369 999999)) (.gram (raw 33643 199999) (raw 4540319 124999))) (vec .triangle .triangle .triangle (.gram (raw 171733 999999) (raw 1738867 62499)) (.gram (raw 36591 249999) (raw 18681761 499999))) (vec .triangle .triangle .triangle .triangle (.gram (raw 30507 249999) (raw 20111937 499999))) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1626493011367297951868279013250564930817 516694727280902002859898907852799999999) (raw 13228086057687825208932962166343384420877 2943569506550612523300597640396799999999) (raw 98569096600886543697354183414951 3627434972151078054008319999999) (raw 31251283112240499680015186487111 148180739907904194502399999999) (raw 33909763098126721218961003005937 69874395096325082596639999999))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw (-319829121970108925173035001) 95389163499999999999999999), (raw 1025 1183), (raw 1025 1183)⟩ ⟨(raw (-11272001877104724762154503673731) 356740303307119999999999999999), (raw 41428275 174475903), (raw 41428275 21809487)⟩ ⟨(raw (-2205873019552798755292612991807043) 33440521620776499999999999999999), (raw 5181015 41378191), (raw 5181015 2586136)⟩ ⟨(raw (-32671684559205744163827143922837) 294492816990012499999999999999), (raw 88312875 1162321695), (raw 147188125 72645105)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-11272001877104724762154503673731) 356740303307119999999999999999), (raw 41428275 174475903), (raw 41428275 21809487)⟩ ⟨(raw (-2205873019552798755292612991807043) 33440521620776499999999999999999), (raw 5181015 41378191), (raw 5181015 2586136)⟩ ⟨(raw (-32671684559205744163827143922837) 294492816990012499999999999999), (raw 88312875 1162321695), (raw 147188125 72645105)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-25109467947014603932973772742599) 377957319046023437499999999999), (raw 90159825 111287491), (raw 90159825 55643745)⟩ ⟨(raw (-1273193012522413296895550202737343) 12464578692928624999999999999999), (raw 19210275 37363522), (raw 64034250 37363522)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw (-26616269393791180249941819909739) 269660013298624999999999999999), (raw 1281294 1608954), (raw 427098 321790)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1028259404791106595597049) 606408213811955908684927) (raw (-1028259404791106595597049) 606408213811955908684927) (raw 24070334818712755357047 11335734287972118918775) (raw 792631811076959192433 231532406106100303909) (raw 1787614846230920251150 436714969352031766228))
  quadCoeff := (vec (raw (-32998702401) 999999999999) (raw (-32998702401) 999999999999) (raw (-8694834183) 399999999999) (raw (-12597441471) 999999999999) (raw (-779870403) 99999999999))
-- outer, certificate path 00000000010001001000011
noncomputable def witness90 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-100672438994388486638417) 4964990174996543999999) (raw (-11639137571811602280648773763307627) 976898228472944904575582936302499) (raw 7583249 614249) (raw 94836607 4733819) (raw 19743713003 416058499))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 34), (raw 6061 12249), (raw 6061 12249)⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 594), (raw (-1366003) 1770124), (raw 1757747 1770124)⟩ ⟨(raw 16 1154), (raw (-3165175427) 3528496124), (raw 3523625923 3528496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 16 314), (raw (-96001) 165374), (raw 161249 165374)⟩ ⟨(raw 16 594), (raw (-1366003) 1770124), (raw 1757747 1770124)⟩ ⟨(raw 16 1154), (raw (-3165175427) 3528496124), (raw 3523625923 3528496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-29089749109481) 6118412280749) (raw (-29089749109481) 6118412280749) (raw 5584198 53746874) (raw 57912811 414209249) (raw 16498456703 109215356249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100010010001
noncomputable def witness91 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-6869389827883927454460139) 233166825930886847999999) (raw 148463707434212981 17675740131839999) (raw 251306087 23955749) (raw 1335299761 71007299) (raw 11702402824117 350835234749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 16 104), (raw (-56149) 440999), (raw 384851 440999)⟩ ⟨(raw 16 314), (raw (-59060507) 83845124), (raw 82831243 83845124)⟩ ⟨(raw 16 594), (raw (-7463487) 8850624), (raw 8821663 8850624)⟩ ⟨(raw 16 1154), (raw (-300434147) 326836124), (raw 326557603 326836124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 314), (raw (-95969) 165374), (raw 161281 165374)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-32148163204114721) 5746681145204999) (raw (-35935712143) 9558674999) (raw 128902474 2096128124) (raw 781442821 6213138749) (raw 8965887993067 61396166081249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010001001001
noncomputable def witness92 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1045944517672808713) 77567063615999999) (raw 76161951662288981 17675740131839999) (raw 105602 14624) (raw 831709 49139) (raw 1910731373 59172749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 314), (raw (-95969) 165374), (raw 161281 165374)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 174), (raw (-42907) 153124), (raw 140843 153124)⟩ ⟨(raw 8 314), (raw (-95969) 165374), (raw 161281 165374)⟩ ⟨(raw 8 594), (raw (-1365907) 1770124), (raw 1757843 1770124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-9877626217) 2389668749) (raw (-9877626217) 2389668749) (raw (-16946) 2559374) (raw 448417 4299749) (raw 1449183923 10355231249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000100101
noncomputable def witness93 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-796269892532410956176509794678313) 32111832931824575844493487999999) (raw 84023870416903 566312319999) (raw (-183214) 102374) (raw 632999651 47911499) (raw 1765255133 59172749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 174), (raw (-71907) 153124), (raw 146843 153124)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-24922324957021) 4846248224999) (raw (-3521789) 1224999) (raw (-1963478) 17915624) (raw 259289951 4192256249) (raw 1303707683 10355231249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100010011
noncomputable def witness94 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 896142487112909 22366511999999) (raw 714433372618127 5096810879999) (raw (-1807642) 102374) (raw 195883 29249) (raw 5338157 204749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-8956919) 2756249) (raw (-8956919) 2756249) (raw (-5212334) 17915624) (raw (-32267) 5118749) (raw 3741107 35831249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001000101
noncomputable def witness95 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1605600722016345123351414151) 96119038720275666731999999) (raw 1055666199382103 1274202719999) (raw (-54791297) 1637999) (raw (-2320247) 204749) (raw 446609213 23955749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-37092147473) 8384512499) (raw (-19780669) 11024999) (raw (-67567697) 143324999) (raw (-3917297) 35831249) (raw 259754363 4192256249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100011
noncomputable def witness96 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 10183771203863 29123062499) (raw 344921616819701 424734239999) (raw (-6783067) 102374) (raw (-352787) 8189) (raw 82328 14624))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-996431) 459374) (raw (-996431) 459374) (raw (-15163184) 17915624) (raw (-416669) 1433249) (raw (-31747) 5118749))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010010000
noncomputable def witness97 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-32554812381696046286103795306107) 1605591646591228792224674399999) (raw (-729604443500209111387845145411) 61289087582380619660539522499) (raw 147005251 7665839) (raw 147005251 7665839) (raw 198782422 5917274))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 34), (raw 6109 12249), (raw 6109 12249)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1151695679191) 242312411249) (raw (-1151695679191) 242312411249) (raw 87211699 670760999) (raw 87211699 670760999) (raw 152627677 1035523124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010010001
noncomputable def witness98 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-177767978778513575455838934617813) 6422366586364915168898697599999) (raw 237539713512469 1698936959999) (raw 2532264779 191645999) (raw 2532264779 191645999) (raw 176529646 5917274))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 8 104), (raw (-55381) 440999), (raw 385619 440999)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 314), (raw (-59044283) 83845124), (raw 82847467 83845124)⟩ ⟨(raw 8 594), (raw (-7463007) 8850624), (raw 8822143 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-5211860434489) 969249644999) (raw (-12002359) 3674999) (raw 1037425979 16769024999) (raw 1037425979 16769024999) (raw 130374901 1035523124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000000001001001
noncomputable def witness99 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 704829994184909 22366511999999) (raw 670837679403407 5096810879999) (raw 783857 116999) (raw 783857 116999) (raw 106766 4094))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 174), (raw (-42883) 153124), (raw 140867 153124)⟩ ⟨(raw 4 314), (raw (-31987) 55124), (raw 17921 18374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-10034663) 2756249) (raw (-10034663) 2756249) (raw (-128743) 20474999) (raw (-128743) 20474999) (raw 2993 28664))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000100101
noncomputable def witness100 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-393066032169136303997484539) 19223807744055133346399999) (raw 1033989584062103 1274202719999) (raw (-9278713) 818999) (raw (-9278713) 818999) (raw 223312972 11977874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-79957784317) 16769024999) (raw (-24067669) 11024999) (raw (-15666913) 143324999) (raw (-15666913) 143324999) (raw 129885547 2096128124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000010011
noncomputable def witness101 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 4844166219119 14561531249) (raw 337696078379701 424734239999) (raw (-1411057) 32759) (raw (-1411057) 32759) (raw 576439 102374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1175056) 459374) (raw (-1175056) 459374) (raw (-333317) 1146599) (raw (-333317) 1146599) (raw (-111043) 17915624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000000000101
noncomputable def witness102 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-50606432332388297263) 4616453668427999999) (raw 1175926308751867 318550679999) (raw (-2446091) 32759) (raw (-2446091) 32759) (raw (-3115418) 102374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-14128573) 3674999) (raw (-447163) 440999) (raw (-2701619) 5732999) (raw (-2701619) 5732999) (raw (-3913943) 35831249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00000000011
noncomputable def witness103 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1044372590743869 621291999999) (raw 129497145221763 35394519999) (raw (-919175) 6551) (raw (-919175) 6551) (raw (-384611) 4094))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-68059) 48999) (raw (-68059) 48999) (raw (-4851403) 5732999) (raw (-4851403) 5732999) (raw (-208276) 716624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
noncomputable def tree25 : MixedTree :=
  (.split 0 (raw 175 1)
    (.split 1 (raw 175 1)
      (.split 2 (raw 175 1)
        (.split 3 (raw 175 1)
          (.split 0 (raw 175 3)
            (.split 1 (raw 175 3)
              (.split 2 (raw 175 3)
                (.split 3 (raw 175 3)
                  (.split 0 (raw 175 7)
                    (.split 1 (raw 175 7)
                      (.leaf (.triangle witness59))
                      (.leaf (.outer witness60)))
                    (.leaf (.outer witness61)))
                  (.split 0 (raw 175 7)
                    (.split 1 (raw 175 7)
                      (.split 2 (raw 175 7)
                        (.leaf (.triangle witness62))
                        (.split 0 (raw 175 15)
                          (.split 1 (raw 175 15)
                            (.split 0 (raw 175 31)
                              (.leaf (.triangle witness63))
                              (.leaf (.p1Gram witness64)))
                            (.leaf (.triangle witness65)))
                          (.leaf (.outer witness66))))
                      (.leaf (.outer witness67)))
                    (.leaf (.outer witness68))))
                (.split 0 (raw 175 7)
                  (.split 1 (raw 175 7)
                    (.split 0 (raw 175 15)
                      (.split 1 (raw 175 15)
                        (.split 0 (raw 175 31)
                          (.split 1 (raw 175 31)
                            (.split 0 (raw 175 63)
                              (.leaf (.outer witness69))
                              (.split 4 (raw 525 1)
                                (.leaf (.p1Gram witness70))
                                (.leaf (.outer witness71))))
                            (.split 0 (raw 175 63)
                              (.leaf (.outer witness72))
                              (.split 4 (raw 525 1)
                                (.leaf (.p1Gram witness73))
                                (.leaf (.outer witness74)))))
                          (.split 4 (raw 525 1)
                            (.leaf (.p1Gram witness75))
                            (.leaf (.outer witness76))))
                        (.split 0 (raw 175 31)
                          (.leaf (.outer witness77))
                          (.leaf (.outer witness78))))
                      (.leaf (.outer witness79)))
                    (.leaf (.outer witness80)))
                  (.leaf (.outer witness81))))
              (.leaf (.outer witness82)))
            (.leaf (.outer witness83)))
          (.split 0 (raw 175 3)
            (.split 1 (raw 175 3)
              (.split 2 (raw 175 3)
                (.split 0 (raw 175 7)
                  (.split 1 (raw 175 7)
                    (.split 2 (raw 175 7)
                      (.leaf (.triangle witness84))
                      (.leaf (.triangle witness85)))
                    (.leaf (.outer witness86)))
                  (.leaf (.outer witness87)))
                (.split 0 (raw 175 7)
                  (.split 1 (raw 175 7)
                    (.split 0 (raw 175 15)
                      (.split 1 (raw 175 15)
                        (.split 0 (raw 175 31)
                          (.leaf (.outer witness88))
                          (.split 4 (raw 525 1)
                            (.leaf (.p1Gram witness89))
                            (.leaf (.outer witness90))))
                        (.leaf (.outer witness91)))
                      (.leaf (.outer witness92)))
                    (.leaf (.outer witness93)))
                  (.leaf (.outer witness94))))
              (.leaf (.outer witness95)))
            (.leaf (.outer witness96))))
        (.split 0 (raw 175 3)
          (.split 1 (raw 175 3)
            (.split 0 (raw 175 7)
              (.split 1 (raw 175 7)
                (.leaf (.outer witness97))
                (.leaf (.outer witness98)))
              (.leaf (.outer witness99)))
            (.leaf (.outer witness100)))
          (.leaf (.outer witness101))))
      (.leaf (.outer witness102)))
    (.leaf (.outer witness103)))
theorem ok25 : checkMixedTreeAt box25 tree25 = true := by decide +kernel

end AtomicIonization.Unconditional.Li5Cert.Shard27
