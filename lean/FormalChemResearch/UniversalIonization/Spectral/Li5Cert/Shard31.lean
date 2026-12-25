module

public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard31.Part06

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Li5Cert.Shard31
open AtomicIonization.Unconditional.Legacy AtomicIonization.Unconditional.Li5Cert.Decode

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Subtree 00001
def box25 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 350 0)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 700 0))⟩
-- triangle, certificate path 000010000000000
noncomputable def witness159 : Leaf where
  outer := false
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1925800473615482899) 401468999209469999) (raw (-1233572979714888271) 490399535027960999) (raw (-65391631) 479114) (raw (-65391631) 479114) (raw 240422368103 692321174))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-3383033) 1083749) (raw (-3383033) 1083749) (raw (-138257456) 83845124) (raw (-138257456) 83845124) (raw 117511131469 121156205624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000010000000001
noncomputable def witness160 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1125123517617474887827043) 77114165368154997599999) (raw 3181816928565829 3822608159999) (raw (-19726741) 589679) (raw (-19726741) 589679) (raw 2762806913 53255474))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-896102393) 212414999) (raw (-451291) 264599) (raw (-4865249) 10319399) (raw (-4865249) 10319399) (raw 1173707104 9319708124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000000001
noncomputable def witness161 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 23167500026848 65526890624) (raw 3119112881796829 3822608159999) (raw (-1953617) 29483) (raw (-1953617) 29483) (raw 1634761 36854))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw (-1) 12249), (raw (-1) 12249)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-344062) 165374) (raw (-344062) 165374) (raw (-10917961) 12899249) (raw (-10917961) 12899249) (raw 673646 6449624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000010000000100
noncomputable def witness162 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-3723341690700146711230159) 385570826840774987999999) (raw (-404260321994357067506179) 73590580225133397562499) (raw (-650722) 36854) (raw 5776439 409499) (raw 15816992288 266277374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-982951757) 265518749) (raw (-982951757) 265518749) (raw (-1876382) 6449624) (raw 2582339 35831249) (raw 13740028763 93197081249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000010000000101
noncomputable def witness163 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-63108298949568489810971431) 3470137441566974891999999) (raw 3116787082605829 3822608159999) (raw (-19724401) 589679) (raw (-2320039) 204749) (raw 13814105948 266277374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-7269268417) 1593112499) (raw (-554179) 264599) (raw (-4864781) 10319399) (raw (-3917089) 35831249) (raw 11737142423 93197081249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000000011
noncomputable def witness164 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 88211051216767 262107562499) (raw 3054083035836829 3822608159999) (raw (-488375) 7370) (raw (-8819467) 204749) (raw 40869272 921374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-2) 55124), (raw (-2) 55124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-408367) 165374) (raw (-408367) 165374) (raw (-5458688) 6449624) (raw (-10416517) 35831249) (raw 33682547 322481249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100000010
noncomputable def witness165 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1493454738382334053483523) 77114165368154997599999) (raw (-817046310087598994242009) 293526598495614849728999) (raw 2328247 409499) (raw 2328247 409499) (raw 195161405303 3461605874))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 174), (raw (-1467) 3124), (raw 20981 21874)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-620134777) 132759374) (raw (-213072997) 67076099) (raw (-865853) 71662499) (raw (-865853) 71662499) (raw 84080439739 605781028124))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100000011
noncomputable def witness166 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 41876051163071 131053781249) (raw 2989053189876829 3822608159999) (raw (-11758531) 272999) (raw (-11758531) 272999) (raw 13623173 307124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 104), (raw 2041 18374), (raw 14291 18374)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-472672) 165374) (raw (-472672) 165374) (raw (-13887931) 47774999) (raw (-13887931) 47774999) (raw 5613799 53746874))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000001
noncomputable def witness167 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1036098420329500241239567) 78464521404306666719999) (raw 1165024958395387 318550679999) (raw (-61151443) 818999) (raw (-61151443) 818999) (raw 50476994 1711124))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-390886441) 95822999) (raw (-15491011) 11024999) (raw (-67539643) 143324999) (raw (-67539643) 143324999) (raw 5304317 85556249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100001
noncomputable def witness168 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1023110913431869 621291999999) (raw 128285884071043 35394519999) (raw (-12766227) 90999) (raw (-12766227) 90999) (raw 39621 11374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw (-1) 48999), (raw (-1) 48999)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-2180579) 1224999) (raw (-2180579) 1224999) (raw (-13476027) 15924999) (raw (-13476027) 15924999) (raw (-12276) 1990624))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000100000
noncomputable def witness169 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-18993248208641471747167994948987) 1605591646591228792224674399999) (raw (-418751950604611518005205925171) 61289087582380619660539522499) (raw (-16266178) 921374) (raw 2929571551 95822999) (raw 12653668219 213021899))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 34), (raw 6121 12249), (raw 6121 12249)⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 4 104), (raw 2039 18374), (raw 4763 6124)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-953916891131) 242312411249) (raw (-953916891131) 242312411249) (raw (-46905806) 161240624) (raw 2182152151 16769024999) (raw 10992097399 74557664999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000100001
noncomputable def witness170 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-680856559212648729165175637963) 32767176461045485555605599999) (raw 3051381892930309 3822608159999) (raw (-493080073) 14741999) (raw 255221561 13688999) (raw 11051359147 213021899))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 104), (raw (-55189) 440999), (raw 385811 440999)⟩ ⟨(raw 4 314), (raw (-59040227) 83845124), (raw 82851523 83845124)⟩ ⟨(raw 4 594), (raw (-7462887) 8850624), (raw 8822263 8850624)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-332151669691) 69232117499) (raw (-82207607) 33074999) (raw (-608067673) 1289924999) (raw 148447361 2395574999) (raw 9389788327 74557664999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100010001
noncomputable def witness171 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 83726365859767 262107562499) (raw 2988677846161309 3822608159999) (raw (-61045003) 921374) (raw 2306159 409499) (raw 1307827 29483))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-42877) 153124), (raw 140873 153124)⟩ ⟨(raw 2 314), (raw (-95959) 165374), (raw 161291 165374)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-2) 153124), (raw (-2) 153124)⟩ ⟨(raw 2 314), (raw (-2) 496124), (raw (-2) 496124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-11826079) 4134374) (raw (-11826079) 4134374) (raw (-136463456) 161240624) (raw (-887941) 143324999) (raw 5389259 51596999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000010001001
noncomputable def witness172 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1012863899699491041458156647) 96119038720275666731999999) (raw (-443103139059769801037736769) 73381649623903712432249999) (raw (-411401) 45499) (raw 16732831 818999) (raw 2556431719 47911499))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-63699904549) 16769024999) (raw (-63699904549) 16769024999) (raw (-766301) 7962499) (raw 10344631 143324999) (raw 2182722019 16769024999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 00001000101
noncomputable def witness173 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1605328952051234705773664647) 96119038720275666731999999) (raw 1154185702667887 318550679999) (raw (-30574909) 409499) (raw (-12460697) 409499) (raw 1413372563 47911499))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-37089892337) 8384512499) (raw (-9889193) 5512499) (raw (-33769009) 71662499) (raw (-15654797) 143324999) (raw 1039662863 16769024999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100011
noncomputable def witness174 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 1001970343681869 621291999999) (raw 127081522323543 35394519999) (raw (-57447209) 409499) (raw (-307681) 3275) (raw 101903 29249))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-1) 110249), (raw (-1) 110249)⟩ ⟨(raw 1 174), (raw (-1) 306249), (raw (-1) 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-1328477) 612499) (raw (-1328477) 612499) (raw (-60641309) 71662499) (raw (-1666169) 5732999) (raw (-126247) 20474999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100100
noncomputable def witness175 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1329679537760326395949937767) 96119038720275666731999999) (raw (-147743479057705888816698139) 18345412405975928108062499) (raw 66933599 3275999) (raw 66933599 3275999) (raw 51128969 958229))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 34), (raw 3062 6124), (raw 3062 6124)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw (-1) 195999), (raw (-1) 195999)⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-8684320256) 2096128124) (raw (-8684320256) 2096128124) (raw 41380799 573299999) (raw 41380799 573299999) (raw 1746191 13415219))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000100101
noncomputable def witness176 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-1965115074992792116212449767) 96119038720275666731999999) (raw 1143346446940387 318550679999) (raw (-49840513) 1637999) (raw (-49840513) 1637999) (raw 706694647 23955749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 2 104), (raw (-55141) 440999), (raw 385859 440999)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 174), (raw (-71877) 153124), (raw 146873 153124)⟩ ⟨(raw 2 314), (raw (-59039213) 83845124), (raw 82852537 83845124)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw (-1) 195999), (raw (-1) 195999)⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-79954442173) 16769024999) (raw (-24065761) 11024999) (raw (-62616913) 573299999) (raw (-62616913) 573299999) (raw 519839797 8384512499))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000010011
noncomputable def witness177 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 980829773931869 621291999999) (raw 125877160576043 35394519999) (raw (-6153529) 65519) (raw (-6153529) 65519) (raw 356732 102374))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 69), (raw 24499 48999), (raw 24499 48999)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 104), (raw 1361 12249), (raw 28583 36749)⟩ ⟨(raw 1 174), (raw (-85751) 306249), (raw 281749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw (-1) 195999), (raw (-1) 195999)⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-3133329) 1224999) (raw (-3133329) 1224999) (raw (-1332917) 4586399) (raw (-1332917) 4586399) (raw (-441793) 71662499))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 0000101
noncomputable def witness178 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw (-50602503254224754479) 4616453668427999999) (raw 608285038388899 39818834999) (raw (-5146969) 32759) (raw (-5146969) 32759) (raw (-14054393) 204749))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 104), (raw (-55129) 440999), (raw 385871 440999)⟩ ⟨(raw 1 104), (raw (-55129) 440999), (raw 385871 440999)⟩ ⟨(raw 1 104), (raw (-55129) 440999), (raw 385871 440999)⟩ ⟨(raw 1 174), (raw (-143751) 306249), (raw 293749 306249)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 209), (raw 16333 146999), (raw 38111 48999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw (-1) 195999), (raw (-1) 195999)⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-14128237) 3674999) (raw (-894269) 881999) (raw (-5402497) 11465999) (raw (-5402497) 11465999) (raw (-15651443) 143324999))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
-- outer, certificate path 000011
noncomputable def witness179 : Leaf where
  outer := true
  field := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))), (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))⟩
  dist := []
  dip := []
  quad := []
  support := (vec (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle) (vec .triangle .triangle .triangle .triangle .triangle))
  lower := (vec (raw 13120907093037607 1863875999999) (raw 807562606658657 53091779999) (raw (-18893347) 65519) (raw (-18893347) 65519) (raw (-160217) 818))
  line := (vec (vec ⟨0,0,0⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 209), (raw 16333 146999), (raw 38111 48999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 139), (raw 97999 195999), (raw 97999 195999)⟩ ⟨(raw 1 209), (raw 16333 146999), (raw 38111 48999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 139), (raw (-1) 195999), (raw (-1) 195999)⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨(raw 1 209), (raw (-1) 440999), (raw (-1) 440999)⟩) (vec ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨0,0,0⟩))
  g := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  B := (vec (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)) (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)))
  slope := (vec (raw (-816677) 587999) (raw (-816677) 587999) (raw (-19404403) 22931999) (raw (-19404403) 22931999) (raw (-416513) 1433249))
  quadCoeff := (vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q))
noncomputable def tree25 : MixedTree :=
  (.split 0 (raw 175 0)
    (.split 1 (raw 175 0)
      (.split 2 (raw 175 0)
        (.split 3 (raw 175 0)
          (.split 0 (raw 175 1)
            (.split 1 (raw 175 1)
              (.split 2 (raw 175 1)
                (.split 3 (raw 175 1)
                  (.split 0 (raw 175 3)
                    (.split 1 (raw 175 3)
                      (.leaf (.triangle witness159))
                      (.leaf (.outer witness160)))
                    (.leaf (.outer witness161)))
                  (.split 0 (raw 175 3)
                    (.split 1 (raw 175 3)
                      (.leaf (.outer witness162))
                      (.leaf (.outer witness163)))
                    (.leaf (.outer witness164))))
                (.split 0 (raw 175 3)
                  (.leaf (.outer witness165))
                  (.leaf (.outer witness166))))
              (.leaf (.outer witness167)))
            (.leaf (.outer witness168)))
          (.split 0 (raw 175 1)
            (.split 1 (raw 175 1)
              (.split 2 (raw 175 1)
                (.split 0 (raw 175 3)
                  (.split 1 (raw 175 3)
                    (.leaf (.outer witness169))
                    (.leaf (.outer witness170)))
                  (.leaf (.outer witness171)))
                (.leaf (.outer witness172)))
              (.leaf (.outer witness173)))
            (.leaf (.outer witness174))))
        (.split 0 (raw 175 1)
          (.split 1 (raw 175 1)
            (.leaf (.outer witness175))
            (.leaf (.outer witness176)))
          (.leaf (.outer witness177))))
      (.leaf (.outer witness178)))
    (.leaf (.outer witness179)))
theorem ok25 : checkMixedTreeAt box25 tree25 = true := by decide +kernel

end AtomicIonization.Unconditional.Li5Cert.Shard31
