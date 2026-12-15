import Conjectures.CoupledCluster.CCBeH2RHFContraction

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Precise

open CCBeH2Integrals.Sym

set_option maxHeartbeats 24000000
set_option exponentiation.threshold 60000

def coarse (p : PolyEnv) (e : ℤ) := { TM.row p.coeff with e := e }
def col (i j : AO) := coarse (cEnv i j) (3*D/1000000+1)
def ch (i j : AO) := coarse (Bank.coreEnv i j) (D/10000000+1)
def cg (i j k l : AO) := coarse (Bank.eriEnv i j k l) (D/10000000+1)
def ck (i j k l : AO) := (cg i j k l).sub ((cg i k l j).mul (TM.rat (1/2)))

def contract (p : AO) (f : AO → TM) :=
  total fun i => if irrep i = irrep p then (col i p).mul (f i) else TM.exact 0

abbrev T4 := AO → AO → AO → AO → TM
def step (u : T4) (p q r s : AO) := contract p (u q r s)
def transformed (p q r s : AO) : TM :=
  Series.memo (compact (step (step (step (step ck))) p q r s)) id
def transformedH (p q : AO) : TM :=
  (contract q fun j => contract p fun i => ch i j).tighten

def yModel (i j : AO) :=
  if irrep i = irrep j then
    enlarge (TM.exact (if i = j then D else 0)) (3*D/2500+1)
  else TM.exact 0
def plusY (i j : AO) := (TM.exact (if i = j then D else 0)).add (yModel i j)

def sModel (b i j : AO) :=
  let p := rotationPair b
  if (i,j) = p then TM.exact D else if (j,i) = p then TM.exact (-(D:ℤ)) else TM.exact 0

def dY (b i j : AO) :=
  Series.memo ((TM.rat (-1/2)).mul (total fun k =>
    (total fun l => (plusY i l).mul (sModel b l k)).mul (plusY k j))) id

structure Jet where
  val : TM
  slope : TM
namespace Jet
def fixed (a : TM) : Jet := ⟨a,TM.exact 0⟩
def add (a b : Jet) : Jet := ⟨a.val.add b.val,a.slope.add b.slope⟩
def mul (a b : Jet) : Jet := ⟨a.val.mul b.val,(a.slope.mul b.val).add (a.val.mul b.slope)⟩
def scale (a : Jet) (b : TM) : Jet := ⟨a.val.mul b,a.slope.mul b⟩
def sum (f : AO → Jet) : Jet := ⟨total fun i => (f i).val,total fun i => (f i).slope⟩
def store (a : Jet) := mk (Series.memo a.val.tighten id) (Series.memo a.slope id)
end Jet

def rotation (b i j : AO) : Jet := ⟨yModel i j,dY b i j⟩
def variation (b i j : AO) :=
  let v := fun a => (rotation b i (occupied a)).mul (rotation b j (occupied a))
  ((((v 0).add (v 1)).add (v 2)).scale (TM.rat 2)).store

def field (b i j : AO) :=
  ((Jet.fixed (transformedH i j)).add (Jet.sum fun k => Jet.sum fun l =>
    if irrep k = irrep l then (variation b k l).scale (transformed i j k l)
    else Jet.fixed (TM.exact 0))).store

def output (b p q : AO) := Jet.sum fun j =>
  if irrep j = irrep q then
    (Jet.sum fun i => if irrep i = irrep p then (rotation b i p).mul (field b i j)
      else Jet.fixed (TM.exact 0)).mul (rotation b j q)
  else Jet.fixed (TM.exact 0)

def jac (a b : AO) :=
  let p := rotationPair a
  Series.memo (output b p.1 p.2).slope id

-- Low-degree representatives of the directional derivatives.
def jacRows : AO → AO → List ℤ := ![
  ![Bank.readRow 0x800000f105f5f3806abe80000b094a0e68ea290a80001f4991a0c3e03e9c80001b33c39dab0a03007ffec6ff4c0b72ec68f87ff92c6d91ab667400547ff4fe57469ad57422b68818d06221000d45cada, Bank.readRow 0x7fffffd4af23188d85e27fffffe8649eca482e9a8000020d1d24dbd505a680000a1996ee56517f4c80002d167deec8d472a87fffe862ef6e9310fc7a7ffb4a665a1b1c68e4fc7ffa90b20a15a6508e72, Bank.readRow 0x800000568afdf732e25e800005ae32dc38900a96800007d45c634c3fb2aa7ffff2f718cf3afd3d147fff9b5bf54290e5062e7ffe10507fc91a323f3280007ec890492be8bdb2802d722426def8a804c2, Bank.readRow 0x80000032315b0962e5a6800000c7b71db27bfb0280000044d1e47c1d21607ffffada913cd6fba2b67ffff2feabf954fdd39e7ffff5e414ca4a76561080007a719ff1f9fe40fc800148df4c74ff6aeb82, Bank.readRow 0x7fffffdde8370e6b2b107fffffeaf6812bee7bb880000066059429b8e8968000004c3398b66c61d680000c6083473c9ffa0a7ffff7209249c03b35fa7ffeac3d4c87367eec6e8008041049db2b0d8c1e, Bank.readRow 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000, Bank.readRow 0x7fffff9f371c143b0f54800000c377f7fa389ff8800006a885846003818880000ce989a3bc524cdc7fffef9876da174ac6807fff4126de6b792da1207ffc6033e1dcdd9f10b8800db0273b5b40f42dac],
  ![Bank.readRow 0x80000017971394b1d34280000011e1ad0828b0767ffffff1ab1d2f018a047ffffff49847a02c8d2c80000002d5722cabad32800000024c185802edee7fffffffe960c4d66da27fffffffed99346c672e, Bank.readRow 0x8000014de9fe5e595f62800003142e07c0e0b4087ffffffdc77908ab71bc7fffefe4d08af0457b9c7fff951fdfaf36a3670e7fff5d60dd7b83330298800077e4b2fd4b43c00e884b8c390dcd72b9af58, Bank.readRow 0x7ffffff01de8ff15661a7ffffe6987e44fa71e0e7ffffa907a3e9f81ab727ffffb1d40be35ea2fe0800021df4e3c50ac94988001603667af387b19d48003f5d38344419b7bd47fe12132303893a7cbe4, Bank.readRow 0x7fffffb633efae95d0f47fffff763e1ef0efb88880000016c342f299fd8080000b556c8e3759dc5a8000257f196f750a22f280000b92bd8f1fb19b727ffc6c4c56654b76b6968003f5f9c39ff2784f06, Bank.readRow 0x800000114abcd42d3fcc800001628ecc24c9ad24800003c3be3791a252187fffff620336ee74eb9c7fffdb45ad82408972047fff4d20fa29b9f9b0487fff29af1f3e52ab8cd0800ea47adfed391e0264, Bank.readRow 0x7ffffff79d611ddd8ab08000002a1d0b7b6b0898800000050b292f2305ca7fffffe55003ec951d827fffffff01c21104a28a800000055deda55582228000000007ec06b0c4ee7fffffffd5056626e8d2, Bank.readRow 0x8000008d9ee4c5ccad10800001313ea15a6684147ffffe8dcf99d2269b247fffedd3017e8a2b81687fffc281b9407d8538e07fffccee3fb1c2b9431c80030250482a32b142548008d9e7597d33e1be74],
  ![Bank.readRow 0x80000005f2d20b06ffe0800001a93bdcf7b825e87ffffffd6dbc9b3fd8667ffffefa8f6ea71046a6800000006c97278c595880000033f11cc8932a907ffffffffcbd60805a687ffffffe60fa7b86f6f8, Bank.readRow 0x7ffffff01de8ff1566027ffffe6987e44fa71df27ffffa907a3e9f81ab807ffffb1d40be35ea2fe2800021df4e3c50ac94968001603667af387b19ca8003f5d38344419b7bc47fe12132303893a7cbc6, Bank.readRow 0x7ffffdad000667ff5e4a7ffffefe616ddd5cd62680002cff4bb95fce151e800017d16fe839668868800094c6ea6942d5642c80018c209e4b163f0a5a7fba48f509528042d560892b3a15d3e00a75718e, Bank.readRow 0x7fffffbb0830444dba807fffff6d84cccabe87e88000023683efd944257480000c6df86b3d51f7b8800017451af2f8a192147fffa0fcec2560d580007ffc437ab42f4d05f6e48007ea61ed84614a283c, Bank.readRow 0x8000001b46726685e5c08000009c8848116148287fffff7038c4b798565c7ffffc6a6a09878ab35e7ffff026cb40b70536067fffe3bcd05065035a728000a0a370b8e2801296800679834fc6226dcc66, Bank.readRow 0x7ffffff427ce361077727fffffe7dc710860415a800000075b79fb24c3d48000000f7e1cc93cb2c67ffffffe88417fb7ff7a7ffffffcdeb43444a71c800000000bbc8891f8b08000000019164aa01616, Bank.readRow 0x7fffff8e5860b8b984c87ffffd9de3c0781552b07ffffbe83dfa8ecc4abc8000090607dd9f0de8c08000380c13387af740b88000d461a2ff2f7b959480019ccfa0780385d87c7febe281c4ccecc670ec],
  ![Bank.readRow 0x7ffffff427ce361077727fffffe7dc710860415a800000075b79fb24c3d48000000f7e1cc93cb2c67ffffffe88417fb7ff7a7ffffffcdeb43444a71c800000000bbc8891f8b08000000019164aa01616, Bank.readRow 0x7fffffb633efae95d0e67fffff763e1ef0efb89a80000016c342f299fd7e80000b556c8e3759dc4e8000257f196f750a22e880000b92bd8f1fb19b707ffc6c4c56654b76b6888003f5f9c39ff2784ef8, Bank.readRow 0x7fffffbb0830444dba6c7fffff6d84cccabe87c88000023683efd944256480000c6df86b3d51f7b0800017451af2f8a192047fffa0fcec2560d580007ffc437ab42f4d05f6d48007ea61ed84614a2830, Bank.readRow 0x8000015cef5cd1a306fc7ffff779ed033cc65e027fffd8620e61f68f2c107fffcc1e2856a15650208000caf9795533e59db28006720784e6ffad5220800b3cb210d9d74bae0c80af320452add6281106, Bank.readRow 0x7fffff530b9b1fd6e7ea7ffffac078c043711b9e7ffff428cdd937b1db6680000cba801ff098de908000a12a318a99d0d5ec80021c72953425e171ec80019b8038f9c553bde47fe7949fbaab1e60e6b8, Bank.readRow 0x80000005f2d20b06ffe0800001a93bdcf7b825e87ffffffd6dbc9b3fd8667ffffefa8f6ea71046a6800000006c97278c595880000033f11cc8932a907ffffffffcbd60805a687ffffffe60fa7b86f6f8, Bank.readRow 0x7fffff805c80c59c03207ffffbfb48c6ec1507987ffff31f27aa59e6b64c80000903618fdd055f8880010273bddb03357d9880033d4080e42415c7e87ffe581aeda78f778dcc7fbedf92b330d33efb60],
  ![Bank.readRow 0x80000008629ee22275507fffffd5e2f48494f7687ffffffaf4d6d0dcfa368000001aaffc136ae27e80000000fe3deefb5d767ffffffaa2125aaa7dde7ffffffff813f94f3b12800000002afa99d9172e, Bank.readRow 0x800000114abcd42d3fe4800001628ecc24c9ad50800003c3be3791a252387fffff620336ee74ebc47fffdb45ad82408972207fff4d20fa29b9f9b05c7fff29af1f3e52ab8cd8800ea47adfed391e0278, Bank.readRow 0x8000001b46726685e5be8000009c8848116148267fffff7038c4b798564e7ffffc6a6a09878ab3467ffff026cb40b70536087fffe3bcd05065035a6c8000a0a370b8e2801268800679834fc6226dcc68, Bank.readRow 0x7fffff530b9b1fd6e7d27ffffac078c043711b8a7ffff428cdd937b1db5c80000cba801ff098de868000a12a318a99d0d5ee80021c72953425e171ee80019b8038f9c553bdd47fe7949fbaab1e60e696, Bank.readRow 0x7ffffe9a721675b3257c800000513c609d93931c80001bd8d22c81915ec27fffcc8eeab3fe64e8288000c4c91ca61da953608006dedca384180543ba7fd15ad00a13a43435ce81a832846e7175a0f3f0, Bank.readRow 0x7fffffe868ec6b4e2cbe7fffffee1e52f7d74f8a8000000e54e2d0fe75fc8000000b67b85fd372d47ffffffd2a8dd35452ce7ffffffdb3e7a7fd121280000000169f3b29925e800000001266cb9398d2, Bank.readRow 0x8000034edd5deeeadf1080001874aa4eefe5c1a480003018d9fd1e26c0dc7fffc601ae3825e00df87ffd5f604a4670bb15487ff7fc251b3f5c71a9608008f1b004e11ceb901c806218ef5000d028c0e0],
  ![Bank.readRow 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000, Bank.readRow 0x80000045e97f1da65c607fffffc56d36d49c2ea47ffffdb97be91b29ca0a7ffff71d0dd716473ce27ffff95a17f072d7951a8000171d784d4418e8de8001a6fa31ed6168030e7fff529da5ad8d9d5baa, Bank.readRow 0x7ffffff28555589ebcaa7ffffea4b046359fe8ac7ffffa9d2a6c504451547ffff4bfabc46ae9a5b4800029baf8b20604b26e8000c1b65456d127376880034038425149dbcb8680169fa7962e709d83c2, Bank.readRow 0x7fffffc1d9c0fbe955548000013af6ceb34752f080000e2c7e8736f4a39680000b3e30ebec3afbf67fffa9b39a91b5d28a407ffd0e5707bed41ac6cc7ffd024c0466ca0dd9a8802f9b6a4db06c1287c4, Bank.readRow 0x8000008c3db9d1295fce7ffffd165a62fe621f7a7ffff1a625883b7a23b27fffef17d685a0bf4d9880005a2fcd8025feaff08001fc0ee59b7ca530e6800105026303f2cf395c7febc0e5b136ef194326, Bank.readRow 0x7ffffd60e6168f3c89947ffffb7a020eca4c043e80001ec8b58066835a9a7ffff3d360d68341087880011313072d845562d2800414c6aa5df310a4027fc339d992f4acce349280f1eb8a414c59850cfa, Bank.readRow 0x7fffff6d217fbbaf9fc07ffff92df44a336f52887fffec29f8919960fef4800011ddf1a7081c745c80011b17763a8b2616cc8004e076a72329d9ee8c7ffc8f5a339e4cf9cd407fb51cd15d95dd0be340],
  ![Bank.readRow 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000, Bank.readRow 0x8000008d9ee4c5ccad1c800001313ea15a66841c7ffffe8dcf99d2269b287fffedd3017e8a2b81747fffc281b9407d8538f07fffccee3fb1c2b9431c80030250482a32b142608008d9e7597d33e1be74, Bank.readRow 0x7fffff8e5860b8b984c07ffffd9de3c0781552a87ffffbe83dfa8ecc4ab88000090607dd9f0de8c08000380c13387af740bc8000d461a2ff2f7b959880019ccfa0780385d8807febe281c4ccecc670f8, Bank.readRow 0x7fffff805c80c59c032c7ffffbfb48c6ec1507987ffff31f27aa59e6b64c80000903618fdd055f9480010273bddb03357d9c80033d4080e42415c7f47ffe581aeda78f778dd47fbedf92b330d33efb70, Bank.readRow 0x8000034edd5deeeadf1480001874aa4eefe5c19c80003018d9fd1e26c0d47fffc601ae3825e00dec7ffd5f604a4670bb15447ff7fc251b3f5c71a96c8008f1b004e11ceb9020806218ef5000d028c0e4, Bank.readRow 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000, Bank.readRow 0x80000166e4fd2efe9bbc80001935b2b9e2a0348480004a344dfed2760e2a8000357a679616a74fd27ffe59376f8a744b6a347ffe0a279b61cf0ae6b67fe4aa3b7456b43ecd70811bf1e57143bdaf4f70]]

def jacError : AO → AO → ℤ := ![
  ![77058, 14987, 18284, 13614, 16549, 285, 3721],
  ![20657, 71222, 16344, 15202, 3803, 11862, 3615],
  ![23195, 15586, 76080, 2935, 17553, 11131, 3430],
  ![21945, 19762, 2927, 33933, 10043, 7502, 4659],
  ![25280, 3801, 22205, 9193, 40478, 5262, 5181],
  ![5453, 20276, 20389, 11667, 10585, 33585, 4527],
  ![6905, 3730, 3681, 4412, 5068, 536, 33710]]

def jacBudget (a b : AO) := jacError a b * D / 1000000
def approxJac (a b : AO) := { TM.row (jacRows a b) with e := jacBudget a b }
def jacOK (a b : AO) :=
  let r := (jac a b).sub (TM.row (jacRows a b))
  r.tighten.ok && decide (r.rad ≤ jacBudget a b)

end Precise
end
end W4_CoupledCluster.CCBeH2RHFBranch
