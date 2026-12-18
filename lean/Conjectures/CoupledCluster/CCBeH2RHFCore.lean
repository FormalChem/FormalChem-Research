import Conjectures.CoupledCluster.CCBeH2IntegralEnvelopes

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

abbrev V := E 7
abbrev Col := AO → ℝ

-- BEGIN REFERENCE
def qEnv : AO → AO → PolyEnv := ![
  ![⟨Bank.readRow 0x7ffffffff63e48e4f5188000000023b26d5629668000000145a3acb068ff80000004119668920b8f7fffffff1cc9940ef5b67fffffbe550c20bd5fec7fffff14d18023bf834880ffe32d1a9f29980000, []⟩, ⟨Bank.readRow 0x80000004347d231358b67fffffefd9a289b6373b7fffff77e14632b1d7687fffff0ed3672d2023f08000034cc5726f00e240800016d9bbf1ec3736008000a4d3a8f10bdb48007ffbfcac86cd24248000, []⟩, ⟨Bank.readRow 0x7fffffffbd28429f51998000000a85dc13bf8dc080000050636bf2d164fc80000131069c0cb12bc07fffff4eb404b65a0ab87ffff1ac4f2b8cb43d807fff71978b560d8a38007ff9f988964307220000, []⟩, ⟨Bank.readRow 0x800000146ca1c7c70d5080000029818c805c697e7fffffb6f9f34ac168f87ffffe10ac239dfbe5407ffffab69069cd0738807ffff648959806df1a80800010d4dc556a77bf0080024949cc28b498a000, []⟩, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![⟨Bank.readRow 0x80000001fcbac4ac584c7fffffff1c94fcd0d5547fffffdbb906ab0c0f367fffff61414b1fd830507fffffb4916884f322d88000097f4b182568508080001ec83e4c59e5e10080077d63146c325e4000, []⟩, ⟨Bank.readRow 0x7ffffec77d43d5a8e2508000006f4c1059c0bc088000131505dcc9eeb800800036d9a2f8479468007fffc034cb01a66bae007ffbf59270eb278d40007feaa0ff404980c9000080a7f17699dde8f00000, []⟩, ⟨Bank.readRow 0x800000b61f0b21b34648800001107ccc96487f207ffff715ad1ce637cc807fffc9c5dc368ee220007fffdf38980b3bfe76008002074547a4a0be60008012b76d08c6e582000080b7c52ecbec6b480000, []⟩, ⟨Bank.readRow 0x7ffffe15f78e6f4a1cc07ffff9d8b731cd6582c07ffffdd544db72d8e800800027817cd9368c04008000ec55c31c3df160008001b5705b6b3b4620007ffd7ce3fb163837c0007fc4cf4fb880144e0000, []⟩, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![⟨Bank.readRow 0x80000005f75e513afbc87ffffffcad1ab29544287fffffb3f8203276c3107fffff312534214f7ce08000001d0a325685625880000e2d5f6fc087e00080001c577ca9fb7e2f007fff609b9db06190b800, []⟩, ⟨Bank.readRow 0x8000008237407cf05780800005fcb59770e2a74080000c99a705d2f1ab807fffe247957b2b777d007fff50511f95e72298007ffce3b4484f6d6660007ffe5e54000cae3460008089ce361329dd480000, []⟩, ⟨Bank.readRow 0x7fffffb6da9f17c776d87ffffc6f03780f276d007ffff0206d8e8385f5007fffe361537f5643050080008ff0d42e3a0480008004d0a93b06861f00008017027d5a63057400007f56eccb2b6bf3300000, []⟩, ⟨Bank.readRow 0x7ffffe932a1c9bbc64b08000018ab517eb019580800015e00559130dec0080003b0477b5382588008000504259bbe1e4d4007ffc3adcf93cd349a0007fe14a9e5cf970b100007f79fd3d9f7394a80000, []⟩, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![⟨Bank.readRow 0x7ffffffd0cf90a369ba8800000011a4750871de38000002bae0dfa760cec800000786526537f0f947fffff83a002edcb2228800000dc83363ff9c1707fffeb53ae2bc404ba007ffeed6fc0c94be8a000, []⟩, ⟨Bank.readRow 0x800001cd4af0248a32c080000138d3ec6de880d07fffee0c789b02240d007fffbfcc51dce2402c007fff97e95457a430b00080038c23164891f8c000801c319c7e3d1557000080875e52aeb9c4880000, []⟩, ⟨Bank.readRow 0x8000002d4f07046e2c3880000137e83a1f8d4b308000009bc14c50b38b08800002fd25cfb60bafc0800075e5f8580d845c0080008d06b3adde30b8007ff8044554d5871ec0007fc7f2aef9cd493a0000, []⟩, ⟨Bank.readRow 0x7fffffdebff18173feb6800004cd739d3960ba8080001494a649a37fbb008000169df42b7ff201007fff6df4c44269f648007ffad4e262bef1e400007febaff985fa6739000080d1ecbd4f8c9c300000, []⟩, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, ⟨Bank.readRow 0x8000012dd007e7e7a100800001891487c3483dc07ffff5b02c10fe5ab6007fffc803d121cc0140007fffbf96830a30240c008002b333aece3d77e0008007d27e02ce3cf0800080e2f55e33753c700000, []⟩, ⟨Bank.readRow 0x80000071f3b2999f70587ffffbf5a3476584e1007fffe87095d4847f5b007fffd4b3db608e416a0080008102408176d4480080066199b1fd97120000800efd8953c5a3d900007f8991b75f2cdd500000, []⟩, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, ⟨Bank.readRow 0x7fffff8e0c4d66608fa88000040a5cb89a7b1f008000178f6a2b7b80a50080002b4c249f71be96007fff7efdbf7e892bb8007ff99e664e0268ee00007ff10276ac3a5c27000080766e48a0d322b00000, []⟩, ⟨Bank.readRow 0x8000012dd007e7e7a100800001891487c3483dc07ffff5b02c10fe5ab6007fffc803d121cc0140007fffbf96830a30240c008002b333aece3d77e0008007d27e02ce3cf0800080e2f55e33753c700000, []⟩, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, ⟨Bank.readRow 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000, []⟩]]
def gramQuot : AO → AO → List ℤ := ![
  ![Bank.readRow 0x8000000000000000000080000000000000607dbb7fffffffffffff9c95f97ffffffffffff6a0c7947fffffffffffe6aadf3f8000000000004845e4b180000000000300e5b26680000000000686c118ff, Bank.readRow 0x800000000000000000007ffffffffffff6966d1680000000000044bb8b5c800000000001bc155db37ffffffffffffdfdc2d07fffffffffdf902d00607fffffffff6328aa28cb7fffffffff1cca1d5286, Bank.readRow 0x800000000000000000007ffffffffffffe5fc59f7fffffffffffd3829a1c7fffffffffff38192adf7fffffffffffdda0de848000000000142d72e1678000000000858392d9158000000001a9e3ca7192, Bank.readRow 0x800000000000000000007fffffffffffe8258a1d7fffffffffffea360422800000000001b7192f6280000000000952d13490800000000011f17407257fffffffff847773ef307ffffffffcfbe56c79ba, [], [], []],
  ![Bank.readRow 0x800000000000000000007ffffffffffff6966d1680000000000044bb8b5c800000000001bc155db37ffffffffffffdfdc2d07fffffffffdf902d00607fffffffff6328aa28cb7fffffffff1cca1d5286, Bank.readRow 0x80000000000000000000800000000009fe0780ac800000000012dcbb0fe97fffffffff9a15e7f4bd7ffffffffe05f18e734d7fffffffff049bdc2310800000002c9721ff93928000000114cdd616068c, Bank.readRow 0x800000000000000000007ffffffffffe9c37bc177ffffffffffbcb987bed7fffffffffebd510512b7fffffffff9091627f347ffffffffe7c98b9b77d7ffffffffdb7b35a70a88000000009e6df9db641, Bank.readRow 0x80000000000000000000800000000002c219f8a480000000000ed920fb0580000000001ba8fc42c77fffffffffa3c8a7d9a97ffffffffbe16e6de4717ffffffff46bff52fe6680000000005dcfde2d61, [], [], []],
  ![Bank.readRow 0x800000000000000000007ffffffffffffe5fc59f7fffffffffffd3829a1c7fffffffffff38192adf7fffffffffffdda0de848000000000142d72e1678000000000858392d9158000000001a9e3ca7192, Bank.readRow 0x800000000000000000007ffffffffffe9c37bc177ffffffffffbcb987bed7fffffffffebd510512b7fffffffff9091627f347ffffffffe7c98b9b77d7ffffffffdb7b35a70a88000000009e6df9db641, Bank.readRow 0x800000000000000000008000000000013cf6e144800000000007f7a1c55180000000001a5a84932c800000000057f1570c408000000002dcd39bd33d8000000009abf3365b627fffffffe0f8511e66cd, Bank.readRow 0x800000000000000000007ffffffffffe0b71f4b27ffffffffffdd7efd2d7800000000036ad5a48b580000000010ef98176f67ffffffffef25821325b7fffffffe7d941f6c08a7fffffff7dd01980b62f, [], [], []],
  ![Bank.readRow 0x800000000000000000007fffffffffffe8258a1d7fffffffffffea360422800000000001b7192f6280000000000952d13490800000000011f17407257fffffffff847773ef307ffffffffcfbe56c79ba, Bank.readRow 0x80000000000000000000800000000002c219f8a480000000000ed920fb0580000000001ba8fc42c77fffffffffa3c8a7d9a97ffffffffbe16e6de4717ffffffff46bff52fe6680000000005dcfde2d61, Bank.readRow 0x800000000000000000007ffffffffffe0b71f4b27ffffffffffdd7efd2d7800000000036ad5a48b580000000010ef98176f67ffffffffef25821325b7fffffffe7d941f6c08a7fffffff7dd01980b62f, Bank.readRow 0x8000000000000000000080000000000b6fcfff05800000000023e208f24480000000001ea5c52c24800000000003e618cb287ffffffffe04a2656a3880000000054a55fc750280000000340fdb174008, [], [], []],
  ![[], [], [], [], Bank.readRow 0x800000000000000000008000000000032d17ce998000000000000c03ed487fffffffffd1240ec98d7fffffffffe86e5f85108000000005e30199f52480000000272dfeb378e77ffffffff70d9b244fc1, [], []],
  ![[], [], [], [], [], Bank.readRow 0x800000000000000000008000000000032d17ce998000000000000c03ed487fffffffffd1240ec98d7fffffffffe86e5f85108000000005e30199f52480000000272dfeb378e77ffffffff70d9b244fc1, []],
  ![[], [], [], [], [], [], []]]
def gramRadius : AO → AO → ℤ := ![
  ![1, 1, 1, 1, 1, 1, 1],
  ![1, 76, 4, 4, 1, 1, 1],
  ![1, 4, 11, 37, 1, 1, 1],
  ![1, 4, 37, 14, 1, 1, 1],
  ![1, 1, 1, 1, 13, 1, 1],
  ![1, 1, 1, 1, 1, 13, 1],
  ![1, 1, 1, 1, 1, 1, 1]]
def cEnv : AO → AO → PolyEnv := ![
  ![Bank.unpack 0x7fffffff31158d38336b7fffffffcd2c07e1c8728000000dae7696889e638000003dc6107ea0a1147fffffee6834988daf747ffffda8669fa431e3207ffff879d20919b9fd8e80fdc66e6184b744f605 0x800000000000000000008000000000000025112f7fffffffffffff8b0b1f7ffffffffffffcc920d38000000000001721d6e87fffffffffff9534364e7fffffffffffcc93cdb0800000000017b38a2f65, Bank.unpack 0x8000007c2c054c68a3198000001c9f9573bc31017ffff99315ac8cf7c56c7fffebcf9eb808b6eeb980000813b4eb4a0e9a258001142f842a9e02434080073ca06fdfa5bfafa47fdb6d653351089e0e8a 0x800000000000000000007fffffffffffe95a78988000000000002fa19d6f800000000001cb38c3fc7ffffffffff362988cee80000000004070eb85567fffffffffedd04edddc7ffffffff1d25283d80e, Bank.unpack 0x7fffffce7a7538db79c67fffffddba976b1b15e3800002cb57f775c3d3ba80000e9798bf6514eb5c80000d07338a175f74577fff9401a33a7725a4e27ffa67a8644fb11878377fc362d5f67d6d9bcb88 0x800000000000000000007ffffffffffffdc68f607ffffffffffff6dfc9fd80000000000035b1a2207fffffffffff153fd37e7ffffffffff9dd8aada080000000003291f4a1807fffffffff3918715b20, Bank.unpack 0x8000007fad4bf72e60808000020ee86039d6e6e3800002082bc8ace28bae7ffff2eba27fa3c6b3a47fffd415202f6e7b7bfd7fff3300581c017628f57ffc1cd2925f6183c0728025afb4fff2dcfcdbc7 0x8000000000000000000080000000000001a1e3907fffffffffffbf19ee717fffffffffff97769589800000000004aefe233e7fffffffffe7d18fc46f800000000084061ab2a88000000002a730c0fdcc, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![Bank.unpack 0x800000032e237a125aa68000000222da459b2af17fffffd8177eb46d27ad7ffffee295f5552902598000007cfd20c96fa28e80000a247c68a370b5ef800005e56eaaf181211a800861f4b26b7578592b 0x800000000000000000007fffffffffffff97c8f77ffffffffffffc45217b8000000000002fc7fec67fffffffffff7d4eb0707fffffffffff6f56c96d800000000016729792cc7fffffffff3e9855b647, Bank.unpack 0x7ffffe07d8e24668c1f67ffffea2f26f21c4ae048000161ea638c7153e18800050c94897078a9a3c800009c4469f981fa1b07ffbd64b07100ff3587a7fec271e110a90f0eb19805ebf4e071941e6fa1e 0x800000000000000000008000000000003fabded18000000000028a5f43287fffffffffe6822ae65f800000000042bc16980280000000004e6dcddc037ffffffff303e1df956b800000007acbf8d510d4, Bank.unpack 0x800000cb595fc7a73a9080000084e044c20b5d417ffff5c16f41806cb4137fffcea573b677ca54167fffcdf2fac0081f22c580016c21d1223cd9d08d80104703495030d261a280df10b022ee5359ebf5 0x800000000000000000008000000000000640fdf280000000000066b0efaf7fffffffffff44f0e88d7ffffffffffbf372147c80000000004be06d677b7fffffffff2980acfba27ffffffffe98f2700964, Bank.unpack 0x7ffffe8ef6b256469dba7ffff9bbfdb2a2af7b387fffef30a81c8fbd7e5d800034b3134bfb4d3a288000c24368ff8c1c5e227fff29a5031697871bd8802661743624af2d9daa7f47f5e4f2e45f9a12d3 0x800000000000000000007ffffffffffffb6918c98000000000007dee9e4580000000000aefe045eb7fffffffffd43b6a54f980000000002feb3636fa8000000001ccf6104e557fffffffd59fcffc6189, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![Bank.unpack 0x800000075c09cac5c1f480000000d5b43e8c1c947fffffa76f53232c77677ffffeb85e68f4335bfd8000013b7b053929b15180000badaea70f23cdef80000b5367ae509c1b3e80000feac353c7e59800 0x800000000000000000007ffffffffffffeeb607080000000000000910bcc8000000000002dcaff967fffffffffff2e98357680000000000272f6fbe5800000000007e0e12b877fffffffff49a3baaf9b, Bank.unpack 0x7fffff9d4de2753f3938800003f9770cbe9f9afe8000107736dc6f02d9da800001dff014305fceeb7fff9721447abefc6a177ffd90fcc8938abb203a7ffb439699942e0bc94f80335f602a935e41ed8b 0x80000000000000000000800000000000a9019930800000000000592e2c077fffffffffe71e4237cf80000000006fb2c258eb7ffffffffe8044ca44027ffffffffc88c045101e800000007319e14517ee, Bank.unpack 0x7fffffbe731e3f1251497ffffbb17a99c2329c107fffef7e86a34ef6ca6a7fffea7c6d2ef55d84a380007aa323db49d723268003a6c631687d0671b68015f044be6d6b3834ba7f7ab6da3109ad6256f1 0x80000000000000000000800000000000109998c28000000000006fc6efd67ffffffffffe5d4b0f4e800000000003210ce88280000000004a17e6a09c7ffffffffe977cfa085f8000000002084dda9e3e, Bank.unpack 0x7fffff4410fc36d862b88000008cd67929aa9e3f8000070b0fa4e5594dad80004c9b54002d03d4607fff9b2ab9bc4b28e1f07ffd0b76ff095a72145c80055d0561604b04d0a17ef3f3b420824c5f69b4 0x800000000000000000007ffffffffffff3d1649d800000000001c446188b800000000008970cf8fb7fffffffffcbfa40cff38000000000ad17d97b047ffffffffd38224b750d7fffffffe2d84db91c56, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![Bank.unpack 0x7ffffffe1f8989411efa7ffffffe52f891d315798000001385298a3cbd4f8000008899296dd1a2e57fffff30bba979be8e4e8000001546022e8a11f38000081e449945356e337fff22d75b035fca1cad 0x80000000000000000000800000000000008a518d800000000000021af9da7fffffffffffd6c790f28000000000007bc634c48000000000003ea123447fffffffffefc356ba1f80000000007e22c9ae30, Bank.unpack 0x80000135a86e89b8cc2b800001ae6a60a50607a97ffff6d492ee505aee037fffd37a95b783a0f3847fffaec63871881d1644800188d29e78da20ed72800a7f52c5bfe2013bf7806d09cac06c093cd5e8 0x800000000000000000007fffffffffffab7e1eb87ffffffffffe5dcd890280000000001619caf3227fffffffffc0a093c50c7fffffffffe751a672d08000000008e435ef81af7fffffffae48c645b0f0, Bank.unpack 0x800000098ac2d7f98b64800000e14e2f80d984d0800000fbb2ad909b8de07ffffdf340cb7ae74cba800037c21d64a8bfd8498000a89281e9ec93f5d07ffea057e042a37ec0e37fd2d9bc5f4a5e3b244d 0x800000000000000000007ffffffffffff7b318727fffffffffffa369ab9e800000000000e082c685800000000002445547e67fffffffffba52006a7d8000000000b9f56018d38000000002aecdee31f1, Bank.unpack 0x7fffff8f379cabfc07ed8000020a4c7677fc89d28000135317ff3c3f47b67ffff9c4b5563886a25f7ffff10085a2d48ab6447fff90065445b28b2ec27fdcb318366672ff3c2e80a917c0878261a67690 0x80000000000000000000800000000000061761a37fffffffffff38c80b1f7ffffffffff70c2d2801800000000027d6272b9b7fffffffffccfeed81c17fffffffff0a1014f29f800000001e23d78dcb80, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.unpack 0x8000017805664e6a8a8b800001ad74ed7eca3d7b7ffff24c1c3b8f4afb987fffbcfff7a215bc415b7fff911e18398d3217a68002533e9f586fd1a9df80169765b6f27ea64f4380bd85121e744799eff2 0x8000000000000000000080000000000001e8767c7fffffffffffe698f8187ffffffffffffdde6aef8000000000002c7021e47fffffffffe29c2f6bbc80000000032a69611f8b7fffffffde8b158ce4c5, Bank.unpack 0x8000003eb807dbe0687d7ffffb4a0ae1cb1557467fffe7d38beaf974d2947fffdb125744ee2220158000d929026682a996ac80040a0e53746179cb19801fbd553b73d34ccec17f41d28de8efe0d02e31 0x800000000000000000007ffffffffffffaf2426e8000000000000ed36b76800000000000048fec927fffffffffff83b953ab8000000000498a38f0a67ffffffffaa7353698a38000000029e2b7425986, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.unpack 0x7ffffff6fc1b1e7059bf8000049612361336f36480001422b74997d5016e8000132fd525bde2c2697fff3f8cad94f780c8447ffb3639a29a811cc9037ff58daf79c6be2c01a3806b8ec621150a962b35 0x800000000000000000007ffffffffffffbc0283880000000000015088f2280000000000099f12b9980000000000475511470800000000065d9b7ea5480000000001de30481108000000019b3b01e6740, Bank.unpack 0x80000102120e28c07f9b800000b37819cd9959057ffff5d71c8b9ade53667fffdd4ce39064eb34af80000ab1abb458a93b1480055c1d1a6c3d6c81a7800d2ca2b5e206411bcd80ce1f1ac52b6477a8bc 0x800000000000000000008000000000000b4141868000000000003d1cb2de8000000000023bb6c89b8000000000171dd65ddc80000000004b3d43a97980000000068f4917c35380000000138405d06dd1, Bank.zeroEnv],
  ![Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.zeroEnv, Bank.unpack 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000081000000000000000000 0x8000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000800000000000000000008000000000000000000080000000000000000000]]
-- END REFERENCE

def Qpoly (z : ℝ) : Mat := fun i j => (qEnv i j).eval z


private def gramTM (i j : AO) :=
  let f := fun k => (TM.row (qEnv k i).coeff).mul (TM.row (qEnv k j).coeff)
  ((((((f 0).add (f 1)).add (f 2)).add (f 3)).add (f 4)).add (f 5)).add (f 6)

def discrepancy (i j : AO) :=
  (gramTM i j).sub (TM.exact (if i = j then D else 0))

private theorem checked : ∀ i j, (discrepancy i j).tighten.ok = true ∧
    (discrepancy i j).rad * 10000 ≤ D ∧ (qEnv i j).coeff.length ≤ 8 := by
  decide +kernel

theorem Qpoly_degree (i j : AO) : (qEnv i j).coeff.length ≤ 8 :=
  (checked i j).2.2

theorem disc_mem {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (discrepancy i j).Mem (coord z) ((Qpoly z)ᵀ i ⬝ᵥ (Qpoly z)ᵀ j -
      (if i = j then (1:ℝ) else 0)) := by
  have hx := coord_bound hz
  have term (k : AO) := TM.mem_mul hx (TM.mem_row _ (qEnv k i).coeff)
    (TM.mem_row _ (qEnv k j).coeff)
  have ht : (gramTM i j).Mem (coord z) ((Qpoly z)ᵀ i ⬝ᵥ (Qpoly z)ᵀ j) := by
    rw [dotProduct, Fin.sum_univ_seven]
    exact TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add
      (TM.mem_add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5)) (term 6)
  have c : (TM.exact (if i = j then D else 0)).Mem (coord z)
      (if i = j then 1 else 0) := by
    convert! TM.mem_exact (coord z) (if i = j then D else 0) using 1
    split <;> norm_num [D]
  exact TM.mem_sub ht c

private theorem initial_bound {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    |(Qpoly z)ᵀ i ⬝ᵥ (Qpoly z)ᵀ j - (if i = j then (1:ℝ) else 0)| ≤ 1/10000 := by
  have hh := TM.rad_bound (coord_bound hz) (disc_mem hz i j) (checked i j).1
  have he : ((discrepancy i j).rad:ℝ) * 10000 ≤ D := by exact_mod_cast (checked i j).2.1
  rw [abs_mul, abs_of_pos (show (0:ℝ) < D by norm_num [D])] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < D by norm_num [D])
  exact hh.trans (by linarith only [he])


/-- Columns are stored as rows during modified Gram–Schmidt. -/
def pivotNorm (A : Mat) (k : AO) := Real.sqrt (A k ⬝ᵥ A k)
def project (A : Mat) (k : AO) : Mat := fun j =>
  if j = k then (pivotNorm A k)⁻¹ • A k
  else A j - ((A j ⬝ᵥ A k) / (A k ⬝ᵥ A k)) • A k

def gs (z : ℝ) : ℕ → Mat
  | 0 => (Qpoly z)ᵀ
  | n+1 => if hn : n < 7 then project (gs z n) ⟨n,hn⟩ else gs z n

def Qref (z : ℝ) : Mat := (gs z 7)ᵀ

private theorem dot_pivot {A : Mat} {k : AO} (h : 0 < A k ⬝ᵥ A k) (j : AO) :
    project A k k ⬝ᵥ project A k j = if k = j then 1 else 0 := by
  by_cases hj : k = j
  · subst j
    simp only [project, ite_true, smul_dotProduct, dotProduct_smul, smul_eq_mul, pivotNorm]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · simp only [project, ite_true, ite_eq_right (Ne.symm hj), ite_eq_right hj, smul_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm (_ / _), div_mul_cancel₀ _ h.ne', dotProduct_comm (A j), sub_self]

private theorem dot_other {A : Mat} {i j k : AO} (h : 0 < A k ⬝ᵥ A k)
    (hi : i ≠ k) (hj : j ≠ k) :
    project A k i ⬝ᵥ project A k j =
      A i ⬝ᵥ A j - (A i ⬝ᵥ A k) * (A j ⬝ᵥ A k) / (A k ⬝ᵥ A k) := by
  simp only [project, ite_eq_right hi, ite_eq_right hj, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ h.ne', dotProduct_comm (A k) (A j)]
  ring

private def Good (n : ℕ) (A : Mat) :=
  (∀ i j : AO, |A i ⬝ᵥ A j - (if i = j then (1:ℝ) else 0)| ≤ 2^n / 10000) ∧
  ∀ i j : AO, i.val < n → A i ⬝ᵥ A j = if i = j then 1 else 0

private theorem length_lower {n : ℕ} {A : Mat} (h : Good n A) (hn : n ≤ 7) (k : AO) :
    985/1000 < A k ⬝ᵥ A k := by
  have ht := (abs_le.mp (h.1 k k)).1
  rw [ite_eq_left rfl] at ht
  have hp : (2:ℝ)^n ≤ 2^7 := pow_le_pow_right₀ (by norm_num) hn
  linarith

private theorem advance {n : ℕ} {A : Mat} (h : Good n A) (hn : n < 7) :
    Good (n+1) (project A ⟨n,hn⟩) := by
  let k : AO := ⟨n,hn⟩
  have hd := length_lower h hn.le k
  have hp : 0 < A k ⬝ᵥ A k := by linarith
  have last (i : AO) : project A k i ⬝ᵥ project A k k = if i = k then 1 else 0 := by
    rw [dotProduct_comm, dot_pivot hp]
    simp only [eq_comm (a := k) (b := i)]
  constructor
  · intro i j
    change |project A k i ⬝ᵥ project A k j - _| ≤ _
    by_cases hi : i = k
    · subst i
      rw [dot_pivot hp, sub_self, abs_zero]
      positivity
    by_cases hj : j = k
    · subst j
      rw [last, sub_self, abs_zero]
      positivity
    rw [dot_other hp hi hj, sub_right_comm, pow_succ]
    have hs : 2^n / 10000 ≤ A k ⬝ᵥ A k := by
      have ht : (2:ℝ)^n ≤ 2^7 := pow_le_pow_right₀ (by norm_num) hn.le
      linarith
    have hi' := h.1 i k
    have hj' := h.1 j k
    rw [ite_eq_right hi, sub_zero] at hi'
    rw [ite_eq_right hj, sub_zero] at hj'
    apply (abs_sub _ _).trans
    rw [abs_div, abs_mul, abs_of_pos hp]
    have ht := (div_le_iff₀ hp).mpr (mul_le_mul hi' (hj'.trans hs)
      (abs_nonneg _) (by positivity))
    linarith only [h.1 i j, ht]
  · intro i j hi
    change project A k i ⬝ᵥ project A k j = _
    by_cases he : i = k
    · subst i
      exact dot_pivot hp j
    by_cases hj : j = k
    · subst j
      exact last i
    have hlt : i.val < n := by
      have : i.val ≠ n := fun e => he (Fin.ext e)
      omega
    rw [dot_other hp he hj, h.2 i j hlt, h.2 i k hlt, ite_eq_right he, zero_mul, zero_div, sub_zero]

private theorem good {z : ℝ} (hz : z ∈ neighborhood) (n : ℕ) (hn : n ≤ 7) :
    Good n (gs z n) := by
  induction n with
  | zero =>
    exact ⟨fun i j => by simpa only [pow_zero, gs] using initial_bound hz i j,
      fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ n ih =>
    rw [gs, dite_eq_left (show n < 7 by omega)]
    exact advance (ih (by omega)) (by omega)

theorem gs_denominator {z : ℝ} (hz : z ∈ neighborhood) (i : AO) :
    9/10 < pivotNorm (gs z i.val) i := by
  have h := length_lower (good hz i.val i.isLt.le) i.isLt.le i
  unfold pivotNorm
  apply (Real.lt_sqrt (by norm_num)).mpr
  linarith

theorem Qref_orthogonal {z : ℝ} (hz : z ∈ neighborhood) :
    (Qref z)ᵀ * Qref z = 1 := by
  ext i j
  rw [Qref, transpose_transpose, Matrix.one_apply]
  exact (good hz 7 le_rfl).2 i j i.isLt

private theorem poly_smooth (l : List ℤ) :
    ContDiff ℝ 1 (fun z => TM.value (coord z) l / (D:ℝ)) := by
  suffices h : ContDiff ℝ 1 (fun z => TM.value (coord z) l) from h.div_const _
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    have hc : ContDiff ℝ 1 coord := by unfold coord; fun_prop
    exact contDiff_const.add (hc.mul ih)

private theorem gs_smooth (n : ℕ) (hn : n ≤ 7) (i j : AO) :
    ContDiffOn ℝ 1 (fun z => gs z n i j) neighborhood := by
  induction n generalizing i j with
  | zero => exact (poly_smooth (qEnv j i).coeff).contDiffOn
  | succ n ih =>
    have h : n < 7 := by omega
    let k : AO := ⟨n,h⟩
    have dot (a b : AO) :
        ContDiffOn ℝ 1 (fun z => gs z n a ⬝ᵥ gs z n b) neighborhood :=
      ContDiffOn.sum (fun l _ => (ih h.le a l).mul (ih h.le b l))
    have pos : ∀ z ∈ neighborhood, 0 < gs z n k ⬝ᵥ gs z n k :=
      fun z hz => lt_trans (by norm_num) (length_lower (good hz n h.le) h.le k)
    simp only [gs, dite_eq_left h, project]
    by_cases he : i = k
    · subst i
      simp only [k, ite_true, Pi.smul_apply, smul_eq_mul, pivotNorm]
      exact (((dot k k).sqrt (fun z hz => (pos z hz).ne')).inv
        (fun z hz => (Real.sqrt_pos.mpr (pos z hz)).ne')).mul (ih h.le k j)
    · simp only [ite_eq_right (show i ≠ (⟨n,h⟩ : AO) from he), Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (ih h.le i j).sub (((dot i k).div (dot k k)
        (fun z hz => (pos z hz).ne')).mul (ih h.le k j))

theorem Qref_smooth : ContDiffOn ℝ 1 Qref neighborhood :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => gs_smooth 7 le_rfl j i

def skew (κ : V) : Mat :=
  !![0, κ 0, κ 1, κ 2, 0, 0, 0;
    -κ 0, 0, κ 3, κ 4, 0, 0, 0;
    -κ 1, -κ 3, 0, κ 5, 0, 0, 0;
    -κ 2, -κ 4, -κ 5, 0, 0, 0, 0;
    0, 0, 0, 0, 0, κ 6, 0;
    0, 0, 0, 0, -κ 6, 0, 0;
    0, 0, 0, 0, 0, 0, 0]

def pf (κ : V) := κ 0 * κ 5 - κ 1 * κ 4 + κ 2 * κ 3
def detA (κ : V) := 1 + κ 0^2 + κ 1^2 + κ 2^2 + κ 3^2 + κ 4^2 + κ 5^2 + pf κ ^2
def detB (κ : V) := 1 + κ 6^2
def cayley (κ : V) : Mat := (1 - skew κ) * (1 + skew κ)⁻¹

theorem skew_transpose (κ : V) : (skew κ)ᵀ = -skew κ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem skew_det (κ : V) : (1 + skew κ).det = detA κ * detB κ := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, κ 0, κ 1, κ 2; -κ 0, 1, κ 3, κ 4; -κ 1, -κ 3, 1, κ 5; -κ 2, -κ 4, -κ 5, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1,κ 6,0; -κ 6,1,0; 0,0,1]
  let e : Fin 4 ⊕ Fin 3 ≃ AO := finSumFinEquiv
  have h : (1 + skew κ).submatrix e e = fromBlocks A 0 0 B := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;> norm_num [A,B,e,skew,Matrix.one_apply,finSumFinEquiv]
  rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₂₁]
  congr 1
  · rw [det_succ_row_zero, Fin.sum_univ_four]
    norm_num [A,det_fin_three,Fin.succAbove,detA,pf]
    ring
  · norm_num [B,det_fin_three,detB]
    ring

theorem skew_det_lower (κ : V) : 1 ≤ (1 + skew κ).det := by
  rw [skew_det]
  apply one_le_mul_of_one_le_of_one_le
  · unfold detA
    nlinarith [sq_nonneg (pf κ), sq_nonneg (κ 0), sq_nonneg (κ 1), sq_nonneg (κ 2),
      sq_nonneg (κ 3), sq_nonneg (κ 4), sq_nonneg (κ 5)]
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem skew_unit (κ : V) : IsUnit (1 + skew κ).det :=
  (fun (x : ℝ) (hx : 1 ≤ x) => isUnit_iff_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hx).ne')
    _ (skew_det_lower κ)

theorem cayley_orthogonal (κ : V) : (cayley κ)ᵀ * cayley κ = 1 := by
  let A : Mat := 1 + skew κ
  have h : (1 - skew κ)ᵀ * (1 - skew κ) = Aᵀ * A := by
    simp only [A, transpose_sub, transpose_add, transpose_one, skew_transpose, sub_neg_eq_add]
    noncomm_ring
  have ht : IsUnit (Aᵀ).det := by rw [det_transpose]; exact skew_unit κ
  rw [cayley, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - skew κ)ᵀ,
    h, Matrix.mul_assoc Aᵀ, mul_nonsing_inv _ (skew_unit κ), Matrix.mul_one,
    transpose_nonsing_inv, nonsing_inv_mul _ ht]

private theorem skew_entry (i j : AO) : ContDiff ℝ 1 (fun x => skew x i j) := by
  fin_cases i <;> fin_cases j <;> simp [skew] <;> fun_prop

private theorem det_smooth {n : ℕ} {M : V → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiff ℝ 1 (fun κ => M κ i j)) :
    ContDiff ℝ 1 (fun κ => (M κ).det) := by
  simp_rw [det_apply']
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => h _ _)

private theorem inverse_smooth (i j : AO) :
    ContDiff ℝ 1 (fun κ => (1 + skew κ)⁻¹ i j) := by
  have h (a b : AO) : ContDiff ℝ 1 (fun κ => (1 + skew κ) a b) :=
    contDiff_const.add (skew_entry a b)
  simp_rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    adjugate_fin_succ_eq_det_submatrix]
  exact ((det_smooth (M := fun κ => 1 + skew κ) h).inv
    (fun κ => (skew_unit κ).ne_zero)).mul (contDiff_const.mul
      (det_smooth (M := fun κ => (1 + skew κ).submatrix j.succAbove i.succAbove)
        (fun _ _ => h _ _)))

theorem cayley_smooth : ContDiff ℝ 1 cayley := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [cayley, Matrix.mul_apply, Matrix.sub_apply]
  exact ContDiff.sum fun k _ => (contDiff_const.sub (skew_entry i k)).mul (inverse_smooth k j)

def C (z : ℝ) (κ : V) : Mat := beh2CholeskyInvT z * Qref z * cayley κ

theorem C_orthonormal {z : ℝ} (hz : z ∈ neighborhood) (κ : V) :
    (C z κ)ᵀ * beh2SAOOverlap z * C z κ = 1 := by
  have chain (B S Y : Mat) (h : Bᵀ * S * B = 1) (hy : Yᵀ * Y = 1) :
      (B * Y)ᵀ * S * (B * Y) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc Yᵀ Bᵀ S, Matrix.mul_assoc Yᵀ, ← Matrix.mul_assoc _ B Y,
      h, Matrix.one_mul, hy]
  exact chain _ _ _ (chain _ _ _ (beh2CholeskyInvT_metric hz)
    (Qref_orthogonal hz)) (cayley_orthogonal κ)

def occupied : Fin 3 → AO := ![0, 1, 4]
def rotationPair : AO → AO × AO := ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3), (4,5)]

def density (M : Mat) : Mat := fun i j =>
  2 * ∑ a : Fin 3, M i (occupied a) * M j (occupied a)

def fockSAO (z : ℝ) (M : Mat) : Mat := fun i j =>
  beh2SAOCoreH z i j + ∑ k, ∑ l, density M k l *
    (beh2SAOERI z i j k l - beh2SAOERI z i k l j / 2)

def fockMO (z : ℝ) (M : Mat) : Mat := Mᵀ * fockSAO z M * M

def beh2RHFResidual (z : ℝ) (κ : V) : V :=
  WithLp.toLp 2 fun a => fockMO z (C z κ) (rotationPair a).1 (rotationPair a).2

def innerRadius : ℝ := 105/1000000000
def outerRadius : ℝ := 1/2500
def W := neighborhood ×ˢ ball (0 : V) (2*outerRadius)

private theorem entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    {A : X → Mat} (h : ContDiffOn ℝ 1 A S) (i j : AO) :
    ContDiffOn ℝ 1 (fun x => A x i j) S :=
  contDiffOn_pi.mp (contDiffOn_pi.mp h i) j

private theorem mmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    {A B : X → Mat} (h : ContDiffOn ℝ 1 A S) (g : ContDiffOn ℝ 1 B S) :
    ContDiffOn ℝ 1 (fun x => A x * B x) S := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (entry h i k).mul (entry g k j)

theorem C_smooth : ContDiffOn ℝ 1 (uncurry C) W :=
  mmul ((mmul beh2CholeskyInvT_smooth Qref_smooth).comp contDiffOn_fst
    (fun _ h => h.1)) (cayley_smooth.comp contDiff_snd).contDiffOn

private theorem eri_entry (i j k l : AO) :
    ContDiff ℝ 1 (fun z => beh2SAOERI z i j k l) :=
  contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
    (contDiff_pi.mp beh2SAOERI_smooth i) j) k) l

private theorem core_entry (i j : AO) :
    ContDiff ℝ 1 (fun z => beh2SAOCoreH z i j) :=
  contDiff_pi.mp (contDiff_pi.mp beh2SAOCoreH_smooth i) j

private theorem fock_smooth :
    ContDiffOn ℝ 1 (fun x : ℝ × V => fockMO x.1 (C x.1 x.2)) W := by
  have hp (k l : AO) : ContDiffOn ℝ 1 (fun x : ℝ × V => density (C x.1 x.2) k l) W :=
    contDiffOn_const.mul (ContDiffOn.sum fun a _ =>
      (entry C_smooth k (occupied a)).mul (entry C_smooth l (occupied a)))
  have hf : ContDiffOn ℝ 1 (fun x : ℝ × V => fockSAO x.1 (C x.1 x.2)) W := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact ((core_entry i j).comp contDiff_fst).contDiffOn.add (ContDiffOn.sum fun k _ =>
      ContDiffOn.sum fun l _ => (hp k l).mul
        (((eri_entry i j k l).comp contDiff_fst).contDiffOn.sub
          (((eri_entry i k l j).comp contDiff_fst).contDiffOn.div_const _)))
  have ht : ContDiffOn ℝ 1 (fun x => (uncurry C x)ᵀ) W :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => entry C_smooth j i
  exact mmul (mmul ht hf) C_smooth

theorem beh2RHFResidual_smooth : ContDiffOn ℝ 1 (uncurry beh2RHFResidual) W :=
  (contDiffOn_piLp 2).mpr fun i =>
    entry fock_smooth (rotationPair i).1 (rotationPair i).2

theorem outer_in_W : neighborhood ×ˢ closedBall (0 : V) outerRadius ⊆ W :=
  fun _ h => ⟨h.1, closedBall_subset_ball (by norm_num [outerRadius]) h.2⟩

theorem W_open : IsOpen W := isOpen_Ioo.prod isOpen_ball

theorem slice_deriv {z : ℝ} (hz : z ∈ neighborhood) {κ : V}
    (hk : κ ∈ closedBall (0 : V) outerRadius) :
    DifferentiableAt ℝ (beh2RHFResidual z) κ :=
  ((beh2RHFResidual_smooth.contDiffAt
    (W_open.mem_nhds (outer_in_W (show (z,κ) ∈ _ from ⟨hz,hk⟩)))).differentiableAt
      one_ne_zero).comp κ (differentiableAt_const z |>.prodMk differentiableAt_id)

abbrev Op := V →L[ℝ] V
def defect (z : ℝ) (P : Op) (κ : V) : Op :=
  1 - P.comp (fderiv ℝ (beh2RHFResidual z) κ)

/-- The two inequalities needed for a fixed preconditioner on a patch. -/
structure Bounds (z : ℝ) (P : Op) : Prop where
  outer : ∀ κ ∈ closedBall (0 : V) outerRadius, ‖defect z P κ‖ ≤ 1/4
  inner : ‖P (beh2RHFResidual z 0)‖ ≤ (1-1/4)*innerRadius

private theorem factors {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X]
    {P J : X →L[ℝ] X} (h : ‖(1 : X →L[ℝ] X) - P.comp J‖ ≤ 1/4) :
    Injective P ∧ J.IsInvertible := by
  have hu : IsUnit (P.comp J) := by
    have hu := isUnit_one_sub_of_norm_lt_one (h.trans_lt (by norm_num))
    rwa [sub_sub_cancel] at hu
  obtain ⟨u, hu⟩ := hu
  have bij : Bijective (P ∘ J) := by
    change Bijective (P.comp J)
    rw [← hu]
    exact (ContinuousLinearEquiv.ofUnit u).bijective
  have inj : Injective J := Injective.of_comp bij.1
  have sur : Surjective P := Surjective.of_comp bij.2
  have sj := (LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp inj
  exact ⟨(LinearMap.injective_iff_surjective (f := P.toLinearMap)).mpr sur,
    ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨inj,sj⟩).toContinuousLinearEquiv, rfl⟩⟩

theorem Bounds.invertible {z : ℝ} {P : Op} (h : Bounds z P)
    {κ : V} (hk : κ ∈ closedBall (0 : V) outerRadius) :
    (fderiv ℝ (beh2RHFResidual z) κ).IsInvertible :=
  (factors (h.outer _ hk)).2

theorem Bounds.root {z : ℝ} (hz : z ∈ neighborhood) {P : Op} (h : Bounds z P) :
    ∃ κ ∈ closedBall (0 : V) innerRadius, beh2RHFResidual z κ = 0 ∧
      (fderiv ℝ (beh2RHFResidual z) κ).IsInvertible ∧
      ∀ v ∈ closedBall (0 : V) outerRadius, beh2RHFResidual z v = 0 → v = κ := by
  let T : V → V := fun x => x - P (beh2RHFResidual z x)
  let S := closedBall (0 : V) outerRadius
  have hd (x : V) (hx : x ∈ S) : HasFDerivWithinAt T (defect z P x) S x :=
    ((hasFDerivAt_id x).sub (P.hasFDerivAt.comp x
      (slice_deriv hz hx).hasFDerivAt)).hasFDerivWithinAt
  have lip (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      ‖T x - T y‖ ≤ 1/4 * ‖x - y‖ :=
    (convex_closedBall (0 : V) outerRadius).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd h.outer hy hx
  have sub : closedBall (0 : V) innerRadius ⊆ S :=
    closedBall_subset_closedBall (by norm_num [innerRadius,outerRadius])
  have hzero : (0 : V) ∈ closedBall (0 : V) innerRadius := by norm_num [innerRadius]
  have hmaps : MapsTo T (closedBall (0 : V) innerRadius) (closedBall 0 innerRadius) := by
    intro x hx
    have hx' : ‖x‖ ≤ innerRadius := by simpa using hx
    have norm0 : ‖T 0‖ ≤ (1-1/4)*innerRadius := by simpa [T] using h.inner
    have ht := (norm_le_norm_sub_add (T x) (T 0)).trans
      (add_le_add (lip x (sub hx) 0 (sub hzero)) norm0)
    rw [sub_zero] at ht
    simpa only [mem_closedBall, dist_zero_right] using
      (show ‖T x‖ ≤ innerRadius by linarith)
  let K : NNReal := ⟨1/4, by norm_num⟩
  have hl : LipschitzOnWith K T (closedBall 0 innerRadius) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => lip x (sub hx) y (sub hy)
  have hc : ContractingWith K (hmaps.restrict _ _ _) :=
    ⟨by change (1:ℝ)/4 < 1; norm_num, hl.mapsToRestrict hmaps⟩
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hc hzero (edist_ne_top _ _)
  have inj := (factors (h.outer x (sub hx))).1
  have he : beh2RHFResidual z x = 0 := by
    apply inj
    rw [map_zero]
    exact sub_eq_self.mp hfix.eq
  refine ⟨x,hx,he,h.invertible (sub hx),?_⟩
  intro y hy hroot
  have hu := lip y hy x (sub hx)
  rw [hfix.eq, show T y = y by simp [T,hroot]] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

/-- Dyadic intervals in the WP-3 coordinate. Intersecting with the original
domain allows the same smoothness result on every patch. -/
def rhfPatch (i : Fin 8) : Set ℝ :=
  neighborhood ∩ coord ⁻¹' Ioo ((i.val:ℝ)/4 - 1 - 1/512) ((i.val:ℝ)/4 - 3/4 + 1/512)

set_option maxHeartbeats 480000

theorem rhfPatch_open (i : Fin 8) : IsOpen (rhfPatch i) :=
  isOpen_Ioo.inter (isOpen_Ioo.preimage (by unfold coord; fun_prop))

theorem rhfPatch_cover : (⋃ i, rhfPatch i) = neighborhood := by
  refine Subset.antisymm ?_ ?_
  · apply iUnion_subset
    intro i z h
    exact h.1
  intro z hz
  have ht := abs_le.mp (coord_bound hz)
  rw [mem_iUnion]
  have step (i : Fin 8) (a : (i.val:ℝ)/4 - 1 ≤ coord z) (b : coord z ≤ (i.val:ℝ)/4 - 3/4) :
      z ∈ rhfPatch i := ⟨hz, by change _ < coord z ∧ coord z < _; constructor <;> linarith⟩
  by_cases h0 : coord z ≤ -3/4
  · exact ⟨0, step 0 (by norm_num; linarith [ht.1]) (by norm_num; linarith)⟩
  by_cases h1 : coord z ≤ -1/2
  · exact ⟨1, step 1 (by norm_num; linarith) (by norm_num; linarith)⟩
  by_cases h2 : coord z ≤ -1/4
  · exact ⟨2, step 2 (by norm_num; linarith) (by norm_num; linarith)⟩
  by_cases h3 : coord z ≤ 0
  · exact ⟨3, step 3 (by norm_num; linarith) (by norm_num; linarith)⟩
  by_cases h4 : coord z ≤ 1/4
  · exact ⟨4, step 4 (by norm_num; linarith) (by norm_num; linarith)⟩
  by_cases h5 : coord z ≤ 1/2
  · exact ⟨5, step 5 (by norm_num; linarith) (by norm_num; linarith)⟩
  by_cases h6 : coord z ≤ 3/4
  · exact ⟨6, step 6 (by norm_num; linarith) (by norm_num; linarith)⟩
  exact ⟨7, step 7 (by norm_num; linarith) (by norm_num; linarith [ht.2])⟩

def smoothDomain := Ioo (24995/10000 : ℝ) (31505/10000)

theorem smoothDomain_subset : smoothDomain ⊆ neighborhood := by
  rintro _ ⟨a,b⟩
  exact ⟨by linarith,by linarith⟩

open CCBeH2N2TensorCert.Insertion in
theorem patch_subset (i : Fin 30) : patch i ⊆ smoothDomain := by
  have h : ∀ j, 2500000 ≤ mesh j ∧ mesh j ≤ 3150000 := by decide +kernel
  have l : (2500000:ℝ) ≤ mesh i.castSucc := by exact_mod_cast (h i.castSucc).1
  have u : (mesh i.succ:ℝ) ≤ 3150000 := by exact_mod_cast (h i.succ).2
  rintro z ⟨hz,ht⟩
  unfold p at hz ht
  exact ⟨by linarith, by linarith⟩

/-- On the compact inner ball choose a point of least residual. This gives
a fixed definition even before proving that the minimum is zero. -/
theorem minimum {z : ℝ} (hz : z ∈ neighborhood) :
    ∃ κ ∈ closedBall (0 : V) innerRadius,
      IsMinOn (fun v => ‖beh2RHFResidual z v‖) (closedBall (0 : V) innerRadius) κ := by
  apply (isCompact_closedBall (0 : V) innerRadius).exists_isMinOn
  · exact ⟨0,by norm_num [innerRadius]⟩
  · apply ContinuousOn.norm
    exact fun _ hk => (slice_deriv hz (closedBall_subset_closedBall
      (by norm_num [innerRadius,outerRadius]) hk)).continuousAt.continuousWithinAt

open scoped Classical in
def beh2RHFCoordinates (z : ℝ) : V := if hz : z ∈ neighborhood then
  (minimum hz).choose else 0

theorem coordinates_mem {z : ℝ} (hz : z ∈ neighborhood) :
    beh2RHFCoordinates z ∈ closedBall (0 : V) innerRadius := by
  rw [beh2RHFCoordinates, dite_eq_left hz]
  exact (minimum hz).choose_spec.1

def beh2RHFOrbitals (_hMixed : Bank.MixedChecks) (z : ℝ) := C z (beh2RHFCoordinates z)

theorem beh2RHFOrbitals_orthonormal (hMixed : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood) :
    (beh2RHFOrbitals hMixed z)ᵀ * beh2SAOOverlap z * beh2RHFOrbitals hMixed z = 1 :=
  C_orthonormal hz _

def PatchBounds := ∀ i : Fin 8, ∃ P : Op, ∀ z ∈ rhfPatch i, Bounds z P

set_option maxHeartbeats 4000000

/- Quantitative QR comparison. The coefficients of the Taylor rows for the
Gram matrix are highly correlated. Subtract the T₈ component before taking
absolute values. -/
private def remGram (i j : AO) :=
  (discrepancy i j).sub ((TM.row (gramQuot i j)).mul (TM.row PolyEnv.t8))

private def seven (f : AO → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private theorem gram_check :
    (∀ i j, (remGram i j).tighten.ok = true ∧
      ((remGram i j).rad + TM.mass (gramQuot i j)) * 1000000000 ≤ gramRadius i j * D) ∧
    seven (fun i => seven (fun j => (gramRadius i j)^2)) ≤ 120^2 := by
  decide +kernel

private theorem gram_precise {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    |((Qpoly z)ᵀ * Qpoly z - 1) i j| ≤ gramRadius i j / (1000000000:ℝ) := by
  have hx := coord_bound hz
  have hp : (discrepancy i j).Mem (coord z) (((Qpoly z)ᵀ * Qpoly z - 1) i j) := by
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact disc_mem hz i j
  have hm := TM.mem_mul hx (TM.mem_row _ (gramQuot i j)) (TM.mem_row _ PolyEnv.t8)
  have hr := TM.rad_bound hx (TM.mem_sub hp hm) (gram_check.1 i j).1
  have hg := (TM.rep_row (coord z) (gramQuot i j)).bound hx
  have hh := (mul_le_of_le_one_right (abs_nonneg _) (PolyEnv.t8_le hx)).trans hg
  rw [← abs_mul] at hh
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [sub_mul, mul_right_comm (_ / (D:ℝ)), div_mul_cancel₀ _ hd.ne'] at hr
  have ht := (abs_add_le _ _).trans (add_le_add hr hh)
  rw [sub_add_cancel, abs_mul, abs_of_pos hd] at ht
  have hh' : (((remGram i j).rad:ℝ) + TM.mass (gramQuot i j)) * 1000000000 ≤
      (gramRadius i j : ℝ) * D := by exact_mod_cast (gram_check.1 i j).2
  apply le_of_mul_le_mul_right _ hd
  exact ht.trans (by unfold remGram at hh'; linarith only [hh'])

def Xpoly (z : ℝ) : Mat := fun i j => (Bank.inverseEnv i j).eval z
def Cpoly (z : ℝ) : Mat := fun i j => (cEnv i j).eval z

private def xqTM (i j : AO) :=
  let f := fun k => (TM.row (Bank.inverseEnv i k).coeff).mul (TM.row (qEnv k j).coeff)
  ((((((f 0).add (f 1)).add (f 2)).add (f 3)).add (f 4)).add (f 5)).add (f 6)

private theorem xq_check :
    (∀ i j, (cEnv i j).check (xqTM i j) = true) ∧
    seven (fun i => seven (fun j => (TM.mass (Bank.inverseEnv i j).coeff)^2)) ≤
      9 * (D:ℤ)^2 := by decide +kernel

theorem Cpoly_approx {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) :
    (cEnv i j).coeff.length ≤ 8 ∧ |(Xpoly z * Qpoly z) i j - Cpoly z i j| ≤ 1/10000000 := by
  have term (k : AO) := TM.mem_mul (coord_bound hz) (TM.mem_row _ (Bank.inverseEnv i k).coeff)
    (TM.mem_row _ (qEnv k j).coeff)
  apply PolyEnv.sound hz _ (xq_check.1 i j)
  rw [Matrix.mul_apply, Fin.sum_univ_seven]
  exact TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add
    (TM.mem_add (term 0) (term 1)) (term 2)) (term 3)) (term 4)) (term 5)) (term 6)

private theorem fbound {M : Mat} {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (w : AO → AO → ℤ)
    (hw : ∀ i j, |M i j| ≤ w i j / d)
    (h : (seven (fun i => seven (fun j => (w i j)^2)) : ℝ) ≤ (b*d)^2) :
    frobeniusNorm M ≤ b := by
  rw [frobeniusNorm_eq, Real.sqrt_le_iff]
  refine ⟨hb,?_⟩
  have hsq : ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, ((w i j:ℝ)/d)^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw i j) _
  refine hsq.trans ?_
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at h
  simpa only [Fin.sum_univ_seven, seven, Int.cast_add, Int.cast_pow] using h

private theorem gram_norm {z : ℝ} (hz : z ∈ neighborhood) :
    frobeniusNorm ((Qpoly z)ᵀ * Qpoly z - 1) ≤ 120/1000000000 := by
  apply fbound (by norm_num) (by norm_num) gramRadius (gram_precise hz)
  norm_num
  exact_mod_cast (show seven (fun i => seven (fun j => (gramRadius i j)^2)) ≤ 14400 by
    simpa using gram_check.2)

private theorem Xpoly_norm {z : ℝ} (hz : z ∈ neighborhood) :
    frobeniusNorm (Xpoly z) ≤ 3 := by
  apply fbound (d := D) (by norm_num) (by norm_num [D])
    (fun i j => TM.mass (Bank.inverseEnv i j).coeff)
  · intro i j
    unfold Xpoly PolyEnv.eval
    rw [abs_div, abs_of_pos (show (0:ℝ) < D by norm_num [D])]
    exact div_le_div_of_nonneg_right ((TM.rep_row _ _).bound (coord_bound hz)) (by positivity)
  · rw [mul_pow]
    exact_mod_cast xq_check.2

private theorem uniform_bound {M : Mat} (h : ∀ i j, |M i j| ≤ 1/10000000) :
    frobeniusNorm M ≤ 7/10000000 := by
  apply fbound (d := 10000000) (by norm_num) (by norm_num) (fun _ _ => 1)
  · simpa using h
  · norm_num [seven]

private theorem frozen {z : ℝ} (hz : z ∈ neighborhood) (i : AO) {n : ℕ}
    (hi : i.val < n) (hn : n ≤ 7) :
    gs z n i = (pivotNorm (gs z i.val) i)⁻¹ • gs z i.val i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : n < 7 := by omega
    rw [gs, dite_eq_left h, project]
    by_cases he : i = (⟨n,h⟩ : AO)
    · subst i
      rw [ite_eq_left rfl]
    · have hl : i.val < n := by
        have : i.val ≠ n := fun e => he (Fin.ext e)
        omega
      rw [ite_eq_right he, (good hz n h.le).2 i _ hl, ite_eq_right he, zero_div,
        zero_smul, sub_zero, ih hl h.le]

private theorem perpendicular {z : ℝ} (hz : z ∈ neighborhood) {i k : AO}
    (h : k < i) : gs z 7 i ⬝ᵥ gs z k.val k = 0 := by
  have hzero := (good hz 7 le_rfl).2 i k i.isLt
  rw [ite_eq_right h.ne', frozen hz k k.isLt le_rfl, dotProduct_smul, smul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by linarith [gs_denominator hz k]))

private theorem projection_const {z : ℝ} (hz : z ∈ neighborhood) (i j : AO)
    {n : ℕ} (hi : n ≤ i.val) (hj : n ≤ j.val) :
    gs z 7 i ⬝ᵥ gs z n j = gs z 7 i ⬝ᵥ (Qpoly z)ᵀ j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < 7 := by omega
    have he : j ≠ (⟨n,h⟩ : AO) := Ne.symm (Fin.ne_of_lt hj)
    have hs : gs z (n+1) = project (gs z n) ⟨n,h⟩ := by rw [gs, dite_eq_left h]
    rw [hs, project, ite_eq_right he, dotProduct_sub, dotProduct_smul,
      perpendicular hz (i := i) (k := ⟨n,h⟩) hi, smul_zero, sub_zero,
      ih (by omega) (by omega)]

theorem upper {z : ℝ} (hz : z ∈ neighborhood) (i j : AO) (h : j < i) :
    ((Qref z)ᵀ * Qpoly z - 1) i j = 0 := by
  rw [Matrix.sub_apply, one_apply_ne h.ne', sub_zero, Qref, transpose_transpose]
  change gs z 7 i ⬝ᵥ (Qpoly z)ᵀ j = 0
  rw [← projection_const hz i j h.le le_rfl, perpendicular hz h]

private theorem diagonal_lower {z : ℝ} (hz : z ∈ neighborhood) (i : AO) :
    985/1000 < ((Qref z)ᵀ * Qpoly z) i i := by
  rw [Qref,transpose_transpose]
  change 985/1000 < gs z 7 i ⬝ᵥ (Qpoly z)ᵀ i
  rw [← projection_const hz i i le_rfl le_rfl, frozen hz i i.isLt le_rfl, smul_dotProduct,
    smul_eq_mul, pivotNorm]
  have h := length_lower (good hz i.val i.isLt.le) i.isLt.le i
  have hp : 0 < gs z i.val i ⬝ᵥ gs z i.val i := by linarith
  rw [← div_eq_inv_mul, Real.div_sqrt]
  exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem fsq (A : Mat) : ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  change frobeniusNorm A ^ 2 = _
  rw [frobeniusNorm_eq, Real.sq_sqrt (by positivity)]

private theorem fsq_trace (A : Mat) : ‖A‖^2 = (Aᵀ * A).trace := by
  rw [fsq, Finset.sum_comm, trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]

private theorem fleft {Q : Mat} (h : Qᵀ * Q = 1) (A : Mat) : ‖Q * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [fsq_trace, fsq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
    h, Matrix.one_mul]

private theorem fright {Q : Mat} (h : Qᵀ * Q = 1) (A : Mat) : ‖A * Q‖ = ‖A‖ := by
  rw [← frobenius_norm_transpose, transpose_mul,
    fleft (Q := Qᵀ) (by rw [transpose_transpose, mul_eq_one_comm.mpr h]),
    frobenius_norm_transpose]

private theorem tri_le {B : Mat} (h : ∀ i j, j < i → B i j = 0) :
    ‖B‖ ≤ ‖Bᵀ + B‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [fsq,fsq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply,transpose_apply]
  rcases lt_trichotomy i j with hl|rfl|hl
  · rw [h _ _ hl,zero_add]
  · nlinarith [sq_nonneg (B i i)]
  · rw [h _ _ hl]
    nlinarith [sq_nonneg (B j i)]

theorem Qref_error {z : ℝ} (hz : z ∈ neighborhood) :
    frobeniusNorm (Qref z - Qpoly z) ≤ 150/1000000000 := by
  let Q := Qref z
  let M := Qpoly z
  let B := Qᵀ * M - 1
  have hq : Qᵀ * Q = 1 := Qref_orthogonal hz
  have hqt : Q * Qᵀ = 1 := mul_eq_one_comm.mpr hq
  have hid : Bᵀ * B = Mᵀ * M - (Qᵀ * M)ᵀ - Qᵀ * M + 1 := by
    simp only [B, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hqt, Matrix.one_mul]
    abel
  have small : ‖B‖ ≤ 1/2 := by
    have ht : (Qᵀ * M).trace ≥ 7*(985/1000) := by
      have h : ∑ _ : AO, (985/1000:ℝ) ≤ ∑ i, (Qᵀ * M) i i :=
        Finset.sum_le_sum fun i _ => (diagonal_lower hz i).le
      simpa [trace,AO] using h
    have hm : (Mᵀ * M).trace ≤ 7*(1+1/10000) := by
      have h : ∑ i, (Mᵀ * M) i i ≤ ∑ _ : AO, (1+(1:ℝ)/10000) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := (abs_le.mp (initial_bound hz i i)).2
        rw [ite_eq_left rfl] at hi
        change (Qpoly z)ᵀ i ⬝ᵥ (Qpoly z)ᵀ i ≤ _
        linarith
      simpa [trace,AO,mul_add] using h
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    rw [fsq_trace,hid,trace_add,trace_sub,trace_sub,trace_transpose,trace_one]
    norm_num [AO]
    linarith
  have hG : ‖Mᵀ*M - 1‖ ≤ 120/1000000000 := gram_norm hz
  have ha : Bᵀ + B = Mᵀ*M - 1 - Bᵀ * B := by
    rw [hid]
    simp only [B, transpose_sub, transpose_one]
    abel
  have hb : ‖B‖ ≤ 120/1000000000 + ‖B‖ * ‖B‖ := by
    apply (tri_le (B := B) (upper hz)).trans
    rw [ha]
    apply (norm_sub_le ..).trans
    exact add_le_add hG (by simpa only [frobenius_norm_transpose] using frobenius_norm_mul Bᵀ B)
  have mid : ‖B‖ ≤ 240/1000000000 := by nlinarith [norm_nonneg B]
  have fine : ‖B‖ ≤ 150/1000000000 := by nlinarith [norm_nonneg B]
  change ‖Q - M‖ ≤ _
  rw [norm_sub_rev, ← fleft (Q := Qᵀ) (by rw [transpose_transpose,hqt]), Matrix.mul_sub,hq]
  exact fine

theorem skew_frob (κ : V) : ‖skew κ‖^2 = 2*‖κ‖^2 := by
  rw [fsq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_seven,skew]
  norm_num
  ring

theorem cayley_error (κ : V) : frobeniusNorm (cayley κ - 1) ≤ 3*‖κ‖ := by
  have hc : cayley κ * (1 + skew κ) = 1 - skew κ := by
    rw [cayley,Matrix.mul_assoc,nonsing_inv_mul _ (skew_unit κ), Matrix.mul_one]
  rw [Matrix.mul_add,Matrix.mul_one] at hc
  have h : cayley κ - 1 = -(skew κ + cayley κ * skew κ) := by
    exact sub_eq_iff_eq_add.mpr (by
      calc
        _ = 1 - skew κ - cayley κ * skew κ := eq_sub_iff_add_eq.mpr hc
        _ = _ := by abel)
  change ‖cayley κ - 1‖ ≤ _
  rw [h, norm_neg]
  apply (norm_add_le ..).trans
  rw [fleft (cayley_orthogonal κ)]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  nlinarith [skew_frob κ, sq_nonneg ‖κ‖]

theorem orbital_tube {z : ℝ} (hz : z ∈ neighborhood) {κ : V}
    (hk : κ ∈ closedBall 0 innerRadius) :
    frobeniusNorm (C z κ - Cpoly z) ≤ 3/1000000 := by
  let X := beh2CholeskyInvT z
  let A := Xpoly z
  let Y := cayley κ
  let Q := Qref z
  let L := Qpoly z
  have hx : ‖X - A‖ ≤ 7/10000000 :=
    uniform_bound (fun i j => (Bank.inverse_sound hz i j).2)
  have ha : ‖A‖ ≤ 3 := Xpoly_norm hz
  have hq : ‖Q - L‖ ≤ 150/1000000000 := Qref_error hz
  have h0 : ‖A * L - Cpoly z‖ ≤ 7/10000000 :=
    uniform_bound (fun i j => (Cpoly_approx hz i j).2)
  have hk' : ‖κ‖ ≤ innerRadius := by simpa using hk
  have hy : ‖Y - 1‖ ≤ 3 * innerRadius :=
    (cayley_error κ).trans (mul_le_mul_of_nonneg_left hk' (by norm_num))
  have h1 : ‖(X - A) * Q * Y‖ ≤ 7/10000000 := by
    rw [fright (cayley_orthogonal κ), fright (Qref_orthogonal hz)]
    exact hx
  have h2 : ‖A * Q * (Y - 1)‖ ≤ 3 * (3 * innerRadius) := by
    apply (frobenius_norm_mul ..).trans
    rw [fright (Qref_orthogonal hz)]
    exact mul_le_mul ha hy (norm_nonneg _) (by norm_num)
  have h3 : ‖A * (Q - L)‖ ≤ 3 * (150/1000000000) :=
    (frobenius_norm_mul ..).trans (mul_le_mul ha hq (norm_nonneg _) (by norm_num))
  change ‖X * Q * Y - Cpoly z‖ ≤ _
  rw [show X * Q * Y - Cpoly z =
      (X - A) * Q * Y + A * Q * (Y - 1) + A * (Q - L) + (A * L - Cpoly z) by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]; abel]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h1 h2)) h3)) h0).trans ?_)
  norm_num [innerRadius]

theorem beh2RHFOrbitals_tube (hMixed : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood) :
    frobeniusNorm (beh2RHFOrbitals hMixed z - Cpoly z) ≤ 3/1000000 :=
  orbital_tube hz (coordinates_mem hz)

end Frobenius

theorem frob_entry (M : Mat) (i j : AO) : |M i j| ≤ frobeniusNorm M := by
  rw [frobeniusNorm_eq]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun k => M i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, M l k ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))

def phaseIndex : Fin 4 → AO × AO := ![(1,1),(4,4),(1,2),(6,6)]

private theorem phaseCheck : ∀ a, let p := phaseIndex a
    Chol.safe ((TM.row (cEnv p.1 p.2).coeff).add (TM.rat (3/10))) = true := by
  decide +kernel

private theorem phase_lower {z : ℝ} (hz : z ∈ neighborhood) (p : PolyEnv)
    (h : Chol.safe ((TM.row p.coeff).add (TM.rat (3/10))) = true) :
    1/2 ≤ p.eval z + 3/10 := by
  have ht := Chol.safe_lower (coord_bound hz) (TM.mem_add (TM.mem_row (coord z) p.coeff)
    (TM.mem_rat (3/10) (coord z))) h
  rw [show (↑(3/10 : ℚ) : ℝ) = 3/10 by norm_num] at ht
  exact ht

private theorem phase_pos (M N : Mat) (i j : AO)
    (ht : 1/2 ≤ N i j + 3/10) (h : frobeniusNorm (M - N) ≤ 3/1000000) : 0 < M i j := by
  have he := (abs_le.mp ((frob_entry (M - N) i j).trans h)).1
  rw [Matrix.sub_apply] at he
  linarith only [ht, he]

private theorem phase_of_checks {z : ℝ} (hz : z ∈ neighborhood)
    (M : Mat) (P : AO → AO → PolyEnv) (idx : Fin 4 → AO × AO)
    (hc : ∀ a, let p := idx a
      Chol.safe ((TM.row (P p.1 p.2).coeff).add (TM.rat (3/10))) = true)
    (N : Mat) (hN : N = Matrix.of (fun i j => (P i j).eval z))
    (ht : frobeniusNorm (M - N) ≤ 3/1000000)
    (a : Fin 4) : 0 < M (idx a).1 (idx a).2 := by
  subst N
  exact phase_pos M (Matrix.of fun i j => (P i j).eval z) (idx a).1 (idx a).2
    (phase_lower hz (P (idx a).1 (idx a).2) (hc a)) ht

section
attribute [local irreducible] beh2RHFOrbitals cEnv phaseIndex Chol.safe

theorem beh2RHFOrbitals_phase (hMixed : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood)
    (a : Fin 4) :
    0 < beh2RHFOrbitals hMixed z (phaseIndex a).1 (phaseIndex a).2 := by
  have eq : Cpoly z = Matrix.of (fun i j => (cEnv i j).eval z) := rfl
  have hp := phase_of_checks hz (beh2RHFOrbitals hMixed z) cEnv phaseIndex phaseCheck
    (Cpoly z) eq (beh2RHFOrbitals_tube hMixed hz)
  exact hp a
end

def Block (M : Mat) := ∀ i j, CCBeH2Integrals.Sym.irrep i ≠ CCBeH2Integrals.Sym.irrep j →
  M i j = 0

open CCBeH2Integrals.Sym in
theorem Block.mul {A B : Mat} (ha : Block A) (hb : Block B) : Block (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : irrep i = irrep k
  · rw [hb k j (he ▸ h),mul_zero]
  · rw [ha i k he,zero_mul]

open CCBeH2Integrals.Sym in
theorem Block.inv {A : Mat} (ha : Block A) (h : IsUnit A.det) : Block A⁻¹ := by
  let _ := Classical.choice ((isUnit_iff_isUnit_det A).mpr h).nonempty_invertible
  have ht : A.BlockTriangular irrep := fun i j hij => ha i j hij.ne'
  have hu : A.BlockTriangular (fun i => OrderDual.toDual (irrep i)) :=
    fun i j hij => ha i j (ne_of_lt (show irrep i < irrep j from hij))
  intro i j hij
  rcases hij.lt_or_gt with hl|hl
  · exact blockTriangular_inv_of_blockTriangular hu hl
  · exact blockTriangular_inv_of_blockTriangular ht hl

open CCBeH2Integrals.Sym in
private theorem gs_block (z : ℝ) (n : ℕ) : Block (gs z n) := by
  induction n with
  | zero =>
    have check : ∀ i j, irrep i ≠ irrep j → (qEnv j i).coeff = [] := by decide +kernel
    intro i j h
    simp only [gs,transpose_apply,Qpoly,PolyEnv.eval,check i j h,TM.value,zero_div]
  | succ n ih =>
    rw [gs]
    split
    · rename_i hn
      let k : AO := ⟨n,hn⟩
      intro i j h
      change project (gs z n) k i j = 0
      unfold project
      split
      · rename_i he
        subst i
        rw [Pi.smul_apply,ih k j h,smul_zero]
      · rw [Pi.sub_apply,ih i j h, Pi.smul_apply]
        by_cases he : irrep k = irrep j
        · have ho : gs z n i ⬝ᵥ gs z n k = 0 := by
            apply Finset.sum_eq_zero
            intro l _
            by_cases hl : irrep i = irrep l
            · rw [ih k l (by rw [he, ← hl]; exact h.symm),mul_zero]
            · rw [ih i l hl,zero_mul]
          rw [ho,zero_div,zero_smul,sub_zero]
        · rw [ih k j he,smul_zero,sub_zero]
    · exact ih

open CCBeH2Integrals.Sym in
theorem chol_block (z : ℝ) : Block (beh2CholeskyInvT z) := by
    have hu : ∀ i j, irrep i ≠ irrep j → Chol.unit i j = F.rat 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (h rfl).elim
    intro i j h
    rw [beh2CholeskyInvT,mul_diagonal,Chol.U,hu i j h]
    simp [F.rat,F.const,K.rat]

theorem Qref_block (z : ℝ) : Block (Qref z) := fun i j h => gs_block z 7 j i h.symm

theorem Qpoly_block (z : ℝ) : Block (Qpoly z) := fun i j h => gs_block z 0 j i h.symm

open CCBeH2Integrals.Sym in
theorem cayley_block (κ : V) : Block (cayley κ) := by
  have hs : Block (skew κ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (h rfl).elim
  have hp : Block (1 + skew κ) := by
    intro i j h
    rw [Matrix.add_apply, one_apply_ne (ne_of_apply_ne irrep h), hs i j h,zero_add]
  have hm : Block (1 - skew κ) := by
    intro i j h
    rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne irrep h), hs i j h,sub_zero]
  exact hm.mul (hp.inv (skew_unit κ))

theorem C_block (z : ℝ) (κ : V) : Block (C z κ) :=
  ((chol_block z).mul (Qref_block z)).mul (cayley_block κ)

def triangular (z : ℝ) := (Qref z)ᵀ * Qpoly z
def correction (z : ℝ) (κ : V) := (triangular z)⁻¹ * cayley κ

section
open scoped Matrix.Norms.Frobenius

theorem triangular_bound {z : ℝ} (hz : z ∈ neighborhood) :
    ‖1 - triangular z‖ ≤ 150/1000000000 := by
  have h : 1 - triangular z = (Qref z)ᵀ * (Qref z - Qpoly z) := by
    rw [Matrix.mul_sub,Qref_orthogonal hz,triangular]
  rw [h,fleft (Q := (Qref z)ᵀ) (by
    rw [transpose_transpose]; exact mul_eq_one_comm.mpr (Qref_orthogonal hz))]
  exact Qref_error hz

theorem triangular_unit {z : ℝ} (hz : z ∈ neighborhood) :
    IsUnit (triangular z).det := by
  have h := isUnit_one_sub_of_norm_lt_one ((triangular_bound hz).trans_lt (by norm_num))
  rw [sub_sub_cancel] at h
  exact (isUnit_iff_isUnit_det _).mp h

theorem correction_block {z : ℝ} (hz : z ∈ neighborhood) (κ : V) :
    Block (correction z κ) := by
  have ht : Block (Qref z)ᵀ := fun i j h => Qref_block z j i h.symm
  exact ((ht.mul (Qpoly_block z)).inv (triangular_unit hz)).mul (cayley_block κ)

theorem C_factor {z : ℝ} (hz : z ∈ neighborhood) (κ : V) :
    C z κ = beh2CholeskyInvT z * Qpoly z * correction z κ := by
  have he : Qpoly z = Qref z * triangular z := by
    rw [triangular, ← Matrix.mul_assoc, mul_eq_one_comm.mpr (Qref_orthogonal hz),
      Matrix.one_mul]
  rw [C, correction, he, ← Matrix.mul_assoc _ (Qref z) (triangular z),
    ← Matrix.mul_assoc _ (triangular z)⁻¹ _, mul_nonsing_inv_cancel_right _ _ (triangular_unit hz)]

theorem correction_close {z : ℝ} (hz : z ∈ neighborhood) (κ : V) :
    ‖correction z κ - cayley κ‖ ≤ 151/1000000000 := by
  let A := correction z κ
  let Y := cayley κ
  let R := triangular z
  have h : R * A = Y := mul_nonsing_inv_cancel_left _ _ (triangular_unit hz)
  have he : A - Y = (1-R)*(A-Y) + (1-R)*Y := by
    rw [← Matrix.mul_add, sub_add_cancel, Matrix.sub_mul, Matrix.one_mul, h]
  have hi := (norm_add_le ((1-R)*(A-Y)) ((1-R)*Y)).trans
    (add_le_add ((frobenius_norm_mul ..).trans
      (mul_le_mul_of_nonneg_right (triangular_bound hz) (norm_nonneg _)))
      (show ‖(1-R)*Y‖ ≤ 150/1000000000 by
        rw [fright (cayley_orthogonal κ)]
        exact triangular_bound hz))
  rw [← he] at hi
  change ‖A-Y‖ ≤ _
  linarith only [hi]

theorem skew_entry_bound {κ : V} (hk : κ ∈ closedBall 0 innerRadius) (i j : AO) :
    |skew κ i j| ≤ if i = j then 0 else innerRadius := by
  have hc (k : AO) : |κ k| ≤ innerRadius := by
    have h : ‖κ‖ ≤ innerRadius := by simpa using hk
    simpa using (PiLp.norm_apply_le κ k).trans h
  have hr : 0 ≤ innerRadius := by norm_num [innerRadius]
  fin_cases i <;> fin_cases j <;> norm_num [skew] <;> first | exact hc _ | exact hr

theorem correction_bound {z : ℝ} (hz : z ∈ neighborhood) {κ : V}
    (hk : κ ∈ closedBall 0 innerRadius) (i j : AO) :
    |correction z κ i j - (if i = j then 1 else 0)| ≤
      (if i = j then 152 else (362:ℝ)) / 1000000000 := by
  let K := skew κ
  let Y := cayley κ
  have hk' : ‖κ‖ ≤ innerRadius := by simpa using hk
  have hy : ‖Y - 1‖ ≤ 3 * innerRadius :=
    (cayley_error κ).trans (mul_le_mul_of_nonneg_left hk' (by norm_num))
  have hs : ‖K‖ ≤ 2 * innerRadius := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num [innerRadius])
    rw [skew_frob]
    nlinarith [norm_nonneg κ]
  have ht := (frob_entry ((Y-1)*K) i j).trans
    ((frobenius_norm_mul ..).trans (mul_le_mul hy hs (norm_nonneg _) (by norm_num [innerRadius])))
  have hc : Y * (1+K) = 1-K := by
    rw [show Y = (1-K)*(1+K)⁻¹ from rfl, Matrix.mul_assoc, nonsing_inv_mul _ (skew_unit κ),
      Matrix.mul_one]
  rw [Matrix.mul_add,Matrix.mul_one] at hc
  have hprod : (Y-1)*K = 1-K-Y-K := by
    rw [Matrix.sub_mul,Matrix.one_mul,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hc)]
  rw [hprod,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply] at ht
  have ha := (frob_entry _ i j).trans (correction_close hz κ)
  rw [Matrix.sub_apply] at ha
  have hb := skew_entry_bound hk i j
  change |K i j| ≤ _ at hb
  change |correction z κ i j - Y i j| ≤ _ at ha
  by_cases he : i = j <;> simp only [he,ite_true,ite_false,abs_le,innerRadius] at * <;>
    constructor <;> linarith
end

end
end W4_CoupledCluster.CCBeH2RHFBranch
