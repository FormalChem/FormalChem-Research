import SourceTransfer
import Identity311
import Identity221
import Identity212
import Identity113_1_8_212
import Identity113_1_014
import Identity122_1_212
import Identity122_3_2_032
import Identity131_2_3_221
import Identity131_6_041
namespace RefinedBMV.Phase5R5
open RefinedBMV.Phase5R5.Kronecker

theorem source_identity (n : ℕ) : SourceIdentity n :=
  source_identity_of_checks n
    identity311
    identity221
    identity212
    identity113_1_8_212
    identity113_1_014
    identity122_1_212
    identity122_3_2_032
    identity131_2_3_221
    identity131_6_041

end RefinedBMV.Phase5R5
