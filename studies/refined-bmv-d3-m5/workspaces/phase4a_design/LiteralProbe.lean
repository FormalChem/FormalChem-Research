import PackedLiteral
open Phase4A
noncomputable def sample : Int := packedFixture 8 "0:1,2:-5,80:2,150:11"
example : (sample == 1 - shift 5 16 + shift 2 640 + shift 11 1200) = true := by decide +kernel
