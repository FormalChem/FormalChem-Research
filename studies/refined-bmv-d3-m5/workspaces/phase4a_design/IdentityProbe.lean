import PackedIdentity
open Phase4A
example : source 0 #[3] #[2] #[1] #[4] 1 = 2 := by decide +kernel
example : source 1 #[3] #[2] #[1] #[4] 1 = 0 := by decide +kernel
example : (shift 19 5000 == shift 19 5000) = true := by decide +kernel
