import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Relabel

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

abbrev PermId := Fin 120

/-- Each entry holds the images and inverse images as two 15-bit fields. -/
private def permutations : ℕ :=
  0x5380a70151909c05a81170189a05c05c4507018d221c08b80b5023190d40ca81950429b0540cc4585042d321409981330285a0cc0d181a30445b08c0e149830465340c09c2531028ca2c40d425a1044cb2840e229910468b44421380a8c85190a321a8118c889a06321c4508c88d222340b80c4d031911360a8214e029c05360c4604e02d42134198142d085a10b6118222e045c08b6214a02e065440b41c2540d08ca3036142620e04cc2836222a10e068c44328380b88a1190e22c281988c09b0622c445888c0d322244380c69111911a6428216a109c05a6444606a10d421a4c181c29405b10a6818232a205c0ca7014e02a305460a4c425c0940cb3026842630a20cc2c27022e10a308c64229881384a81a0e12d081a84c41b0a12e049884c61342145881465181a11965082266141c0996604a06616144194c881c45421b11168882346221c0d17084e04632146114e029c05460b5016a02a306260c4c17102e206340c68129c05380a8c22e02d405a80c4c32a02e209980c68346045c0546118c23186540626214c42986620a16216844584cc05c4142c331068c0634222c42d070a0e14232846504e109c2146435086a10a32226444c87110e2223444688

def forward (k : PermId) := atVertex (permutations >>> (30*k.val))
def backward (k : PermId) := atVertex (permutations >>> (30*k.val+15))

theorem inverses : ∀ (k : PermId) (v : V),
    backward k (forward k v) = v ∧ forward k (backward k v) = v := by
  decide +kernel

def perm (k : PermId) : Equiv.Perm V :=
  ⟨forward k, backward k, fun v => (inverses k v).1, fun v => (inverses k v).2⟩

def roots : List I := [0, 1, 5, 6, 7, 20, 21, 25, 26]

/-- For each tree at root zero, store the target tree and a relabelling fixing zero. -/
private def reductions : ℕ :=
  0x4941e544952064885225459a2c54a1a2218595126849920688871a6478524689951e1869a1e1ca07241ca812e54a9a205451a20188991050715105480522685151068419201c99a2a1c619245461a261c7051c187072804a951e6479a2c68b872e68a151c6471a2c1c6950e6868618543140c546850c683950c646871818605181c9010664485066848708682950a18507081c5810a68587046411a0854287101440708185010268195061801a0064095061c11500540140614106041c1050804387021c4810c1c3050218381001c006001408110043010004000

def first (i : I) : I :=
  ⟨(reductions >>> (14*i.val)) % 128 % 125, Nat.mod_lt _ (by decide)⟩

def normalize (i : I) : Equiv.Perm V :=
  perm ⟨(reductions >>> (14*i.val+7)) % 128 % 120, Nat.mod_lt _ (by decide)⟩

theorem reduction : ∀ i : I, first i ∈ roots ∧ (normalize i).symm 0 = 0 ∧
    ∀ v, parent 0 (first i) v = normalize i (parent 0 i ((normalize i).symm v)) := by
  decide +kernel

end FancherHorowitz.FixedWDAndSI1.K5Orbital
