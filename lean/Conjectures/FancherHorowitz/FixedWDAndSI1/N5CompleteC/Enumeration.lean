import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Classification

/-! Exact sizes of the orbits, independently of the analytic argument.
Each representative is checked for strong connectivity and maximality.
Only ties require a comparison of the underlying arc sets. -/

open Finset Relation
namespace FancherHorowitz.FixedWDAndSI1.N5
abbrev Perm5 := Equiv.Perm V

noncomputable def permutation (p : Nat × Nat) : Perm5 :=
  if h : ∀ i, digit p.2 (digit p.1 i) = i then
    Equiv.ofBijective (digit p.1)
      (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (g := digit p.2) h))
  else Equiv.refl _

noncomputable def permutations : List Perm5 :=
  [(2930,2930), (2430,2430), (2830,2830), (1830,2230), (2230,1830), (1730,1730),
   (2910,2910), (2410,2410), (2710,2790), (1210,2170), (2110,1790), (1110,1670),
   (2790,2710), (1790,2110), (2690,2690), (1190,2070), (1490,1490), (990,1470),
   (2170,1210), (1670,1110), (2070,1190), (1070,1070), (1470,990), (970,970),
   (2926,2926), (2426,2426), (2826,2826), (1826,2226), (2226,1826), (1726,1726),
   (2886,2902), (2386,2402), (2586,2778), (586,2154), (1986,1778), (486,1654),
   (2766,2702), (1766,2102), (2566,2678), (566,2054), (1366,1478), (366,1454),
   (2146,1202), (1646,1102), (1946,1178), (446,1054), (1346,978), (346,954),
   (2902,2886), (2402,2386), (2702,2766), (1202,2146), (2102,1766), (1102,1646),
   (2882,2882), (2382,2382), (2582,2758), (582,2134), (1982,1758), (482,1634),
   (2642,2642), (1142,2022), (2542,2638), (542,2014), (742,1398), (242,1394),
   (2022,1142), (1022,1022), (1922,1138), (422,1014), (722,898), (222,894),
   (2778,2586), (1778,1986), (2678,2566), (1178,1946), (1478,1366), (978,1346),
   (2758,2582), (1758,1982), (2558,2558), (558,1934), (1358,1358), (358,1334),
   (2638,2542), (1138,1922), (2538,2538), (538,1914), (738,1298), (238,1294),
   (1398,742), (898,722), (1298,738), (298,714), (698,698), (198,694),
   (2154,586), (1654,486), (2054,566), (1054,446), (1454,366), (954,346),
   (2134,582), (1634,482), (1934,558), (434,434), (1334,358), (334,334),
   (2014,542), (1014,422), (1914,538), (414,414), (714,298), (214,294),
   (1394,242), (894,222), (1294,238), (294,214), (694,198), (194,194)].map permutation

def encoding (p : Perm5) : ℕ :=
  (p 0).val + 5*(p 1).val + 25*(p 2).val + 125*(p 3).val + 625*(p 4).val

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem perms_nodup : permutations.Nodup :=
  List.Nodup.of_map encoding (by decide +kernel)

theorem perms_all : permutations.toFinset = univ := by
  apply eq_univ_of_card
  rw [List.toFinset_card_of_nodup perms_nodup, Fintype.card_perm, Fintype.card_fin]
  decide +kernel

def reach (es : List Edge) (b : V) : ℕ → V → Bool
  | 0, a => a == b
  | n+1, a => a == b || es.any fun e => e.1 == a && reach es b n e.2

def validRep (es : List Edge) : Bool :=
  decide (es.Nodup ∧ es.length ≤ 8) && (es.all fun e => e.1 != e.2) &&
    decide (∀ i, reach es 0 4 i ∧ reach es i 4 0)

def scoreOf (es : List Edge) := (es.map weight).sum
def permScore (es : List Edge) (p : Perm5) := (es.map fun e => weight (act p e)).sum

noncomputable def maximal (es : List Edge) : Bool :=
  permutations.all fun p =>
    permScore es p < scoreOf es || (es.all fun e => es.contains (act p e))

noncomputable def sizeOfOrbit (es : List Edge) :=
  120 / (permutations.filter fun p => permScore es p == scoreOf es).length

theorem all_valid : catalogue.all validRep = true := by decide +kernel

theorem ordered : (catalogue.map scoreOf).Nodup := by
  have h : (catalogue.map scoreOf).IsChain (· < ·) := by decide +kernel
  exact h.pairwise.imp fun h => ne_of_lt h

theorem all_maximal : catalogue.all maximal = true := by decide +kernel

theorem sum_sizes : (catalogue.map sizeOfOrbit).sum = 34059 := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
