import Phase4AChartSound
import Phase4ACutoffs
import Phase4ACommonTerms
import Phase4AOriginalTerms
import Phase4AChartTerms

namespace RefinedBMV.AllNCubic.Interior
noncomputable section

def phase4aDecode (w : Nat) : Term :=
  let digit (j : Nat) := (w >>> (5*j)) % 32
  let c : Int := if (w >>> 35) % 2 = 0 then (w >>> 36 : Nat) else -((w >>> 36 : Nat) : Int)
  ⟨⟨-(digit 0 : Int), digit 2, digit 4⟩, ⟨-(digit 1 : Int), digit 3, digit 5⟩,
   fun e => (c : ℝ) * e ^ digit 6⟩

def phase4aCount : Nat := 149732
def phase4aQChartCount : Nat := 146747

def phase4aCommon (i : Fin 139273) := phase4aDecode (Phase4ACommonTermsWord i.val)

def phase4aZeroTerm (chart : Bool) (i : Fin (phase4aZeroSector chart).length) : Term :=
  let ga := (phase4aZeroSector chart)[i.val]
  ga.1.term ga.2

def phase4aTerm (j : Fin phase4aCount) : Term :=
  Fin.addCases (motive := fun _ => Term) phase4aCommon (fun i : Fin 10459 => phase4aZeroTerm false (i.cast phase4aZeroSize_false.symm)) j

def phase4aQChartTerm (j : Fin phase4aQChartCount) : Term :=
  Fin.addCases (motive := fun _ => Term) phase4aCommon (fun i : Fin 7474 => phase4aZeroTerm true (i.cast phase4aZeroSize_true.symm)) j

end
end RefinedBMV.AllNCubic.Interior
