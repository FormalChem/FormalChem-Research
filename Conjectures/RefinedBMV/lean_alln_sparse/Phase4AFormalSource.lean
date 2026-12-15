import Phase4AOuterSound
import Phase4AHornerSound
import Phase4ATreeA
import Phase4ATreeB
import Phase4ATreeZ
import Phase4ATreeP
namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial Phase4ASource
noncomputable section

abbrev TreeGroups := List (Nat × Nat × Phase4AHorner)
def treeGroups (trees : TreeGroups) : List Group := trees.map fun (m,r,t) => (m,r,t.poly)
def sourceOuter (trees : TreeGroups) := layers (treeGroups trees)

def gapFour : Outer := layer (0,0,(X (1 : Fin 5) : Poly)^4)
def sourceSquare : Outer :=
  (sourceOuter treeZ)^2 * sourceOuter treeA * (sourceOuter treeB)^3 -
  ((sourceOuter treeP)^2) * gapFour

def packedCoords (j : Fin 5) := (2:ℤ)^(44*([1,15,165,3135,31350][j.val]?.getD 0))

theorem pack_horner (t : Phase4AHorner) : pack t.poly = t.eval packedCoords := by
  unfold Phase4AHorner.poly
  rw [Phase4AHorner.map_eval]
  apply congrArg (fun f => t.eval f)
  funext j
  change MvPolynomial.eval _ (X j) = _
  rw [MvPolynomial.eval_X]
  have eq : stride j = [1,15,165,3135,31350][j.val]?.getD 0 := by fin_cases j <;> decide +kernel
  rw [eq]
  exact (pow_mul (2:ℤ) 44 _).symm

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
