import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412ChevalleySlice
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412NullconeCore

/-! # Unconditional zero-premise affine complete intersection and Segre sum for Z(4,12)

Combines the Chevalley slice theorem (`CCZ412ChevalleySlice`) and the finite 94-orbit
classification of nilpotent elements (`CCZ412NullconeCore`) to discharge both remaining
fields of `Z412TwoGITPremises` (`CCZ412TwoPremiseReduction`), establishing with zero external
premises the affine Krull dimension (`zeroDim z412ZeroLocus = 98`) and exact Segre finite sum
(`118059162071741130342399`); geometric `CCdeg` identification bridges via `hreg` and Sverrisdóttir Thm 6.1.
-/

set_option autoImplicit false

open MvPolynomial
open W4_CoupledCluster.CCZ412CompleteIntersection W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412AGReduction W4_CoupledCluster.CCZ412CasimirInvariants
open W4_CoupledCluster.CCZ412TwoPremiseReduction
open W4_CoupledCluster.CCZ412ChevalleySlice W4_CoupledCluster.CCZ412NullconeCore

namespace W4_CoupledCluster.CCZ412NullconeClassification

noncomputable section

theorem z412_nullcone_classification (x : Z412Alpha)
    (hx : ∀ i : Fin 7, aeval x (z412CasimirPoly i) = 0) :
    x = 0 ∨ ∃ i : Fin 94, x ∈ sl8Orbit i := by
  obtain ⟨hWC, hCW⟩ := z412_nullcone_matrix_nilpotent x hx
  exact z412_nullcone_classification_of_nilpotent x hWC hCW

theorem z412_two_git_premises : Z412TwoGITPremises where
  chevalley_image_subset := z412_chevalley_image_subset
  nullcone_classification := z412_nullcone_classification

theorem z412_complete_intersection_unconditional :
    (∀ k : Fin 29, krullDim 70 (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    incidenceDim ≤ 83 ∧ zeroDim z412ZeroLocus = 98 :=
  z412_complete_intersection_of_two_git z412_two_git_premises

theorem z412_ccdeg_unconditional :
    zeroDim z412ZeroLocus = 98 ∧
    (∑ k ∈ Finset.range 169, (2 : ℕ) ^ min k 70) = 118059162071741130342399 :=
  z412_ccdeg_of_two_git z412_two_git_premises

end

end W4_CoupledCluster.CCZ412NullconeClassification
