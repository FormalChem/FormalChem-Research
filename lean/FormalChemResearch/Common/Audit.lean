module

public import FormalChemResearch.Common.Main
import FormalChem.MaterialsAndSolidState.CrystalPacking
import FormalChem.Foundations.SylvesterInertia
import FormalChem.Foundations.SchurComplement

public section
open FormalChemResearch.Common

#print axioms Chemlib.ComputationalChemistry.Equivariance.force_orthogonal_equivariant
#print axioms FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_contact
#print axioms FormalChem.Foundations.SylvesterInertia.inertia_congruence
#print axioms FormalChem.Foundations.SylvesterInertia.stationaryHessian_coordinateChange
#print axioms FormalChem.Foundations.SchurComplement.block_posSemidef_iff
#print axioms QInterval.mem_point
#print axioms QInterval.width_nonneg
#print axioms QInterval.midpoint_bounds
#print axioms QInterval.mem_midpoint
#print axioms QInterval.down_le
#print axioms QInterval.le_up
#print axioms QInterval.mem_outward
#print axioms QInterval.mem_add
#print axioms QInterval.mem_neg
#print axioms QInterval.mem_sub
#print axioms QInterval.mem_hull_left
#print axioms QInterval.mem_hull_right
#print axioms QInterval.mem_between
#print axioms QInterval.mem_linear
#print axioms QInterval.mem_scaleQ
#print axioms QInterval.mem_mul
#print axioms QInterval.mem_inv_pos
#print axioms QInterval.mem_inv_neg
#print axioms QInterval.mem_pow
#print axioms QInterval.mem_unitExp
#print axioms QInterval.mem_expPoint
#print axioms QInterval.mem_exp
#print axioms PairSpec.differentiable
#print axioms lj12_6_energy
#print axioms ljPaper_energy
#print axioms lj_rescale
#print axioms well_min
#print axioms lj_min
#print axioms lj_attains
#print axioms lj12_6_minimum
#print axioms ljPaper_minimum
#print axioms morse_min
#print axioms morse_minimum
#print axioms well_left
#print axioms well_right
#print axioms lj_decreasing
#print axioms lj_increasing
#print axioms morse_decreasing
#print axioms morse_increasing
#print axioms QInterval.mem_sqrtPoint
#print axioms QInterval.mem_sqrt
#print axioms QInterval.mem_evalWell
#print axioms QInterval.mem_evalLJ
#print axioms QInterval.mem_lj12_6
#print axioms QInterval.mem_ljPaper
#print axioms QInterval.mem_morse
#print axioms sqDist_rigid
#print axioms collisionFree_rigid
#print axioms pairSum_rigid
#print axioms sqDist_permute
#print axioms collisionFree_permute
#print axioms pairSum_permute
#print axioms pairSum_translation
#print axioms pairSum_O3
#print axioms Split.cover
#print axioms noOpenLeaves
#print axioms checkTree_sound
#print axioms forest_sound
#print axioms checkForest_sound
#print axioms sqDist_nonneg
#print axioms sqDist_eq_zero
#print axioms collisionFree_iff
#print axioms lj_separation
#print axioms morse_separation
