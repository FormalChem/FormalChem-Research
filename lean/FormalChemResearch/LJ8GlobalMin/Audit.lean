module

public import FormalChemResearch.LJ8GlobalMin.Main

/-!
# Axiom audit for the v4 `lj8-global-optimality` formal layer

Every headline theorem of Part I (LJ8) and Part II (LJ9) must depend only on
the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
-/

@[expose] public section

open FormalChemResearch.Common
open FormalChemResearch.LJ8GlobalMin

#print axioms FormalChemResearch.LJ8GlobalMin.energy_width
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_Cs_witness_upper_bound
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_D2d_witness_upper_bound
#print axioms FormalChemResearch.LJ8GlobalMin.csConfig_reflection
#print axioms FormalChemResearch.LJ8GlobalMin.energy_eq_sum_unordered
#print axioms FormalChemResearch.Common.pairSum_permute
#print axioms FormalChemResearch.Common.pairSum_rigid
#print axioms FormalChemResearch.LJ8GlobalMin.stationary_of_globalMinimizer
#print axioms FormalChemResearch.LJ8GlobalMin.ljPair_ge_neg_one
#print axioms FormalChemResearch.LJ8GlobalMin.ljPair_lt_neg_quarter_of_le_qlow
#print axioms FormalChemResearch.LJ8GlobalMin.rmin_9013_eliminates_short_weak
#print axioms FormalChemResearch.LJ8GlobalMin.energy_virial_shift
#print axioms FormalChemResearch.LJ8GlobalMin.Stationary.axial
#print axioms FormalChemResearch.LJ8GlobalMin.Stationary.balance8
#print axioms FormalChemResearch.LJ8GlobalMin.stationary_axial_force_balance
#print axioms FormalChemResearch.LJ8GlobalMin.lp_dual_certificate_sound
#print axioms FormalChemResearch.LJ8GlobalMin.farkas_certificate_sound
#print axioms FormalChemResearch.LJ8GlobalMin.traceless_tensor_gram_psd8
#print axioms FormalChemResearch.LJ8GlobalMin.centered_gram_psd
#print axioms FormalChemResearch.LJ8GlobalMin.rank3_distance_moment_ineq
#print axioms FormalChemResearch.LJ8GlobalMin.weak_edge_count_le
#print axioms FormalChemResearch.LJ8GlobalMin.weak_incident_count_lower_bound
#print axioms FormalChemResearch.LJ8GlobalMin.qeval_targetRow
#print axioms FormalChemResearch.LJ8GlobalMin.tensorMatrix_nonneg
#print axioms FormalChemResearch.LJ8GlobalMin.rowLower_sound
#print axioms FormalChemResearch.LJ8GlobalMin.Scalar.sound
#print axioms FormalChemResearch.LJ8GlobalMin.passes_sound
#print axioms FormalChemResearch.LJ8GlobalMin.sum_qOf_ljPair
#print axioms FormalChemResearch.LJ8GlobalMin.sum_qOf_tau_zero
#print axioms FormalChemResearch.LJ8GlobalMin.dualCert_sound
#print axioms FormalChemResearch.LJ8GlobalMin.checkLeaf_sound
#print axioms FormalChemResearch.LJ8GlobalMin.tree_excludes
#print axioms FormalChemResearch.LJ8GlobalMin.rootBox_mem
#print axioms FormalChemResearch.LJ8GlobalMin.candidateMask_mirror
#print axioms FormalChemResearch.LJ8GlobalMin.weak_mirror_candidate
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_sublevel_rmin_83647
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_sublevel_rmin_5_6
#print axioms FormalChemResearch.LJ8GlobalMin.two_center_bound
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_sublevel_diameter_bound
#print axioms FormalChemResearch.LJ8GlobalMin.stationary_iff_stationaryF
#print axioms FormalChemResearch.LJ8GlobalMin.global_optimality_and_uniqueness_of_stationary_gluing
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_global_optimality_and_uniqueness_of_non_candidate
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_global_optimality_and_uniqueness_of_non_candidate_witness
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_floor_of_assembly
#print axioms FormalChemResearch.LJ9GlobalMin.c2v_witness
#print axioms FormalChemResearch.LJ9GlobalMin.attain
#print axioms FormalChemResearch.LJ9GlobalMin.lj9_global_optimality_and_uniqueness
#print axioms FormalChemResearch.LJ9GlobalMin.deletion_bound
#print axioms FormalChemResearch.LJ9GlobalMin.lj9_l8_floor
#print axioms FormalChemResearch.LJ9GlobalMin.deletion_bound_with_lj8

/-! ### Part I — unconditional migrated layer (L5/L6/L7/LJ8) -/

#print axioms FormalChemResearch.LJ8GlobalMin.lj5_energy_lower_bound
#print axioms FormalChemResearch.LJ8GlobalMin.lj6_energy_lower_bound
#print axioms FormalChemResearch.LJ8GlobalMin.lj7_energy_lower_bound
#print axioms FormalChemResearch.LJ8GlobalMin.legacy_collisionFree_iff
#print axioms FormalChemResearch.LJ8GlobalMin.legacy_ljEnergy_eq_energy
#print axioms FormalChemResearch.LJ8GlobalMin.legacy_globalMinimizer_iff
#print axioms FormalChemResearch.LJ8GlobalMin.legacy_congruent_iff
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_global_optimality_and_uniqueness_unconditional
#print axioms FormalChemResearch.LJ8GlobalMin.lj8_global_optimality_and_uniqueness_v4_of_nonCandidate
#print axioms UnconditionalSubclusters.lj3d_n5_energy_lower_bound
#print axioms UnconditionalSubclusters.lj3d_n6_energy_lower_bound
#print axioms UnconditionalSubclusters.lj3d_n7_energy_lower_bound
#print axioms Pure3DLJ6.lj3d_n6_main
#print axioms Pure3DLJ7.lj3d_n7_energy_lower_bound
#print axioms Pure3DLJ8.lj8_candidate_exterior
#print axioms Pure3DLJ8.lj8_candidate_unique
#print axioms Pure3DLJ8.lj8_candidate_minimizer
#print axioms Pure3DLJ8.nonCandidate_of_hasMask
#print axioms Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate

/-! ### Part I — checker `gram` factors and integer refit weights -/

#print axioms FormalChemResearch.LJ8GlobalMin.gramForm_nonneg
#print axioms FormalChemResearch.LJ8GlobalMin.termRow_nonneg
#print axioms FormalChemResearch.LJ8GlobalMin.termsRow_nonneg
#print axioms FormalChemResearch.LJ8GlobalMin.dualCert_sound

/-! ### Part I — in-tree replay core -/

#print axioms AllNonCandidate.has_weakMask
#print axioms AllNonCandidate.chooseBest
#print axioms AllNonCandidate.compare
#print axioms AllNonCandidate.weighted
#print axioms AllNonCandidate.weightedSquare

/-! ### Part II — migrated legacy `LJ9GlobalMin` layer -/

#print axioms LJ9GlobalMin.c2v_witness
#print axioms LJ9GlobalMin.attain
#print axioms LJ9GlobalMin.weak_max
#print axioms LJ9GlobalMin.deletion_bound
#print axioms LJ9GlobalMin.lj9_global_optimality_and_uniqueness
#print axioms LJ9GlobalMin.stationary_force
#print axioms LJ9GlobalMin.stationary_virial_zero
#print axioms LJ9GlobalMin.shifted_floor
#print axioms LJ9GlobalMin.block_floor
#print axioms LJ9GlobalMin.seven_bounds
#print axioms LJ9GlobalMin.lj9_invariant
#print axioms LJ9GlobalMin.energy_half_sum
