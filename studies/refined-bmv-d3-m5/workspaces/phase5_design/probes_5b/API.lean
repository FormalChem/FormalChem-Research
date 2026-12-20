import ArakiLiebThirring
open RefinedBMV Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
#check wordAvg_eq_compAvg
#check path_expansion_re
#check evenTrace_unitary
#check wordAvg_unitary
#check deltaKernel_perm
#check deltaKernel_nonneg
#check trace_exp_add_le_trace_pow
#check conjectureE_implies_conjectureL
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary
#check Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues
#check Matrix.PosSemidef.eigenvalues_nonneg
#check Matrix.PosDef.isStrictlyPositive
#check Matrix.PosSemidef.mul_mul_conjTranspose_same
#check CFC.rpow_eq_cfc_real
#check CFC.cfc_rpow
#check CFC.exp_log
#check CFC.log_exp
#check Matrix.exp_nsmul
#check Matrix.exp_add_of_commute
#check NormedSpace.expSeries_hasSum_exp
#check NormedSpace.expSeries_summable'
#check Real.exp_sub_sum_range_isBigO_pow
#check Real.abs_exp_sub_one_sub_id_le
#check Complex.norm_exp_sub_sum_le_norm_mul_exp
#check Matrix.l2_opNorm_mulVec
#check Matrix.l2_opNorm_diagonal
#check Matrix.frobenius_norm_def
#check Matrix.trace_mul_cycle
#check Matrix.det_fin_three
#check Finset.sum_bij
#check Finset.sum_le_sum
#check Finset.sum_mul_sum
#check Finset.Nat.sum_antidiagonal_eq_sum_range_succ
#check Metric.diam
#check iteratedDeriv
#check HasSum.mul_eq
#check Real.geom_mean_le_arith_mean_weighted
#print axioms RefinedBMV.path_expansion_re
#print axioms RefinedBMV.conjectureE_implies_conjectureL
