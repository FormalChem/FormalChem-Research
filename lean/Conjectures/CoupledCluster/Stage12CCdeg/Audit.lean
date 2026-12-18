import Conjectures.CoupledCluster.Stage12CCdeg.Criterion
import Conjectures.CoupledCluster.Stage12CCdeg.HilbertFactors
import Conjectures.CoupledCluster.Stage12CCdeg.Irreducible
import Conjectures.CoupledCluster.Stage12CCdeg.Leading
import Conjectures.CoupledCluster.Stage12CCdeg.Quadric
import Lean

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  let mut deps : Std.HashSet Name := {}
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Conjectures.CoupledCluster.Stage12CCdeg).isPrefixOf mod do continue
    for decl in data.constants do
      names := names.insert decl.name
      for a in ← Lean.collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected dependency of {decl.name} on {a}"
        deps := deps.insert a
    IO.println s!"{mod} {data.constants.size} declarations"
  if names.isEmpty then throwError "no Stage 12 declarations found"
  IO.println s!"Lean.collectAxioms unique={names.size} union={deps.toList} nonstandard=0"

open W4_CoupledCluster.Stage12CCdeg

#print axioms graph_bijection
#print axioms ccsd_ccdeg_eq_rootCount
#print axioms ccsd_33_weight_products
#print axioms ccsd_34_weight_products
#print axioms ccsd_35_weight_products
#print axioms ccsd_44_weight_products
#print axioms cubic33_open_nonempty
#print axioms ccsd_33_ccdeg_eq_three
#print axioms leading34_vanish
#print axioms ccsd_34_leading_forms_not_regular
#print axioms ccsd_33_irreducible
#print axioms ccsd_34_irreducible
#print axioms ccsd_35_irreducible
#print axioms ccsd_44_two_components
#print axioms ccsd_44_singles_off_degree_two
#print axioms good44_nonempty
#print axioms naiveFultonCICCdeg_not_CCdeg
#print axioms z410_bilinear
#print axioms z410_iff
#print axioms z410_rank_le_56
#print axioms plane_coefficients
#print axioms plane_minor
#print axioms plane_injective
#print axioms plane_dimension
#print axioms fullChart_of_polar
#print axioms z410_L_containment
#print axioms degree27_count
#print axioms b8_criterion
#print axioms b8_rank54_on_L_over_Fp
#print axioms rank54_charZero_of_evaluation
#print axioms b8_codim_D8_ge_four
#print axioms incidence8_dimension
#print axioms z511_no_excess_over_D8
