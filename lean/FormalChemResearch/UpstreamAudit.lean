module

import Chemlib
import FormalChem
-- FormalChem's root is empty in v0.6.2.
import FormalChem.Composition.ExperimentalFalsification
import FormalChem.Dynamics.CenterManifold
import FormalChem.Electrochemistry.CellEfficiency
import FormalChem.Foundations.AlgebraicConnectivity
import FormalChem.MaterialsAndSolidState.CrystalPacking
import FormalChem.QuantumChemistry.CoupledCluster
import FormalChem.Structure.AlkaneIsomers

#print axioms Chemlib.Foundations.ChemicalMixture
#print axioms Chemlib.Foundations.Units.Quantity
#print axioms Chemlib.Thermodynamics.ThermodynamicPhase
#print axioms Chemlib.Kinetics.ReactionNetworkSystem
#print axioms Chemlib.QuantumChemistry.Operators.QuantumHamiltonianSystem

#print axioms Chemlib.Kinetics.ReactionNetwork.deficiency_zero_iff_count
#print axioms Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp.kato_rellich
#print axioms Chemlib.QuantumChemistry.Hydrogen.Atom.balmer
#print axioms Chemlib.StatisticalMechanics.LatticeThermodynamicLimit.Potential.grand_concave
#print axioms Chemlib.ComputationalChemistry.CoupledClusterExponential.model_exists

#print axioms FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction
#print axioms FormalChem.Composition.ExperimentalFalsification.debyeHuckel_falsification
#print axioms FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_greatest
#print axioms FormalChem.Foundations.AlgebraicConnectivity.pathThree_lambdaTwo
