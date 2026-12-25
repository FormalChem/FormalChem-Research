module

public import FormalChem.QuantumChemistry.CoupledCluster
public import FormalChem.QuantumChemistry.CoupledCluster.PairModel
public import Chemlib.ComputationalChemistry.CoupledClusterExponential
public import Chemlib.QuantumChemistry.SlaterDeterminant

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open FormalChem.QuantumChemistry.CoupledCluster
open Chemlib.ComputationalChemistry.CoupledClusterExponential
open Chemlib.QuantumChemistry.SlaterDeterminant
open NormedSpace Matrix

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

def series (r : Occupation n) (A : Matrix (Occupation n) (Occupation n) K) :=
  ∑ k ∈ Finset.range (rᶜ.card + 1), (k.factorial : K)⁻¹ • A ^ k

theorem model_series (M : FormalChem.QuantumChemistry.CoupledCluster.ModelAssumptions n) :
    state (coords M.T) M.ref = (series M.ref (coords M.T)).col M.ref := by
  rw [state, finite_exponential M]
  rfl

theorem graded_series (r : Occupation n) (A : Op (Occupation n))
    (h : Raises (FormalChem.QuantumChemistry.CoupledCluster.rank r) 1 A) : exp A = series r A := by
  have bound : ∀ i, FormalChem.QuantumChemistry.CoupledCluster.rank r i ≤ rᶜ.card := by
    intro i
    exact Finset.card_le_card (by intro j hj; simpa using (Finset.mem_sdiff.mp hj).2)
  exact exponential_terminates (cluster_nilpotent bound h)

variable (r : Occupation n) (A : Matrix (Occupation n) (Occupation n) ℚ)

theorem series_map (f : ℚ →+* K) :
    f.mapMatrix (series r A) = series r (f.mapMatrix A) := by
  unfold series
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow]
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem rational_state (h : Raises (FormalChem.QuantumChemistry.CoupledCluster.rank r) 1 ((algebraMap ℚ ℝ).mapMatrix A))
    (s : Occupation n) :
    state ((algebraMap ℚ ℝ).mapMatrix A) r s = algebraMap ℚ ℝ (series r A s r) := by
  rw [state, graded_series r _ h, ← series_map]
  rfl

theorem state_vanishes_iff (f : ℚ →+* K)
    (h : Raises (FormalChem.QuantumChemistry.CoupledCluster.rank r) 1 ((algebraMap ℚ ℝ).mapMatrix A)) (s : Occupation n) :
    state ((algebraMap ℚ ℝ).mapMatrix A) r s = 0 ↔ series r (f.mapMatrix A) s r = 0 := by
  rw [rational_state r A h, ← series_map]
  change algebraMap ℚ ℝ _ = 0 ↔ f _ = 0
  rw [map_eq_zero_iff _ (algebraMap ℚ ℝ).injective, map_eq_zero_iff _ f.injective]

theorem slater_exchange {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : Fin d → E)
    (s : Set.powersetCard (Fin n) d) {i j : Fin d} (h : i ≠ j) :
    amplitude ℝ (occupiedBasis b s ∘ Equiv.swap i j) v =
      -occupationVector b (slater ℝ v) s := by
  rw [electron_exchange _ _ h, occupation_coefficient_eq_det]

theorem pair_restriction (P : PairModelAssumptions) :
    let E := pairRoot 1 P.gap P.v
    let t := E / P.v
    let H := pairCI 1 P.gap P.v
    let B := (coords (t • pairTransfer)).submatrix pairOccupation pairOccupation
    B = pairCluster t ∧ H *ᵥ state B 0 = E • state B 0 ∧
      (fragmentSum H H).submatrix retainedPair retainedPair = pairCI 2 P.gap P.v := by
  intro E t H B
  have eq : B = pairCluster t := (pair_cluster_restriction t).2
  rw [eq]
  exact ⟨rfl, (pair_ccd_monomer P).2.1, cid_is_compression P⟩

end FormalChemResearch.CoupledCluster
