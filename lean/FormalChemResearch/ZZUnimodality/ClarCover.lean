module

public import FormalChemResearch.ZZUnimodality.HexagonalSystem
public import Chemlib.Structure.SachsTheoremCore
public import Chemlib.Structure.MatchingPolynomial
public import Chemlib.Structure.AutomorphismActions
public import FormalChem.Structure.HosoyaIndex
public import FormalChem.Structure.CanonicalLabelling

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial Chemlib.Structure.AutomorphismActions Chemlib.Structure.SachsTheorem
open FormalChem.Structure.CanonicalLabelling FormalChem.Structure.HosoyaIndex
open Chemlib.Structure.MatchingPolynomial
open scoped Classical

def sextets (H : System) := H.powerset.filter fun (S : System) =>
  (S : Set Cell).Pairwise fun a b => Disjoint (vertices {a}) (vertices {b})

def residual (H S : System) : SimpleGraph ↥(vertices H \ vertices S) :=
  (SimpleGraph.fromEdgeSet (edges H : Set Edge)).induce ↑(vertices H \ vertices S)

abbrev Dimers (H S : System) :=
  {M : (residual H S).Subgraph // M.IsPerfectMatching}

abbrev ClarCover (H : System) := Σ S : ↥(sextets H), Dimers H S

def zzPoly (H : System) : ℕ[X] :=
  ∑ S ∈ sextets H, C (Nat.card (Dimers H S)) * X ^ S.card

theorem zz_coeff (H : System) (k : ℕ) :
    (zzPoly H).coeff k =
      ∑ S ∈ (sextets H).filter (fun S => S.card = k), Nat.card (Dimers H S) := by
  simp only [zzPoly, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_filter, eq_comm]

theorem zz_constant (H : System) :
    (zzPoly H).coeff 0 = Nat.card (Dimers H ∅) := by
  rw [zz_coeff, Finset.sum_eq_single ∅]
  · intro s hs ne
    exact (ne (Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2)).elim
  · simp [sextets]

theorem sachs_constant (H : System) {j : ℕ}
    (h : Fintype.card ↥(vertices H \ vertices ∅) = 2*j) :
    (-((residual H ∅).adjMatrix ℝ)).det =
      (-1 : ℝ)^j * (zzPoly H).coeff 0 +
      ∑ F ∈ (sachsFigures (residual H ∅)).filter (fun F => cycleCount F ≠ 0),
        (-1 : ℝ)^F.card * 2^cycleCount F := by
  rw [zz_constant]
  exact det_neg_eq_perfect_matchings_add_cycles _ h

theorem residual_matching_eval (H S : System) :
    (matchingPoly (residual H S)).eval₂ (algebraMap ℝ ℂ) Complex.I =
      Complex.I ^ Fintype.card ↥(vertices H \ vertices S) *
        (((matchingGeneratingPoly (residual H S)).eval 1 : ℕ) : ℂ) := by
  rw [matchingGeneratingPoly_eval_one, matchingPoly_eval_I]

theorem orbit_refinement (H : System) (σ : graphAut (dualGraph H)) (v : H) (k : ℕ) :
    refine (dualGraph H) k v = refine (dualGraph H) k (σ.val v) := by
  let e : dualGraph H ≃g dualGraph H := ⟨σ.val, fun {a b} => σ.property a b⟩
  exact same_orbit_same_color (G := dualGraph H) ⟨e, rfl⟩ k

end FormalChemResearch.ZZ
