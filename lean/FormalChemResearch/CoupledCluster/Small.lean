module

public import FormalChemResearch.CoupledCluster.Intersection
public import FormalChemResearch.CoupledCluster.FiveVirtual

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open Chemlib.ComputationalChemistry.CoupledClusterExponential
open FormalChem.QuantumChemistry.CoupledCluster
open NormedSpace

theorem psi_eq_exp {d v : ℕ} (t : Exc d v 2 → ℂ) :
    psi t = IsNilpotent.exp (excite t) (1,0,0) := by
  rw [IsNilpotent.exp_eq_sum (cube_zero t)]
  norm_num [psi, Finset.sum_range_succ, Nat.factorial, pow_two]
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  norm_num

theorem pair_chart (t : ℝ) (i : Exc 2 2 2) :
    let A := (coords (t • pairTransfer)).submatrix pairOccupation pairOccupation
    state A 0 0 = (psi (d := 2) (v := 2) (fun _ => t)).1 ∧
    state A 0 1 = (psi (d := 2) (v := 2) (fun _ => t)).2.1 i := by
  intro A
  have he : A = pairCluster t := (pair_cluster_restriction t).2
  have hn : pairCluster t ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairCluster, sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [he, state, exponential_terminates hn, psi_coordinates]
  simp [Finset.sum_range_succ, Matrix.col, pairCluster]

namespace Projective
open Ordered MvPolynomial

def family (d v : ℕ) : Fin (ccdQuads d v) → Ordered.Poly (ccdVars d v) :=
  ccdPoly d v ∘ (Fintype.equivFinOfCardEq (card_quadExc d v)).symm

theorem family_quadratic {d v : ℕ} (j : Fin (ccdQuads d v)) : (family d v j).IsHomogeneous 2 :=
  (ccdQuad_isHomogeneous_two ℂ d v _).rename_isHomogeneous

theorem family_locus (d v : ℕ) :
    zeroLocus ℂ (Ideal.span (Set.range (family d v))) = ccdZeroLocus d v := by
  erw [family, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, ccdZeroLocus]
  rfl

theorem four_eight_saturated : ProjectivelySaturated (family 4 4) := by
  have hd := z48_complete_intersection_krullDim
  rw [← family_locus] at hd
  exact projective_bridge _ ((single_regularity (m := 36) (family 4 4))
    (by decide) (family_quadratic (d := 4) (v := 4)) hd).2

theorem four_eight_closure :
    graphIdeal (family 4 4) = vanishingIdeal ℂ (chartCone (family 4 4)) :=
  graph_ideal_of_saturated _ four_eight_saturated

abbrev Hamiltonian := (ℂ × (Fin 36 → ℂ) × (Fin 1 → ℂ)) →ₗ[ℂ] (ℂ × (Fin 36 → ℂ))

def roots (H : Hamiltonian) : Set (Fin 36 → ℂ) :=
  {t | ∃ E : ℂ, H (1,t,fun j => eval t (family 4 4 j)) = E • ((1 : ℂ),t)}

theorem four_eight_count (H : Hamiltonian) {g : ℤ}
    (hf : FultonBridge (liftQuadrics (family 4 4)) g)
    (hc : ProjectivelySaturated (family 4 4) → ((roots H).ncard : ℤ) = g) :
    ((roots H).ncard : ℤ) = 73 := by
  have hd := z48_complete_intersection_krullDim
  rw [← family_locus] at hd
  have h := count_of_graph (m := 36) (s := 1) (family 4 4) (by decide)
    (family_quadratic (d := 4) (v := 4)) hd (single_regularity _) hf _ hc
  exact h.2.trans (by norm_num)

def lineCut (a b : ℂ) : Set (Option ℂ) :=
  {p | match p with
       | none => b = 0
       | some x => a + b*x = 0}

theorem lineCut_card (a b : ℂ) (hb : b ≠ 0) : (lineCut a b).ncard = 1 := by
  have e : lineCut a b = {some (-a/b)} := by
    ext p
    cases p with
    | none => simp [lineCut,hb]
    | some x =>
      simp only [lineCut, Set.mem_ofPred_eq, Set.mem_singleton_iff, Option.some.injEq,
        eq_div_iff hb]
      constructor <;> intro h <;> linear_combination h
  rw [e, Set.ncard_singleton]

def lineDegree (a b c e : ℂ) : ℤ := (lineCut a b).ncard + ((lineCut c e).ncard : ℤ)

theorem line_fulton (a b c e : ℂ) (hb : b ≠ 0) (he : e ≠ 0) :
    FultonBridge (liftQuadrics (family 2 2)) (lineDegree a b c e) := by
  intro _ _ _ _
  refine ⟨DualNumber ℤ, inferInstance, ⟨?_⟩⟩
  refine { H := DualNumber.eps, E := DualNumber.eps,
           D := (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom,
           S := Segre.sigma 0, normalized := ?_, normal := fun _ => normal_formula 0,
           exceptional := ?_, total := ?_ }
  · change (TrivSqZeroExt.sndHom ℤ ℤ) (DualNumber.eps ^ 1) = 1
    rw [pow_one]; rfl
  · intro j hj
    change j+1 ≤ 1 at hj
    obtain rfl : j = 0 := by omega
    change (TrivSqZeroExt.sndHom ℤ ℤ) (DualNumber.eps ^ 1 * DualNumber.eps ^ (1-1 : ℕ)) =
      if (0:ℕ) < 1 then (-1)^0 * PowerSeries.coeff 1 (Segre.sigma 0) else 0
    simp [Segre.sigma, PowerSeries.coeff_succ_X_mul, Segre.simple, PowerSeries.constantCoeff_invOfUnit]
  · change lineDegree a b c e = ∑ i ∈ Finset.range (1+1),
      (TrivSqZeroExt.sndHom ℤ ℤ) (DualNumber.eps^(1-i) * (2*DualNumber.eps-DualNumber.eps)^i)
    rw [lineDegree, lineCut_card _ _ hb, lineCut_card _ _ he]
    norm_num [Finset.sum_range_succ, two_mul]

theorem two_four_FS (B : Matrix (Fin 2) (Fin 2) ℂ) (h : genericBlock B) :
    ProjectivelySaturated (family 2 2) ∧
    ((solutions B).ncard : ℤ) = ∑ i ∈ Finset.range 2, Segre.delta (Segre.sigma 0) i ∧
    (solutions B).ncard = 2 := by
  obtain ⟨he,hn⟩ := CoupledCluster.two_four_FS B h
  have hg : ((solutions B).ncard : ℤ) = lineDegree 0 1 0 1 := by
    simp [hn, lineDegree, lineCut_card _ _ one_ne_zero]
  have hc := count_of_graph (m := 1) (s := 0) (family 2 2) (by decide)
    (family_quadratic (d := 2) (v := 2)) (linear_dimension _) (linear_regularity _)
    (line_fulton 0 1 0 1 one_ne_zero one_ne_zero) _ (fun _ => hg)
  exact ⟨hc.1, he, hn⟩

end Projective
end FormalChemResearch.CoupledCluster
