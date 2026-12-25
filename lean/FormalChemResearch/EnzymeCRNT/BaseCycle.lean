module

public import FormalChemResearch.EnzymeCRNT.Conservation
public import FormalChemResearch.EnzymeCRNT.Lyapunov

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.BaseCycle
open Chemlib.Kinetics Matrix

abbrev Point := Species 3 1 → ℝ
abbrev Vector := Fin 5 → ℝ

def assignment : Assignment 3 1 := ![some 0,some 0,none]
def rates : Rates (Fin (3*3)) := ![2400,1/2,5/2,201/10,1/2,100,11/2,1/2,5]
def reference : Point := Sum.elim ![1/2,50,10] (Sum.elim ![20,1/2,10] ![1/20])

def embed (v : Vector) : Point :=
  Sum.elim ![v 0,v 1,-v 0-v 1-v 2-v 3-v 4] (Sum.elim ![v 2,v 3,v 4] ![-v 2-v 3])

def project (x : Point) : Vector :=
  ![x (.inl 0),x (.inl 1),x (.inr (.inl 0)),x (.inr (.inl 1)),x (.inr (.inl 2))]

theorem rates_pos : PosRates rates := by
  intro i
  fin_cases i <;> norm_num [rates]

theorem reference_pos : IsPos reference := by
  rintro (i | i | i) <;> fin_cases i <;> norm_num [reference]

def field (x : Point) := (cycleNetwork assignment).massActionVF rates x

def velocity (x : Point) : Point :=
  let S := fun i => x (.inl i)
  let C := fun i => x (.inr (.inl i))
  let E := x (.inr (.inr 0))
  let b₀ := 2400*S 0*E - C 0/2
  let b₁ := 201/10*S 1*E - C 1/2
  let b₂ := 11/2*S 2 - C 2/2
  let j₀ := 5/2*C 0
  let j₁ := 100*C 1
  let j₂ := 5*C 2
  Sum.elim ![j₂-b₀,j₀-b₁,j₁-b₂]
    (Sum.elim ![b₀-j₀,b₁-j₁,b₂-j₂] ![j₀+j₁-b₀-b₁])

theorem channels (x : Point) (z : Species 3 1) :
    field x z = ∑ i : Fin 3, ∑ j : Fin 3, rates (channel i j) *
      monomial ((cycleNetwork assignment).complexVec
        ((cycleNetwork assignment).source (channel i j))) x *
        (cycleNetwork assignment).rxnVec (channel i j) z := by
  rw [field, ReactionNetwork.massActionVF_apply, ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv _).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem velocity_eq (x : Point) : field x = velocity x := by
  funext z
  rw [channels]
  simp only [ReactionNetwork.rxnVec, source_eq, target_eq]
  rcases z with i | i | i <;> fin_cases i <;>
    norm_num [Fin.sum_univ_three,endpoint,assignment,channel,finProdFinEquiv,rates,
      monomial,Fintype.prod_sum_type,Fin.prod_univ_three,Pi.single_apply,velocity] <;> ring

theorem reference_steady :
    (cycleNetwork assignment).IsPosEquilibrium rates reference := by
  refine ⟨reference_pos, ?_⟩
  change field reference = 0
  rw [velocity_eq]
  funext z
  rcases z with i | i | i <;> fin_cases i <;> norm_num [velocity,reference]

theorem embed_left_inverse (v : Vector) : project (embed v) = v := by
  funext i
  fin_cases i <;> rfl

theorem embed_conserves (v : Vector) (s : ℝ) (e : Fin 1 → ℝ) :
    weight assignment s e ⬝ᵥ embed v = 0 := by
  norm_num [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, weight,assignment,embed]
  ring

def remainderTerm (v : Vector) : Vector :=
  let a := 2400 * v 0 * (v 2+v 3)
  let b := 201/10 * v 1 * (v 2+v 3)
  ![a,b,-a,-b,0]

set_option maxHeartbeats 600000 in
theorem reduced_expansion (v : Vector) (t : ℝ) :
    project (field (reference + t • embed v)) =
    t • (baseJ *ᵥ v) + (t^2) • remainderTerm v := by
  rw [velocity_eq]
  funext i
  fin_cases i <;> norm_num [project,velocity,reference,embed,baseJ,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ,remainderTerm] <;> ring

theorem reduced_derivative (v : Vector) :
    HasDerivAt (fun t : ℝ => project (field (reference + t • embed v))) (baseJ *ᵥ v) 0 := by
  simp_rw [reduced_expansion]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (baseJ *ᵥ v)).fun_add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).smul_const (remainderTerm v)))

def reducedJacobian : Square 5 :=
  fun i j => deriv (fun t : ℝ => project (field (reference + t • embed (Pi.single j 1))) i) 0

theorem jacobian_identity : reducedJacobian = baseJ := by
  ext i j
  unfold reducedJacobian
  rw [(hasDerivAt_pi.mp (reduced_derivative (Pi.single j 1)) i).deriv]
  simp

theorem base_cycle_witness :
    Shared assignment ∧ PosRates rates ∧ (cycleNetwork assignment).IsPosEquilibrium rates reference ∧
      Witness reducedJacobian baseP := by
  rw [jacobian_identity]
  refine ⟨⟨0,?_⟩,rates_pos,reference_steady,base_m3_isLyapunovWitness⟩
  decide
