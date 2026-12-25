module

public import FormalChemResearch.EnzymeCRNT.Networks

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def Witness (J P : Square n) : Prop :=
  Pᵀ = P ∧ (∃ a : ℝ, 0 < a ∧ ∀ v : Fin n → ℝ,
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Jᵀ * P + P * J) *ᵥ v)) ∧
  ∃ v : Fin n → ℝ, 0 < v ⬝ᵥ (P *ᵥ v)

theorem pullback_identity {J K U : Square n} (h : U * J = K * U) (P : Square n) :
    Jᵀ * (Uᵀ * P * U) + Uᵀ * P * U * J = Uᵀ * (Kᵀ * P + P * K) * U := by
  have e := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul] at e
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc, h]

def fastBlock (l : ℝ) : Square 2 := !![-2*l,1; 2*l,-2]

def fastForm (l : ℝ) : Square 2 :=
  (-1 / (8*l*(l+1))) •
    !![4*l^2+2*l+4,4*l^2+2; 4*l^2+2,4*l^2+2*l+1]

theorem fast_identity {l : ℝ} (hl : 0 < l) :
    (fastBlock l)ᵀ * fastForm l + fastForm l * fastBlock l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fastBlock, fastForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

def baseJ : Square 5 :=
  (1 / 200 : ℝ) • !![-24000,0,240100,240000,1000;
    0,-201,201500,201100,0; 24000,0,-240600,-240000,0;
    0,201,-201000,-221100,0; -1100,-1100,-1100,-1100,-2200]

def baseP : Square 5 :=
  (1 / 210460109931216616708969531926260833353600 : ℝ) •
  !![696852352356332200444452783205399252831200,
      32262139642502726835461349316118851043520,
      706084023359293993867755784370799618246000,
      18960627811207781893843449762366748643520,
      182285539161783073171250067979075169654400;
     32262139642502726835461349316118851043520,
      20588593792828258709575192075292937160812,
      39768759357670288639038077192479490539530,
      10723853499751047441406782314071902520812,
      -20935294356391073759817094140574101180000;
     706084023359293993867755784370799618246000,
      39768759357670288639038077192479490539530,
      717375520135884582209451486791407659188275,
      23541951768503107008075074180231253939530,
      173318689073613125933019814801649780636400;
     18960627811207781893843449762366748643520,
      10723853499751047441406782314071902520812,
      23541951768503107008075074180231253939530,
      4732903952150077615728009377258533160812,
      -9492623422223826779132512211008581180000;
     182285539161783073171250067979075169654400,
      -20935294356391073759817094140574101180000,
      173318689073613125933019814801649780636400,
      -9492623422223826779132512211008581180000,
      73290694622118823409251415812022311963200]

set_option maxHeartbeats 3000000 in
theorem base_identity : baseJᵀ * baseP + baseP * baseJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [baseJ, baseP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem base_m3_isLyapunovWitness : Witness baseJ baseP := by
  refine ⟨?_, ⟨1, zero_lt_one, fun v => ?_⟩, ⟨![1,0,0,0,0], ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [base_identity]
  · norm_num [baseP, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
