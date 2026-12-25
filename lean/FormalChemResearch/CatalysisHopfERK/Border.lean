module

public import FormalChemResearch.CatalysisHopfERK.Jacobian
public import FormalChemResearch.CatalysisHopfERK.Continuity

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Slope
open Matrix
abbrev Vec := Nine → ℝ
abbrev Row := Matrix Unit Nine ℝ
abbrev Col := Matrix Nine Unit ℝ
abbrev Square := Matrix Unit Unit ℝ

def colV (v : Vec) : Col := Matrix.of fun i _ => v i
def scalarV (x : ℝ) : Square := Matrix.of fun _ _ => x

def border (r : Row) (b : Col) (J : Block) := fromBlocks (1 : Square) r b J

theorem secant_det (r : Row) (b : Col) (J : Block) (e : ℝ) (v : Vec)
    (h : ∀ i, b i () * e + (J *ᵥ v) i = 0) :
    (border r b J).det * e = (e + (r *ᵥ v) ()) * J.det := by
  have he : b * scalarV e + J * colV v = 0 := by
    ext i j
    simpa [scalarV,colV,Matrix.mul_apply,mulVec,dotProduct] using h i
  have eq := det_mul (border r b J) (fromBlocks (scalarV e) (0 : Row) (colV v) (1 : Block))
  rw [det_fromBlocks_zero₁₂,det_one,mul_one,det_unique (scalarV e)] at eq
  unfold border at eq
  rw [fromBlocks_multiply,he,det_fromBlocks_zero₂₁,Matrix.mul_zero b,zero_add,
    Matrix.mul_one J,Matrix.one_mul,det_unique (scalarV e + r * colV v)] at eq
  exact eq.symm

theorem border_regular (r : Row) (b : Col) (J : Block)
    (h : ∀ (e : ℝ) (v : Vec), e + (r *ᵥ v) () = 0 →
      (∀ i, b i () * e + (J *ᵥ v) i = 0) → e = 0 ∧ v = 0) :
    (border r b J).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  unfold border at eq
  rw [fromBlocks_mulVec,one_mulVec] at eq
  obtain ⟨he,hw⟩ := h (v (.inl ())) (v ∘ Sum.inr) (congrFun eq (.inl ())) (fun i => by
    simpa [mulVec,dotProduct] using congrFun eq (.inr i))
  apply hv
  funext i
  cases i with
  | inl a => exact he
  | inr i => exact congrFun hw i

def row (u : ℝ) : Row := Matrix.of fun _ => ![u,u,u,-1,-1,0,0,-1,0]
def colE (k : Rates (Fin 18)) (x : State) : Col :=
  colV ![0,0,0,k 4*x 8,k 13*x 9,-k 4*x 8,-k 13*x 9,k 0*x 0,0]

def variation (e : ℝ) (v : Vec) : State :=
  ![-(v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8), e-v 3-v 4-v 7,-(v 0+v 1+v 2),
    v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8]

def scaledD (x y : State) : State :=
  ![x 2*y 0+x 0*y 2,0,0,y 3,y 4,y 5,y 6,y 7,x 2*y 8+x 8*y 2,
    x 2*y 9+x 9*y 2,y 10,x 2*y 11+x 11*y 2]

theorem linear_balance {k : Rates (Fin 18)} {x : State} {e u : ℝ} {v : Vec}
    (hu : x 1 = u*x 2) (he : e + (row u *ᵥ v) () = 0)
    (h : ∀ i, colE k x i () * e + (entries k x *ᵥ v) i = 0) :
    Relations k u (scaledD x (variation e v)) := by
  norm_num [row,mulVec,dotProduct,Fin.sum_univ_succ] at he
  have eq : e = v 3+v 4+v 7-u*(v 0+v 1+v 2) := by linarith
  subst e
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8

  norm_num [entries,colE,colV,mulVec,dotProduct,Fin.sum_univ_succ,hu] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  constructor <;> norm_num [scaledD,variation] <;>
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]

end Slope

end CatalysisHopfERK.ERK
