module

public import FormalChemResearch.CatalysisHopfERK.Exclusions

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

def Pair (p : ℝ[X]) := ∃ w : ℝ, 0 < w ∧
  (p.map Complex.ofRealHom).IsRoot ((w : ℂ)*Complex.I)

theorem pair_quadratic {a b : ℝ} (h : Pair (mono2 a b)) : a = 0 ∧ 0 < b := by
  obtain ⟨w,hw,e⟩ := h
  unfold IsRoot at e
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  norm_num [mono2,pow_two,Complex.mul_re,Complex.mul_im] at r i
  constructor
  · exact i.resolve_right hw.ne'
  · nlinarith

theorem pair_cubic {a b c : ℝ} (h : Pair (mono3 a b c)) : a*b-c = 0 := by
  obtain ⟨w,hw,e⟩ := h
  unfold IsRoot at e
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  norm_num [mono3,pow_succ,Complex.mul_re,Complex.mul_im] at r i
  have hb : b = w^2 := by apply mul_right_cancel₀ hw.ne'; linarith
  rw [hb]
  linarith

theorem net4Deleted_trace_zero {k : Rates (Fin 3)} {x : V} (hk : PosRates k)
    (he : (truncate net4).IsPosEquilibrium k x)
    (ht : ((leaf (massActionJac (truncate net4) k x)).charpoly).coeff 1 = 0) :
    ((leaf (massActionJac (truncate net4) k x)).charpoly).coeff 0 < 0 := by
  rw [net4Deleted_coefficients he] at ht ⊢
  simp [mono2,coeff_X,coeff_X_pow] at ht ⊢
  have a := div_pos (mul_pos (hk 1) (he.1 2)) (he.1 0)
  have b := div_pos (mul_pos (hk 1) (he.1 2)) (he.1 1)
  nlinarith [mul_pos a b,congrArg (fun t => t*(k 1*x 2/x 0)) ht,
    congrArg (fun t => t*(k 1*x 2/x 1)) ht]

theorem net5Deleted_hurwitz {k : Rates (Fin 4)} {x : V} (hk : PosRates k)
    (he : (truncate net5).IsPosEquilibrium k x) :
    0 < hurwitz2 (massActionJac (truncate net5) k x).charpoly := by
  rw [net5Deleted_coefficients he,cubic_hurwitz]
  have v := mul_pos (hk 2) (he.1 2)
  have a := div_pos v (he.1 0)
  have b := div_pos v (he.1 1)
  have c := div_pos v (he.1 2)
  nlinarith [mul_pos (mul_pos a b) (add_pos (mul_pos (by norm_num : (0:ℝ)<3) b) c)]

theorem netLVFull_hurwitz {k : Rates (Fin 5)} {x : V} (hk : PosRates k)
    (he : netLV.IsPosEquilibrium k x) :
    0 < hurwitz2 (massActionJac netLV k x).charpoly := by
  rw [netLVFull_coefficients he,cubic_hurwitz]
  have v := mul_pos (hk 2) (he.1 2)
  have a := div_pos v (he.1 0)
  have b := div_pos v (he.1 1)
  have t := div_pos (mul_pos (hk 4) (he.1 2)) (he.1 1)
  nlinarith [mul_pos t (mul_pos a b)]

theorem netLVDeleted_hurwitz {k : Rates (Fin 4)} {x : V}
    (he : (truncate netLV).IsPosEquilibrium k x) :
    hurwitz2 (massActionJac (truncate netLV) k x).charpoly = 0 := by
  rw [netLVDeleted_coefficients he,cubic_hurwitz]
  ring

end CatalysisHopfERK.FeliuKaihnsa
