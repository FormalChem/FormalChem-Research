module

public import FormalChemResearch.RefinedBMV.Weights
public import FormalChemResearch.RefinedBMV.Commutator

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix PowerSeries
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

theorem trace_fifth {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    (M^5).trace = ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, M i j * M j k * M k l * M l s * M s i := by
  rw [show M^5 = M*(M*(M*(M*M))) by simp only [show (5:ℕ) = 4+1 by rfl,pow_succ',pow_zero,mul_one]]
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

private theorem geom_cast (x : ℝ) :
    geom (x:ℂ) = PowerSeries.map Complex.ofRealHom (geom x) := by
  ext n
  rw [coeff_map,geom,geom,coeff_mk,coeff_mk,map_pow]
  rfl

private theorem walk_coeff (a : Fin 3 → ℝ) (B : Mat 3) (n : ℕ) (i j k l s : Fin 3) :
    let T := transfer (fun i => (a i:ℂ)) B
    coeff n (T i j * T j k * T k l * T l s * T s i) =
      ((coeff n (mon (geom ∘ a) (signature i j k l s)) : ℝ) : ℂ) *
        (B i j * B j k * B k l * B l s * B s i) := by
  dsimp only
  rw [mon_signature,← show ∀ r : ℝ, Complex.ofRealHom r = (r:ℂ) from fun _ => rfl,← coeff_map,← coeff_mul_C]
  simp only [transfer,of_apply,geom_cast,Function.comp_apply,map_mul]
  ac_rfl

def diagReal (a : Fin 3 → ℝ) := diagonal (fun i => (a i:ℂ))

theorem path_expansion {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Mat 3) (n : ℕ) :
    average (diagReal a) B n 5 -
      ((diagReal (fun i => a i ^ ((n:ℝ)/5)) * B)^5).trace.re =
      (walks B (quinticWeight a n)).re := by
  rw [diagReal,trace_transfer _ _ n 4,trace_fifth,trace_fifth]
  simp only [map_sum,Complex.re_sum,Finset.sum_div,← Finset.sum_sub_distrib,walks]
  iterate 5
    refine Finset.sum_congr rfl fun _ _ => ?_
  rename_i i _ j _ k _ l _ s _
  rw [walk_coeff,show digit i + digit j + digit k + digit l + digit s =
    signature i j k l s by rfl,quinticWeight,
    ite_eq_left (show realised (signature i j k l s) from ⟨i,j,k,l,s,rfl⟩),mon_signature a]
  simp only [diagReal,diagonal_mul,Real.mul_rpow (ha i) (ha j),
    Real.mul_rpow (mul_nonneg (ha i) (ha j)) (ha k),
    Real.mul_rpow (mul_nonneg (mul_nonneg (ha i) (ha j)) (ha k)) (ha l),
    Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg (ha i) (ha j)) (ha k)) (ha l)) (ha s)]
  rw [show ((a i ^ ((n:ℝ)/5):ℝ):ℂ)*B i j * (((a j ^ ((n:ℝ)/5):ℝ):ℂ)*B j k) *
    (((a k ^ ((n:ℝ)/5):ℝ):ℂ)*B k l) * (((a l ^ ((n:ℝ)/5):ℝ):ℂ)*B l s) *
    (((a s ^ ((n:ℝ)/5):ℝ):ℂ)*B s i) =
    ((a i^((n:ℝ)/5)*a j^((n:ℝ)/5)*a k^((n:ℝ)/5)*a l^((n:ℝ)/5)*a s^((n:ℝ)/5):ℝ):ℂ) *
    (B i j*B j k*B k l*B l s*B s i) by push_cast; ring]
  simp only [Complex.re_ofReal_mul]
  ring

end
end FormalChemResearch.RefinedBMV
