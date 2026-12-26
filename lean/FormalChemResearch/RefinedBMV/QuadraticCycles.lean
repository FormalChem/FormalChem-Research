module

public import FormalChemResearch.RefinedBMV.Cycles

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d m : ℕ}

def cycleMoment (a : Fin d → ℂ) (p : Fin (m+1) → Fin d) := ∑ i, a (p i)

private theorem product_mark (a : Fin d → ℂ) (p : Fin (m+1) → Fin d) :
      HasDerivAt (fun z : ℂ => ∏ i, (1+z*a (p i))) (cycleMoment a p) 0 := by
    have u (i : Fin (m+1)) : HasDerivAt (fun z : ℂ => 1+z*a (p i)) (a (p i)) 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (a (p i))).const_add 1
    simpa [cycleMoment] using HasDerivAt.fun_finsetProd (u := univ) (fun i _ => u i)

theorem moment_identity (a : Fin d → ℂ) (B : Mat d) (m : ℕ) :
    (∑ p : Fin (m+1) → Fin d, cycleMoment a p * cycleWeight B p) =
    (m+1:ℕ) * (diagonal a * B^(m+1)).trace := by
  let D := diagonal a
  let f := fun z : ℂ => ((B+z • (D*B))^(m+1)).trace
  have e (z : ℂ) : f z = ∑ p : Fin (m+1) → Fin d,
      (∏ i, (1+z*a (p i))) * cycleWeight B p := by
    apply cycle_expansion (RingHom.id ℂ) (fun i => 1+z*a i) B
    intro i j
    simp [D,diagonal_mul,add_mul,mul_assoc]
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin (m+1) → Fin d))) (fun p _ =>
    (product_mark a p).mul_const (cycleWeight B p))
  have he : deriv f 0 = ∑ p : Fin (m+1) → Fin d, cycleMoment a p * cycleWeight B p := by
    rw [funext e]
    exact hd.deriv
  have t := congrFun (trace_power_derivative B (D*B) m 1) 0
  have h := trace_single B (D*B) m 0
  rw [pow_zero,one_mul,zero_add] at h
  rw [iteratedDeriv_one,zero_smul,add_zero,h,Nat.factorial_one,Nat.cast_one,one_mul,
    trace_mul_comm,Matrix.mul_assoc,← pow_succ' B m,nsmul_eq_mul] at t
  exact he.symm.trans t

private theorem chain_scale (a : Fin d → ℂ) (B : Mat d) (j : Fin d) (m : ℕ) (i : Fin d)
    (p : Fin m → Fin d) :
    chain (diagonal a * B) j m i p = (a i * ∏ k, a (p k)) * chain B j m i p := by
  induction m generalizing i with
  | zero => simp [chain,diagonal_mul]
  | succ m ih =>
    rw [chain,chain,diagonal_mul,ih,Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

theorem second_moment (a : Fin d → ℂ) (B : Mat d) (m : ℕ) :
    (∑ p : Fin (m+1) → Fin d, cycleMoment a p ^ 2 * cycleWeight B p) =
      (m+1:ℕ) * ∑ i ∈ range (m+1),
        (diagonal a * (B^(m-i) * (diagonal a*B) * B^i)).trace := by
  let D := diagonal a
  have h (z : ℂ) : (∑ p : Fin (m+1) → Fin d,
      cycleMoment a p * ((∏ i, (1+z*a (p i))) * cycleWeight B p)) =
      (m+1:ℕ) * (D * (B+z • (D*B))^(m+1)).trace := by
    have e : B + z • (D*B) = diagonal (fun i => 1+z*a i) * B := by
      ext i j
      simp [D,diagonal_mul,add_mul,mul_assoc]
    rw [e,← moment_identity]
    simp only [cycleWeight,chain_scale,Fin.prod_univ_succ,Fin.tail]
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin (m+1) → Fin d))) (fun p _ =>
    ((product_mark a p).mul_const (cycleWeight B p)).const_mul (cycleMoment a p))
  have hp : HasDerivAt (fun z : ℂ => B+z • (D*B)) (D*B) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const (D*B)).const_add B
  have ht := ((traceMap d).hasFDerivAt.comp_hasDerivAt (0:ℂ)
    ((hp.fun_pow' (m+1)).const_mul D)).const_mul ((m+1:ℕ):ℂ)
  have e := hd.unique (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  simpa only [zero_smul,add_zero,Finset.mul_sum,map_sum,traceMap,sq,mul_assoc] using! e


private theorem pair_trace {D B : Mat d} (hd : D.IsHermitian) (hb : B.IsHermitian) (k l : ℕ) :
    ((bracket D (B^k))ᴴ * bracket D (B^l)).trace =
      2 * ((D^2 * B^(k+l)).trace - (D * B^l * (D * B^k)).trace) := by
  have e₁ : (B^k * D * (D * B^l)).trace = (D^2 * B^(k+l)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,sq,Matrix.mul_assoc (D*D),
      ← pow_add,add_comm l]
  have e₂ : (B^k * D * (B^l * D)).trace = (D * B^l * (D * B^k)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_assoc]
  have e₃ : (D * B^k * (B^l * D)).trace = (D^2 * B^(k+l)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,sq,
      Matrix.mul_assoc (D*D),← pow_add]
  rw [bracket,bracket,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hd.eq,(hb.pow k).eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,e₁,e₂,e₃,
    trace_mul_comm (D*B^k)]
  ring

theorem Qm_pairs {D B : Mat d} (hd : D.IsHermitian) (hb : B.IsHermitian) (m : ℕ) :
    Q_m (m+1) D B =
      (m+1:ℕ) * ∑ i ∈ range (m+1),
        ((D^2 * B^(m+1)).trace.re - (D * (B^(m-i) * (D*B) * B^i)).trace.re) := by
  unfold Q_m
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ m+1),sum_range_one]
  have hz : bracket D (B^0) = 0 := by simp [bracket]
  simp only [hz,conjTranspose_zero,Matrix.zero_mul,trace_zero,Complex.zero_re,sub_zero]
  rw [← sum_range_reflect,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [Nat.add_sub_cancel,pair_trace hd hb,show m+1-(m-i)=i+1 by omega,
    show m-i+(i+1)=m+1 by omega,trace_mul_comm (D * B^(i+1)),pow_succ' B i]
  simp only [Matrix.mul_assoc,Complex.mul_re,Complex.sub_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero]
  ring

theorem Qm_eq_cycles_diagonal (a : Fin d → ℝ) {B : Mat d} (hb : B.IsHermitian) (m : ℕ) :
    Q_m (m+1) (diagonal (fun i => (a i:ℂ))) B =
      ∑ p : Fin (m+1) → Fin d,
        ((m+1:ℕ)*(∑ i, a (p i)^2) - (∑ i, a (p i))^2) * (cycleWeight B p).re := by
  let b : Fin d → ℂ := fun i => (a i:ℂ)
  have hd : (diagonal (fun i => (a i:ℂ))).IsHermitian := by
    rw [IsHermitian,diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hf := congrArg Complex.re (moment_identity (fun i => b i ^ 2) B m)
  have hs := congrArg Complex.re (second_moment b B m)
  have e : diagonal (fun i => b i ^ 2) = (diagonal (fun i => (a i:ℂ)))^2 := by
    rw [sq,diagonal_mul_diagonal]
    simp [b,sq]
  rw [e] at hf
  simp only [cycleMoment,b,← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.re_sum,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hf hs
  rw [Qm_pairs hd hb,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum] at hs ⊢
  rw [hf,hs,mul_sub]

theorem Qm_eq_cycles {D B : Mat d} (hd : D.IsHermitian) (hb : B.IsHermitian) (m : ℕ) :
    let a := hd.eigenvalues
    let C := basisChange hd.eigenvectorUnitary B
    Q_m (m+1) D B =
      ∑ p : Fin (m+1) → Fin d,
        ((m+1:ℕ)*(∑ i, a (p i)^2) - (∑ i, a (p i))^2) * (cycleWeight C p).re := by
  have hc : (basisChange hd.eigenvectorUnitary B).IsHermitian := by
    rw [basisChange,Unitary.conjStarAlgAut_star_apply]
    exact isHermitian_conjTranspose_mul_mul _ hb
  rw [← Qm_change hd.eigenvectorUnitary,
    show basisChange hd.eigenvectorUnitary D = diagonal (fun i => (hd.eigenvalues i:ℂ)) from
      hd.conjStarAlgAut_star_eigenvectorUnitary]
  exact Qm_eq_cycles_diagonal _ hc _

end
end FormalChemResearch.RefinedBMV
