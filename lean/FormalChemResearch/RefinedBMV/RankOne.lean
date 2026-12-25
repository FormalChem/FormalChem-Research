module

public import FormalChemResearch.RefinedBMV.Moments
public import FormalChemResearch.RefinedBMV.Endpoints

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A B : Mat d}

def spread (A B : Mat d) (n m : ℕ) : ℝ := moment A B ((n : ℝ)/m)^m

def Collapses (B : Mat d) : Prop := ∀ M : Mat d, B * M * B = (M * B).trace • B

theorem outer_collapses (v : Fin d → ℂ) : Collapses (vecMulVec v (star v)) := by
  intro M
  rw [Matrix.mul_assoc,mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    trace_vecMulVec,dotProduct_comm (star v)]

private theorem scalar_trace (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ((A*B).trace.re : ℂ) = (A*B).trace := by
  rw [FormalChem.Foundations.HoffmanWielandt.trace_mul_eq_overlap_sum
    ha.isHermitian hb.isHermitian]
  exact congrArg Complex.ofReal (Complex.ofReal_re _)

theorem collapsed_trace (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : Collapses B) (m : ℕ) (hm : 0 < m) :
    ((A * B)^m).trace = (A*B).trace.re ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [pow_one,pow_one,scalar_trace ha hb]
    | succ m =>
      have e : (A*B)^(m+1+1) = (A*B).trace • (A*B)^(m+1) := by
        rw [pow_succ,pow_succ (A*B) m,Matrix.mul_assoc,
          Matrix.mul_assoc A B (A*B),
          ← Matrix.mul_assoc B A B,hc A,mul_smul_comm,mul_smul_comm]
      rw [e,trace_smul,ih (by omega),smul_eq_mul, scalar_trace ha hb]
      exact (pow_succ' _ (m+1)).symm

private theorem collapse_step (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : Collapses B) (i j : ℕ) (M : Mat d) :
    (B*A^i*(B*M)*A^j).trace.re = moment A B i * (B*M*A^j).trace.re := by
  have hp : (A^i).PosSemidef := by
    rw [← CFC.rpow_natCast _ i ha.nonneg]
    exact CFC.rpow_nonneg.posSemidef
  rw [← Matrix.mul_assoc, hc, smul_mul_assoc, smul_mul_assoc, trace_smul,
    ← scalar_trace hp hb, smul_eq_mul, Complex.re_ofReal_mul,moment_nat ha]

private theorem mark (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : Collapses B)
    (m n i j : ℕ) :
    ((n+m).choose m : ℝ) * spread A B (i+n+j) (m+1) ≤
      (B*A^i*wordSum A B n m*A^j).trace.re := by
  induction m generalizing n i with
  | zero =>
    have h : wordSum A B n 0 = A^n := by cases n <;> simp [wordSum]
    rw [h, Matrix.mul_assoc B, ← pow_add, Matrix.mul_assoc B, ← pow_add,
      trace_mul_comm B, spread]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,div_one,pow_one,moment_nat ha,le_refl]
  | succ m ih =>
    have step (n i : ℕ) :
        ((n+m).choose m : ℝ) * spread A B (i+n+j) (m+1+1) ≤
          (B*A^i*(B*wordSum A B n m)*A^j).trace.re := by
      rw [collapse_step ha hb hc]
      have h := ih n 0
      simp only [pow_zero,mul_one,zero_add] at h
      have e : spread A B (i+n+j) (m+1+1) ≤ moment A B i * spread A B (n+j) (m+1) := by
        rw [Nat.add_assoc]
        exact moment_split ha hb i (n+j) (m+1) (by omega)
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h (moment_nonneg ha hb _))
    induction n generalizing i with
    | zero =>
      have h := step 0 i
      simpa only [wordSum.eq_1, zero_add,Nat.choose_self,pow_succ' B m] using h
    | succ n ind =>
      rw [wordSum.eq_3,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re,
        ← Matrix.mul_assoc (B*A^i) A,Matrix.mul_assoc B (A^i) A,← pow_succ,
        Nat.add_succ (n+1) m,Nat.choose_succ_succ',Nat.cast_add,add_mul,add_comm]
      have h := ind (i+1)
      rw [Nat.succ_add i n] at h
      rw [Nat.succ_add n m]
      exact add_le_add h (by simpa only [Nat.succ_add] using step (n+1) i)


private theorem unmark (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : Collapses B)
    (m n i : ℕ) :
    ((n+(m+1)).choose (m+1) : ℝ) * spread A B (i+n) (m+1) ≤
      (A^i * wordSum A B n (m+1)).trace.re := by
  have step (n i : ℕ) :
      ((n+m).choose m : ℝ) * spread A B (i+n) (m+1) ≤
        (A^i * (B * wordSum A B n m)).trace.re := by
    have h := mark ha hb hc m n 0 i
    rw [zero_add,Nat.add_comm n i,pow_zero,mul_one,trace_mul_comm] at h
    exact h
  induction n generalizing i with
  | zero =>
    have h := step 0 i
    simpa only [wordSum.eq_1,zero_add,Nat.choose_self,pow_succ' B m] using h
  | succ n ih =>
    rw [wordSum.eq_3,Matrix.mul_add,trace_add,Complex.add_re,← Matrix.mul_assoc,← pow_succ,
      Nat.add_succ (n+1) m,Nat.choose_succ_succ',Nat.cast_add,add_mul,add_comm]
    have h := ih (i+1)
    rw [Nat.succ_add i n] at h
    rw [Nat.succ_add n m]
    exact add_le_add h (by simpa only [Nat.succ_add] using step (n+1) i)

theorem even_spread_of_collapse (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : Collapses B) (n m : ℕ) (hm : 0 < m) :
    ((A ^ ((n : ℝ)/m) * B)^m).trace.re ≤ average A B n m := by
  rw [collapsed_trace CFC.rpow_nonneg.posSemidef hb hc m hm,← Complex.ofReal_pow,
    Complex.ofReal_re,average,le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m)),
    mul_comm]
  cases m with
  | zero => omega
  | succ m =>
    have h := unmark ha hb hc m n 0
    rw [zero_add,pow_zero,one_mul] at h
    exact h

theorem word_scale (A B : Mat d) (s : ℝ) (n m : ℕ) :
    wordSum A (s • B) n m = s^m • wordSum A B n m := by
  induction n generalizing m with
  | zero => simp [wordSum, smul_pow]
  | succ n ih =>
    induction m with
    | zero => simp [wordSum]
    | succ m jh =>
      rw [wordSum.eq_3,wordSum.eq_3 A B,ih,jh,smul_add,mul_smul_comm,smul_mul_assoc,
        mul_smul_comm,smul_smul,← pow_succ']

theorem rankOne_E (n m : ℕ) (hm : 0 < m) (A : Mat d) (v : Fin d → ℂ) (σ : ℝ)
    (ha : A.PosSemidef) (hσ : Even m ∨ 0 ≤ σ) :
    ((A ^ ((n : ℝ)/m) * (σ • vecMulVec v (star v)))^m).trace.re ≤
      average A (σ • vecMulVec v (star v)) n m := by
  have hs : 0 ≤ σ ^ m := hσ.elim (fun h => h.pow_nonneg _) (fun h => pow_nonneg h _)
  rw [average,word_scale,mul_smul_comm,smul_pow,trace_smul,trace_smul,Complex.smul_re,
    Complex.smul_re,smul_eq_mul,smul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (even_spread_of_collapse ha (posSemidef_vecMulVec_self_star v) (outer_collapses v) n m hm) hs

end
end FormalChemResearch.RefinedBMV
