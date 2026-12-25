module

public import FormalChemResearch.RefinedBMV.LeadingTrace

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d m : ℕ} {A B X V P : Mat d} {M : ℝ}

private theorem no_nilpotent_image (hx : X.IsHermitian) (k : ℕ) (h : X^k * V = 0) :
    X*V = 0 := by
  induction k with
  | zero => simp only [pow_zero,one_mul] at h; rw [h,mul_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      apply ih
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,(hx.pow _).eq,Matrix.mul_assoc,← Matrix.mul_assoc (X^_),
        ← pow_add,show k+1+(k+1) = k+(k+2) by omega,pow_add X k (k+2),
        Matrix.mul_assoc _ (X^(k+2)),h,mul_zero,mul_zero]

private theorem trace_positive (hx : X.IsHermitian) (k : ℕ)
    (hp : (X^k).PosSemidef) (hv : X*V ≠ 0) : 0 < (Vᴴ * X^k * V).trace.re := by
  have hn := (hp.conjTranspose_mul_mul_same V).trace_nonneg
  apply (Complex.nonneg_iff.mp hn).1.lt_of_ne
  intro h
  have ht : (Vᴴ * X^k * V).trace = 0 :=
    Complex.ext h.symm (Complex.nonneg_iff.mp hn).2.symm
  let S := CFC.sqrt (X^k)
  have hs : S*S = X^k := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have sh : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hz : S*V = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,sh.eq,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ S S,hs,ht]
  apply hv
  apply no_nilpotent_image hx k
  rw [← hs,Matrix.mul_assoc,hz,mul_zero]

private theorem compress_power (e : P*P = P) (B : Mat d) (k : ℕ) :
    (P*B)^(k+1) = (P*B*P)^k * (P*B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,pow_succ (P*B*P) k,Matrix.mul_assoc ((P*B*P)^k),
      Matrix.mul_assoc ((P*B*P)^k) (P*B*P),← Matrix.mul_assoc (P*B*P),
      Matrix.mul_assoc (P*B) P P,e,Matrix.mul_assoc (P*B)]

private theorem trace_compress (h : B.IsHermitian) (hp : P.IsHermitian)
    (e : P*P = P) (L : Mat d) (k : ℕ) :
    ((P*B)^(k+1) * (L*Lᴴ*B)).trace =
      ((P*B*L)ᴴ * (P*B*P)^k * (P*B*L)).trace := by
  have htop : P*(P*B)^(k+1) = (P*B)^(k+1) := by
    rw [pow_succ',← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  conv_lhs => rw [← htop,Matrix.mul_assoc,trace_mul_comm P,compress_power e]
  rw [conjTranspose_mul,conjTranspose_mul,h.eq,hp.eq,Matrix.mul_assoc _ ((P*B*P)^k),
    trace_mul_comm (Lᴴ * _)]
  simp only [Matrix.mul_assoc]

def rootMask (a : Fin d → ℝ) (M : ℝ) : Mat d :=
  diagonal fun i => if a i < M then ((Real.sqrt (1-a i/M)⁻¹:ℝ):ℂ) else 0

private theorem mask_split (a : Fin d → ℝ) (hm : 0 < M) (h : ∀ i, a i ≤ M) :
    rootMask a M * (rootMask a M)ᴴ = lowMask a M ∧
    ∃ W : Mat d, rootMask a M * W = 1 - topMask a M := by
  have pos (i) (hi : a i < M) : 0 < (1-a i/M)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr ((div_lt_one hm).mpr hi))
  constructor
  · unfold rootMask lowMask
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : a i < M
    · simp only [Function.comp_apply,lowMark,ite_eq_left hi,Pi.star_apply,Complex.star_def,
        Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (pos i hi).le]
    · simp [lowMark,hi]
  · refine ⟨diagonal fun i => (((Real.sqrt (1-a i/M)⁻¹:ℝ):ℂ))⁻¹,?_⟩
    rw [rootMask,topMask,diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases (h i).eq_or_lt with hi|hi
      · simp [hi,topMark]
      · simp [topMark,hi,hi.ne]
        exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (sub_pos.mpr ((div_lt_one hm).mpr hi))).ne')
    · simp [hij]

def coupled (ha : A.PosSemidef) (M : ℝ) (B : Mat d) : Prop :=
  let P := topMask ha.isHermitian.eigenvalues M
  let D := basisChange ha.isHermitian.eigenvectorUnitary B
  (P*D*P) * (P*D*(1-P)) ≠ 0

theorem leading_sign (ha : A.PosSemidef) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (h : 2 ≤ m)
    (hb : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) :
    0 ≤ leading ha M B m ∧ (coupled ha M B → 0 < leading ha M B m) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hk
  subst m
  let a := ha.isHermitian.eigenvalues
  let P := topMask a M
  let D := basisChange ha.isHermitian.eigenvectorUnitary B
  let L := rootMask a M
  have hp : P.IsHermitian := by
    rw [IsHermitian]
    simp only [P,topMask,diagonal_conjTranspose]
    congr 1
    funext i
    by_cases e : a i = M <;> simp [topMark,e]
  have e : P*P = P := by
    unfold P topMask
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases e : a i = M <;> simp [topMark,e]
  have hd : D.IsHermitian := by
    have hB := hb.elim (fun x => x.isHermitian) And.left
    unfold D; rw [basisChange,Unitary.conjStarAlgAut_star_apply]
    exact isHermitian_conjTranspose_mul_mul _ hB
  have hx : (P*D*P).IsHermitian := by
    simpa only [hp.eq] using isHermitian_conjTranspose_mul_mul P hd
  have hs : ((P*D*P)^k).PosSemidef := by
    rcases hb with hb|⟨_,he⟩
    · have p : D.PosSemidef := by
        unfold D; rw [basisChange,Unitary.conjStarAlgAut_star_apply]
        exact hb.conjTranspose_mul_mul_same _
      simpa only [hp.eq] using (p.conjTranspose_mul_mul_same P).pow k
    · have he' : Even k := by simpa [Nat.even_add] using he
      obtain ⟨j,hj⟩ := he'
      rw [hj,pow_add]
      simpa only [(hx.pow j).eq] using posSemidef_conjTranspose_mul_self ((P*D*P)^j)
  obtain ⟨hl,W,hw⟩ := mask_split a hm (fun i => hmax.2 ⟨i,rfl⟩)
  rw [leading_trace _ _ _ (k+1)]
  change 0 ≤ ((P*D)^(k+1) * (lowMask a M*D)).trace.re ∧
    (coupled ha M B → 0 < ((P*D)^(k+1) * (lowMask a M*D)).trace.re)
  rw [← hl,trace_compress hd hp e]
  refine ⟨(Complex.nonneg_iff.mp (hs.conjTranspose_mul_mul_same _).trace_nonneg).1,?_⟩
  intro hc
  apply trace_positive hx k hs
  intro hz
  apply hc
  change P*D*P * (P*D*(1-P)) = 0
  rw [← hw,← Matrix.mul_assoc (P*D),← Matrix.mul_assoc,hz,zero_mul]

theorem leading_pos_of_coupling (ha : A.PosSemidef) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (h : 2 ≤ m)
    (hb : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) (hc : coupled ha M B) :
    0 < leading ha M B m := by
  exact (leading_sign ha hm hmax h hb).2 hc

theorem conjectureE_eventually_of_coupling (ha : A.PosSemidef) (hm : 0 < M)
    (hmax : IsGreatest (Set.range ha.isHermitian.eigenvalues) M) (h : 2 ≤ m)
    (hb : B.PosSemidef ∨ (B.IsHermitian ∧ Even m)) (hc : coupled ha M B) :
    ∃ N : ℕ, ∀ n ≥ N, ((A^((n:ℝ)/m)*B)^m).trace.re < average A B n m :=
  conjectureE_eventually_of_leading_pos ha hm hmax h (leading_pos_of_coupling ha hm hmax h hb hc)

end
end FormalChemResearch.RefinedBMV
