import Conjectures.CoupledCluster.Stage11CCSD.Complete

/-! Affine graph equations with the right-hand side on the right. -/

noncomputable section
namespace W4_CoupledCluster.Stage12CCdeg

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def graphSolutions (A : V ≃ₗ[K] V) (B : W →ₗ[K] V) (b : V) (c : V → W) : Set V :=
  {t | A t + B (c t) = b}

def reducedSolutions (A : V ≃ₗ[K] V) (B : W →ₗ[K] V) (b : V) (c : V → W) : Set W :=
  {s | c (A.symm (b - B s)) = s}

theorem graph_bijection (A : V ≃ₗ[K] V) (B : W →ₗ[K] V) (b : V) (c : V → W) :
    Set.BijOn c (graphSolutions A B b c) (reducedSolutions A B b c) := by
  have back (t) (ht : t ∈ graphSolutions A B b c) : A.symm (b - B (c t)) = t := by
    rw [← eq_sub_iff_add_eq.mpr (show A t + B (c t) = b from ht), A.symm_apply_apply]
  refine ⟨fun t ht => congrArg c (back t ht), ?_, ?_⟩
  · intro x hx y hy h
    exact (back x hx).symm.trans (by rw [h, back y hy])
  · intro s hs
    change c (A.symm (b - B s)) = s at hs
    exact ⟨_, show A (A.symm (b - B s)) + B (c (A.symm (b - B s))) = b by
      rw [hs, A.apply_symm_apply, sub_add_cancel], hs⟩

theorem ccsd_ccdeg_eq_rootCount (A : V ≃ₗ[K] V) (B : W →ₗ[K] V) (b : V) (c : V → W) :
    (graphSolutions A B b c).ncard = (reducedSolutions A B b c).ncard :=
  (graph_bijection A B b c).ncard_eq

theorem graph_scalar (A : V ≃ₗ[K] V) (B : K →ₗ[K] V) (b : V) (c : V → K) :
    (graphSolutions A B b c).ncard =
      {s : K | c (A.symm b + s • (-A.symm (B 1))) = s}.ncard := by
  rw [ccsd_ccdeg_eq_rootCount]
  have hb (s : K) : B s = s • B 1 := (by simpa using B.map_smul s (1 : K))
  congr 1
  ext s
  simp only [reducedSolutions, Set.mem_ofPred_eq]
  rw [hb s, map_sub, map_smul, smul_neg, sub_eq_add_neg]

open W4_CoupledCluster.Stage11CCSD

abbrev Amp33 (K : Type) := Var 3 3 → K

def c33 (x : Amp33 K) : K := MvPolynomial.eval x (exterior K 3 3 3 full33)

private def exteriorProduct {p q : ℕ} :
    (Exc 3 3 p → K) →ₗ[K] (Exc 3 3 q → K) →ₗ[K] (Exc 3 3 (p+q) → K) :=
  LinearMap.mk₂ K (fun u v => wedge rfl u v)
    (by
      intro x y z; funext a
      simp only [wedge, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; split <;> ring)
    (by
      intro c x y; funext a
      simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; split <;> ring)
    (by
      intro x y z; funext a
      simp only [wedge, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; split <;> ring)
    (by
      intro c x y; funext a
      simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; split <;> ring)

private def singles33 : Amp33 K →ₗ[K] (Exc 3 3 1 → K) :=
  LinearMap.pi fun a => LinearMap.proj (Sum.inl a)

private def doubles33 : Amp33 K →ₗ[K] (Exc 3 3 2 → K) :=
  LinearMap.pi fun a => LinearMap.proj (Sum.inr a)

private def pair33 (x y : Amp33 K) := exteriorProduct (singles33 x) (singles33 y)

private def contraction33 (x : Amp33 K) (y : Exc 3 3 2 → K) :=
  exteriorProduct (singles33 x) y full33

/-- The four coefficients after restriction to the affine line x + s y and subtraction of s. -/
def cubic33 (x y : Amp33 K) : Cubic K :=
  let z := (3 : K)⁻¹ * 2⁻¹
  let u := z • pair33 x x - doubles33 x
  let v := z • (pair33 x y + pair33 y x) - doubles33 y
  let w := z • pair33 y y
  ⟨contraction33 y w, contraction33 x w + contraction33 y v,
    contraction33 x v + contraction33 y u - 1, contraction33 x u⟩

variable [CharZero K]

private theorem c33_eq (x : Amp33 K) :
    c33 x = contraction33 x (((3 : K)⁻¹ * 2⁻¹) • pair33 x x - doubles33 x) := by
  have hs : MvPolynomial.eval x ∘ S K = singles33 x := by
    funext; simp [S, singles33]
  have he : MvPolynomial.eval x ∘ centered K =
      ((3 : K)⁻¹ * 2⁻¹) • pair33 x x - doubles33 x := by
    funext b
    rw [Function.comp_apply, centered, map_sub, map_mul, MvPolynomial.eval_C, dividedSquare,
      map_mul, MvPolynomial.eval_C, map_wedge, hs, D, MvPolynomial.eval_X, ← mul_assoc]
    rfl
  rw [c33, exterior_three, map_wedge, hs, he]
  rfl

theorem cubic33_eval (x y : Amp33 K) (s : K) :
    (cubic33 x y).toPoly.eval s = c33 (x + s • y) - s := by
  rw [c33_eq]
  simp only [cubic33, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  simp only [contraction33, pair33,
    map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def diag33 (a : Exc 3 3 1) : ℤ := if a.1 = a.2 then 1 else 0

/-- Nonemptiness of the principal open used for the distinct-root count. -/
theorem cubic33_open_nonempty (K : Type) [Field K] [CharZero K] :
    ∃ x y : Amp33 K, (cubic33 x y).a * (cubic33 x y).discr ≠ 0 := by
  let y : Amp33 K := Sum.elim (Int.castRingHom K ∘ diag33) 0
  have hz : wedge rfl diag33 (wedge rfl diag33 diag33) full33 = 6 := by decide +kernel
  have hc : contraction33 y (pair33 y y) = 6 := by
    have h := congrArg (Int.castRingHom K) hz
    rw [map_wedge, map_ofNat] at h
    have he : Int.castRingHom K ∘ wedge rfl diag33 diag33 =
        wedge rfl (singles33 y) (singles33 y) := by
      funext b; rw [Function.comp_apply, map_wedge]; rfl
    rw [he] at h
    exact h
  refine ⟨0,y,?_⟩
  have hd : doubles33 y = 0 := rfl
  have hp : exteriorProduct (singles33 y) (pair33 y y) full33 = 6 := hc
  simp only [cubic33, Cubic.discr, hd, contraction33, map_zero, map_smul,
    Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, hp,
    show pair33 (0 : Amp33 K) y = 0 by simp [pair33],
    show pair33 y 0 = 0 by simp [pair33], show pair33 (0 : Amp33 K) 0 = 0 by simp [pair33],
    add_zero, smul_zero, sub_zero]
  norm_num

theorem ccsd_33_ccdeg_eq_three [IsAlgClosed K] (A : Amp33 K ≃ₗ[K] Amp33 K)
    (B : K →ₗ[K] Amp33 K) (b : Amp33 K)
    (h : let P := cubic33 (A.symm b) (-A.symm (B 1)); P.a * P.discr ≠ 0) :
    (graphSolutions A B b c33).ncard = 3 := by
  classical
  let P := cubic33 (A.symm b) (-A.symm (B 1))
  obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp (show P.a * P.discr ≠ 0 from h)
  rw [graph_scalar]
  have hs : {s : K | c33 (A.symm b + s • (-A.symm (B 1))) = s} = ↑P.roots.toFinset := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Cubic.roots,
      Polynomial.mem_roots (Cubic.ne_zero_of_a_ne_zero ha), Polynomial.IsRoot, P,
      cubic33_eval, sub_eq_zero]
  rw [hs, Set.ncard_coe_finset]
  have hc := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id K) ha (IsAlgClosed.splits _) hd
  rwa [Cubic.map_roots, Polynomial.map_id] at hc

end W4_CoupledCluster.Stage12CCdeg
