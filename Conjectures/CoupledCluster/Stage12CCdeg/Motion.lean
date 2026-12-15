import Conjectures.CoupledCluster.Stage11CCSD.Complete

/-! Polynomial dependence of the virtual change of basis. It suffices to
interpolate singles and products of pairs of singles. -/
noncomputable section

namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD W4_CoupledCluster.Stage11CCSD.GL Polynomial

variable {d v p q : ℕ} {K : Type} [Field K]

abbrev Virtual (K : Type) [Field K] (v : ℕ) := Space K v ≃ₗ[K] Space K v

def move (e : Virtual K v) (d k : ℕ) :=
  (flip K d v k).trans ((left e d k).trans (flip K v d k))

theorem move_wedge (e : Virtual K v) (x : Exc d v p → K) (y : Exc d v q → K) :
    move e d (p+q) (wedge rfl x y) = wedge rfl (move e d p x) (move e d q y) := by
  simp only [move, LinearEquiv.trans_apply, flip_wedge, left_wedge]

def moved (e : Virtual K v) (x : Var d v → K) : Var d v → K :=
  Sum.elim (move e d 1 (x ∘ Sum.inl)) (move e d 2 (x ∘ Sum.inr))

theorem moved_raw (x : Var d v → K) (A : Matrix (Fin v) (Fin v) K) (h : IsUnit A) :
    raw (moved (byMatrix A h) x ∘ Sum.inl) = raw (x ∘ Sum.inl) * A.transpose := by
  ext i j
  change act (byMatrix A h) 1 (fun a => x (.inl (atom i,a))) (atom j) = _
  rw [act_one, byMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem moved_id (x : Var d v → K) (h : IsUnit (1 : Matrix (Fin v) (Fin v) K)) :
    moved (byMatrix 1 h) x = x := by
  have he : (byMatrix (1 : Matrix (Fin v) (Fin v) K) h).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Matrix.one_mulVec u
  have ha (k : ℕ) (z : Occ v k → K) :
      act (byMatrix 1 h) k z = z := by
    apply pack_injective
    rw [pack_act, he, ExteriorAlgebra.map_id]
    rfl
  funext a
  cases a with
  | inl a => exact congrFun (ha 1 (fun u => x (.inl (a.1,u)))) a.2
  | inr a => exact congrFun (ha 2 (fun u => x (.inr (a.1,u)))) a.2

theorem moved_mem [CharZero K] (x : Var d v → K) (hx : x ∈ ccsdZeroLocus K d v)
    (e : Virtual K v) : moved e x ∈ ccsdZeroLocus K d v := by
  let E (x : Var d v → K) (k : ℕ) := MvPolynomial.eval x ∘ exterior K d v k
  let y := moved e x
  have hs : y ∘ Sum.inl = move e d 1 (x ∘ Sum.inl) := rfl
  have hd : y ∘ Sum.inr = move e d 2 (x ∘ Sum.inr) := rfl
  have hstep (z : Var d v → K) (k : ℕ) :
      E z (k+2) = (k+2 : K)⁻¹ •
        (wedge (show k+2 = 1+(k+1) by omega) (z ∘ Sum.inl) (E z (k+1)) -
          (2:K) • wedge (show k+2 = 2+k by omega) (z ∘ Sum.inr) (E z k)) := by
    funext i; exact eval_exterior_step K z k i
  have h2 (z : Var d v → K) :
      E z 2 = (2:K)⁻¹ • wedge rfl (z ∘ Sum.inl) (z ∘ Sum.inl) - z ∘ Sum.inr := by
    funext i
    have hS : MvPolynomial.eval z ∘ S K = z ∘ Sum.inl := by funext; simp [S]
    unfold E
    rw [Function.comp_apply, exterior_two, map_sub,
      dividedSquare, map_mul, MvPolynomial.eval_C, map_wedge, hS, D, MvPolynomial.eval_X]
    rfl
  have he (k : ℕ) (hk : 1 ≤ k) : E y k = move e d k (E x k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => omega
      | 1 =>
        have h (z : Var d v → K) : E z 1 = z ∘ Sum.inl := by
          funext i; simp [E, exterior, S]
        rw [h,h,hs]
      | 2 => rw [h2,h2,hs,hd,map_sub,map_smul,move_wedge e (x ∘ Sum.inl) (x ∘ Sum.inl)]
      | n+3 =>
        have mw {p q k : ℕ} (h : k = p+q) (a : Exc d v p → K) (b : Exc d v q → K) :
            move e d k (wedge h a b) = wedge h (move e d p a) (move e d q b) := by
          subst k; exact move_wedge _ _ _
        rw [hstep y (n+1),hstep x (n+1),hs,hd,ih (n+1+1) (by omega) (by omega),ih (n+1) (by omega) (by omega),
          map_smul,map_sub,map_smul,mw,mw]
  rw [mem_iff_exterior] at hx ⊢
  intro k hk i
  have hz : E x k = 0 := funext (hx k hk)
  change E y k i = 0
  rw [he k (by omega),hz,map_zero]
  rfl

private theorem decompose_pair (a : Occ v 2) :
    ∃ (u w : Occ v 1 → K) (c : K), Pi.single a (1 : K) = c • product u w := by
  classical
  obtain ⟨i,j,hij,h⟩ := Finset.card_eq_two.mp a.property
  have hd : Disjoint (atom i).val (atom j).val := by simp [atom,hij]
  have he : W4_CoupledCluster.Stage11CCSD.GL.join (atom i) (atom j) hd = a := by
    apply Subtype.ext
    simp [W4_CoupledCluster.Stage11CCSD.GL.join,atom,h]
  let c := (-1 : K)^invCount (atom i).val (atom j).val
  have hn : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨Pi.single (atom i) 1, Pi.single (atom j) 1, c⁻¹, ?_⟩
  apply pack_injective
  rw [map_smul,pack_product (p := 1) (q := 1)]
  have hp {k : ℕ} (z : Occ v k) :
      pack K v k (Pi.single z (1:K)) = (std K v).ExteriorAlgebra z.val := by
    rw [pack_sum,Finset.sum_eq_single z]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hp,hp,hp,ea_mul _ _ hd,he,inv_smul_smul₀ hn]

abbrev Pencil (K : Type) [Field K] (v : ℕ) := Matrix (Fin v) (Fin v) K[X]

def matrixAt (A : Pencil K v) (t : K) := (evalRingHom t).mapMatrix A

private theorem motion_one (A : Pencil K v) (u : Occ v 1 → K) (a : Occ v 1) :
    ∃ P : K[X], ∀ t (h : IsUnit (matrixAt A t)),
      P.eval t = act (byMatrix _ h) 1 u a := by
  obtain ⟨i,rfl⟩ := atom_surjective a
  refine ⟨∑ j, A i j * C (u (atom j)),?_⟩
  intro t h
  rw [act_one, byMatrix_apply, Matrix.mulVec, dotProduct]
  change (evalRingHom t) _ = _
  simp [matrixAt]

private theorem motion_two (A : Pencil K v) (u : Occ v 2 → K) (a : Occ v 2) :
    ∃ P : K[X], ∀ t (h : IsUnit (matrixAt A t)),
      P.eval t = act (byMatrix _ h) 2 u a := by
  classical
  have single (b : Occ v 2) : ∃ P : K[X], ∀ t (h : IsUnit (matrixAt A t)),
      P.eval t = act (byMatrix _ h) 2 (Pi.single b (1:K)) a := by
    obtain ⟨w,z,c,he⟩ := decompose_pair (K := K) b
    choose f hf using motion_one A w
    choose g hg using motion_one A z
    let P := ∑ l : Occ v 1, if h : l.val ⊆ a.val then
      C ((-1:K)^invCount l.val (diff (q := 1) l a h).val) * (f l * g (diff (q := 1) l a h)) else 0
    refine ⟨C c * P,?_⟩
    intro t h
    rw [he,map_smul,act_product (p := 1) (q := 1),Pi.smul_apply,smul_eq_mul,eval_mul,eval_C]
    congr 1
    unfold P product
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [eval_mul,eval_C,eval_mul,hf _ _ h,hg _ _ h]
    · exact eval_zero
  choose f hf using single
  have hu : u = ∑ b, u b • Pi.single b (1:K) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨∑ b, C (u b) * f b,?_⟩
  intro t h
  conv_rhs => rw [hu, map_sum, Finset.sum_apply]
  simp only [eval_finsetSum, eval_mul, eval_C, fun b => hf b t h, map_smul, Pi.smul_apply,
    smul_eq_mul]

theorem motion_poly (A : Pencil K v) (x : Var d v → K) (f : Poly K d v) :
    ∃ P : K[X], ∀ t (h : IsUnit (matrixAt A t)),
      P.eval t = MvPolynomial.aeval (moved (byMatrix _ h) x) f := by
  have aux (a : Var d v) : ∃ P : K[X], ∀ t (h : IsUnit (matrixAt A t)),
      P.eval t = moved (byMatrix _ h) x a := by
    cases a with
    | inl a => exact motion_one A (fun l => x (.inl (a.1,l))) a.2
    | inr a => exact motion_two A (fun l => x (.inr (a.1,l))) a.2
  choose m hm using aux
  refine ⟨MvPolynomial.aeval m f, ?_⟩
  intro t h
  have he : (aeval (R := K) t).comp (MvPolynomial.aeval m) =
      MvPolynomial.aeval (moved (byMatrix _ h) x) := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hm _ _ h
  exact DFunLike.congr_fun he f

end W4_CoupledCluster.Stage12CCdeg
