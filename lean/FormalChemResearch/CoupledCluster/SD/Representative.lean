module

public import FormalChemResearch.CoupledCluster.SD.Smooth

@[expose] public section


noncomputable section
open Matrix Module

namespace FormalChemResearch.CCSD.Four

def diagZ (r : ℕ) (a : A1) : ℤ :=
  if a.fst = a.snd ∧ (∀ i ∈ a.fst.val, i.val < r) then 1 else 0

def diagonalS (K : Type) [Field K] (r : ℕ) : Singles K := Function.comp (Int.castRingHom K) (diagZ r)

theorem diag_entry (K : Type) [Field K] (r : ℕ) (i j : I) :
    diagonalS K r (atom i,atom j) = if i = j ∧ i.val < r then 1 else 0 := by
  simp [diagonalS,diagZ,atom]

def singleEquiv : I ≃ Occ 4 1 := Equiv.ofBijective (fun i => atom i) ⟨atom_injective,atom_surjective⟩

theorem diag_rank (K : Type) [Field K] (r : ℕ) (hr : r ≤ 4) :
    (singleMatrix (diagonalS K r)).rank = r := by
  classical
  let w : I → K := fun i => if i.val < r then 1 else 0
  have he : (singleMatrix (diagonalS K r)).submatrix singleEquiv singleEquiv = diagonal w := by
    ext i j
    change diagonalS K r (atom i,atom j) = _
    rw [diag_entry,Matrix.diagonal_apply]
    unfold w
    split_ifs <;> grind
  rw [← Matrix.rank_submatrix _ singleEquiv singleEquiv, he, Matrix.rank_diagonal]
  simp only [w, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  interval_cases r <;> decide

variable {K : Type} [Field K]

/-- Hessian of the divided square restricted to the linear fibre. -/
def restrictedHessian (s : Singles K) :
    (multiplySingle s).ker →ₗ[K] Dual K (multiplySingle s).ker :=
  let V := LinearMap.ker (multiplySingle s)
  V.subtype.dualMap.comp ((pairing K).comp V.subtype)

def HessianRank (s : Singles K) := finrank K (LinearMap.range (restrictedHessian s))

private theorem independent_lower {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n : ℕ} (z : Fin n → V) (l : Fin n → V →ₗ[K] K)
    (hd : ∀ i, l i (z i) ≠ 0) (ho : ∀ i j, i ≠ j → l j (z i) = 0) :
    n ≤ finrank K V := by
  have hli : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (l i) hg
    rw [map_sum,map_zero,Finset.sum_eq_single i] at h
    · rw [map_smul,smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (hd i)
    · intro j _ hj
      rw [map_smul,ho j i hj, smul_zero]
    · simp
  simpa using hli.fintype_card_le_finrank

private theorem form_rank {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (H : V →ₗ[K] Dual K V) (n : ℕ) (x y : Fin n → V)
    (hd : ∀ i, H (x i) (y i) ≠ 0)
    (ho : ∀ i j, i ≠ j → H (x i) (y j) = 0) : n ≤ finrank K H.range := by
  let z : Fin n → H.range := fun i => ⟨H (x i),LinearMap.mem_range_self H _⟩
  let l (i : Fin n) : H.range →ₗ[K] K :=
    (Module.Dual.eval K V (y i)).comp H.range.subtype
  exact independent_lower (K := K) (V := H.range) z l hd ho

theorem hessian_bound (s : Singles K) (n : ℕ) (x y : Fin n → Doubles K)
    (hx : ∀ i, x i ∈ (multiplySingle s).ker)
    (hy : ∀ j, y j ∈ (multiplySingle s).ker)
    (hd : ∀ i, pairing K (x i) (y i) ≠ 0)
    (ho : ∀ i j, i ≠ j → pairing K (x i) (y j) = 0) : n ≤ HessianRank s := by
  exact form_rank (restrictedHessian s) n (fun i => ⟨x i,hx i⟩)
    (fun j => ⟨y j,hy j⟩) hd ho

structure FibreCertificate (r n : ℕ) where
  col : Fin n → B → ℤ
  pivot : Fin n → Exc 4 4 2
  left : Fin 12 → Fin n
  right : Fin 12 → Fin n

namespace FibreCertificate
variable {r n : ℕ}

theorem sound (c : FibreCertificate r n) (K : Type) [Field K] [CharZero K]
    (hL : ∀ i z, wedge rfl (diagZ r) (c.col i) z = 0)
    (hp : ∀ i j, c.col i (c.pivot j) = if i = j then 1 else 0)
    (hh : ∀ i j, wedge rfl (c.col (c.left i)) (c.col (c.right j)) top4 ≠ 0 ↔ i = j) :
    n ≤ finrank K (multiplySingle (diagonalS K r)).ker ∧ 12 ≤ HessianRank (diagonalS K r) := by
  let x (i : Fin n) := Int.castRingHom K ∘ c.col i
  let V := (multiplySingle (diagonalS K r)).ker
  have hx (i : Fin n) : x i ∈ V := by
    apply LinearMap.mem_ker.mpr
    funext z
    have h := congrArg (Int.castRingHom K) (hL i z)
    rw [map_wedge,map_zero] at h
    exact h
  constructor
  · let l : V →ₗ[K] (Fin n → K) := LinearMap.pi fun j => (LinearMap.proj (c.pivot j)).comp V.subtype
    have hl : Function.Surjective l := by
      intro w
      refine ⟨∑ i, w i • (⟨x i,hx i⟩ : V), ?_⟩
      funext j
      rw [map_sum,Finset.sum_apply]
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      change ∑ i, w i * Int.castRingHom K (c.col i (c.pivot j)) = w j
      simp [hp]
    simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hl
  · have he (i j : Fin 12) : pairing K (x (c.left i)) (x (c.right j)) ≠ 0 ↔ i = j := by
      rw [← hh i j]
      have h (a : ℤ) : Int.castRingHom K a ≠ 0 ↔ a ≠ 0 := by simp
      rw [← h, map_wedge]
      rfl
    exact hessian_bound _ _ (x ∘ c.left) (x ∘ c.right) (fun _ => hx _) (fun _ => hx _)
      (fun i => (he i i).mpr rfl) (fun i j hij => not_ne_iff.mp (mt (he i j).mp hij))

end FibreCertificate

end FormalChemResearch.CCSD.Four
