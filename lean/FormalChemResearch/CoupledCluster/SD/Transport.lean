module

public import FormalChemResearch.CoupledCluster.SD.Action
public import FormalChemResearch.CoupledCluster.SD.Representative

@[expose] public section


noncomputable section
open Module Matrix

namespace FormalChemResearch.CCSD.GL

variable {K : Type} [Field K] {d v p q : ℕ}

def action (e : Space K d ≃ₗ[K] Space K d) (f : Space K v ≃ₗ[K] Space K v) (k : ℕ) :=
  LinearEquiv.trans (left e v k) ((flip K d v k).trans ((left f d k).trans (flip K v d k)))

theorem action_wedge (e : Space K d ≃ₗ[K] Space K d) (f : Space K v ≃ₗ[K] Space K v)
    (x : Exc d v p → K) (y : Exc d v q → K) :
    action e f (p+q) (wedge rfl x y) = wedge rfl (action e f p x) (action e f q y) := by
  simp only [action,LinearEquiv.trans_apply,left_wedge,flip_wedge]

def raw (x : Exc d v 1 → K) : Matrix (Fin d) (Fin v) K :=
  Matrix.of fun i j => x (Prod.mk (atom i) (atom j))

theorem raw_rank (x : Exc d v 1 → K) :
    (raw x).rank = (singleMatrix x).rank :=
  Matrix.rank_submatrix (singleMatrix x) (atoms d) (atoms v)

omit [Field K] in
theorem raw_injective : Function.Injective (raw (K := K) (d := d) (v := v)) := by
  intro x y h
  funext z
  obtain ⟨i,hi⟩ := atom_surjective z.1
  obtain ⟨j,hj⟩ := atom_surjective z.2
  rw [← Prod.mk.eta (p := z),← hi,← hj]
  exact congrArg (fun M => M i j) h

theorem action_raw (e : Space K d ≃ₗ[K] Space K d) (f : Space K v ≃ₗ[K] Space K v)
    (s : Exc d v 1 → K) (i : Fin d) (j : Fin v) :
    raw (action e f 1 s) i j = f (fun l => e (fun k => raw s k l) i) j := by
  change act f 1 (fun a => act e 1 (fun b => s (b,a)) (atom i)) (atom j) = _
  rw [act_one]
  simp only [Function.comp_def,act_one]
  rfl

theorem action_left_kernel (e : Space K d ≃ₗ[K] Space K d) (f : Space K v ≃ₗ[K] Space K v)
    (s : Exc d v 1 → K) (x : Exc d v 2 → K) :
    action e f 2 x ∈ (multiplySingle (action e f 1 s)).ker ↔ x ∈ (multiplySingle s).ker := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change wedge rfl (action e f 1 s) (action e f 2 x) = 0 ↔ wedge rfl s x = 0
  rw [← action_wedge, map_eq_zero_iff _ (action e f 3).injective]

def subEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (U : Submodule K V) (Z : Submodule K W) (h : ∀ x, e x ∈ Z ↔ x ∈ U) :
    U ≃ₗ[K] Z :=
  LinearEquiv.ofSubmodules e U Z (by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [h,Submodule.mem_map]
    exact ⟨fun ⟨a,ha,he⟩ => e.injective he ▸ ha, fun hx => ⟨x,hx,rfl⟩⟩)

def onKernel (e : Space K d ≃ₗ[K] Space K d) (f : Space K v ≃ₗ[K] Space K v)
    (s : Exc d v 1 → K) :=
  subEquiv (e := action e f 2) _ _ (action_left_kernel e f s)

private theorem rank_transport {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V]
    [Module K W] [Module.Finite K V] [Module.Finite K W] (e : V ≃ₗ[K] W)
    (A : V →ₗ[K] Dual K V) (B : W →ₗ[K] Dual K W)
    (h : ∀ x y, B (e x) (e y) = 0 ↔ A x y = 0) : finrank K A.range = finrank K B.range := by
  have he : ∀ x, e x ∈ B.ker ↔ x ∈ A.ker := by
    intro x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hz
      ext y
      exact (h x y).mp (by rw [hz]; rfl)
    · intro hz
      ext y
      obtain ⟨a,rfl⟩ := e.surjective y
      exact (h x a).mpr (by rw [hz]; rfl)
  have hh := (subEquiv e _ _ he).finrank_eq
  have hd := e.finrank_eq
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  omega

open Four

theorem hessian_transport (e f : Space K 4 ≃ₗ[K] Space K 4) (s : Singles K) :
    HessianRank s = HessianRank (action e f 1 s) := by
  apply rank_transport (onKernel e f s)
  intro x y
  have hz (u w : Doubles K) : pairing K u w = 0 ↔ wedge rfl u w = 0 := by
    constructor
    · intro h
      funext z
      rw [quad_unique z]
      exact h
    · intro h
      exact congrFun h top4
  change pairing K (action e f 2 x.val) (action e f 2 y.val) = 0 ↔
    pairing K x.val y.val = 0
  rw [hz,hz,← action_wedge,map_eq_zero_iff _ (action e f 4).injective]

def byMatrix (A : Matrix (Fin d) (Fin d) K) (h : IsUnit A) : Space K d ≃ₗ[K] Space K d :=
  Matrix.toLinearEquiv' A h.invertible

theorem byMatrix_apply (A : Matrix (Fin d) (Fin d) K) (h : IsUnit A) (x : Space K d) :
    byMatrix A h x = A.mulVec x := by
  rfl

def permute (p : Equiv.Perm (Fin d)) : Space K d ≃ₗ[K] Space K d where
  toFun := fun x => x ∘ p
  invFun := fun x => x ∘ p.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem normal4 (s : Singles K) :
    ∃ e f : Space K 4 ≃ₗ[K] Space K 4, action e f 1 s = diagonalS K (singleMatrix s).rank := by
  let M := raw s
  let r := M.rank
  have hr : r ≤ 4 := M.rank_le_width
  obtain ⟨A,B,e,hA,hB,h⟩ := M.exists_rank_normal_form
  let u : Fin r ⊕ Fin (4-r) ≃ I := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let p : Equiv.Perm I := u.symm.trans e.symm
  have hB' : IsUnit Bᵀ := by rwa [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,
    ← Matrix.isUnit_iff_isUnit_det]
  refine ⟨(byMatrix A hA).trans (permute p), (byMatrix Bᵀ hB').trans (permute p), ?_⟩
  apply raw_injective
  ext i j
  rw [action_raw,← raw_rank]
  simp only [LinearEquiv.trans_apply,byMatrix_apply,permute,LinearEquiv.coe_mk,
    LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply]
  change ∑ a, B a (p j) * (A * M) (p i) a = diagonalS K r (atom i,atom j)
  rw [diag_entry,show (∑ a, B a (p j) * (A * M) (p i) a) = (A*M*B) (p i) (p j)
    from Finset.sum_congr rfl fun _ _ => mul_comm _ _,h]
  obtain ⟨a,rfl⟩ := u.surjective i
  obtain ⟨b,rfl⟩ := u.surjective j
  have hp (a) : e (p (u a)) = a := by
    change e (e.symm (u.symm (u a))) = a
    rw [u.symm_apply_apply]
    exact e.apply_symm_apply a
  rw [submatrix_apply,hp,hp]
  simp only [u.injective.eq_iff]
  cases a <;> cases b <;> simp [u,finCongr] <;> rfl

end FormalChemResearch.CCSD.GL
