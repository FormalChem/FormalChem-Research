module

public import Batteries.Tactic.OpenPrivate
public import FormalChemResearch.MoharMedians.Extensions.Conjecture62Extensions
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

namespace FormalChemResearch.MoharMedians.Extensions.Star
open Matrix Finset FormalChemResearch.MoharMedians
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem norm_nn (x : V → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/-- The orthogonal projection on the base eigenspaces at -2. -/
structure Projection (A P : Matrix V V ℝ) : Prop where
  sym : P.IsSymm
  idem : P * P = P
  lower : ∀ x, -2 * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x)

variable {A P : Matrix V V ℝ}

omit [DecidableEq V] in
theorem proj_norm (h : Projection A P) (x : V → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
  rw [h.sym.dotProduct_mulVec_comm, mulVec_mulVec, h.idem]

omit [DecidableEq V] in
theorem proj_le (hs : P.IsSymm) (hi : P * P = P) (x : V → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  have h := norm_nn (x - P *ᵥ x)
  have he : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    rw [hs.dotProduct_mulVec_comm, mulVec_mulVec, hi]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, he, dotProduct_comm (P *ᵥ x) x] at h
  linarith

omit [DecidableEq V] in
theorem completion (h : Projection A P) (s : ℝ) (hs : 0 < s) (hs' : s < 2)
    (x z : V → ℝ) (he : P *ᵥ ((2-s) • x - z) = 0) :
    2*(z ⬝ᵥ (P *ᵥ z)) - (2-s)*(z ⬝ᵥ z) ≤
      (2-s)*s*(x ⬝ᵥ (A *ᵥ x) + s*(x ⬝ᵥ x) + 2*(x ⬝ᵥ z)) := by
  rw [mulVec_sub, mulVec_smul, sub_eq_zero] at he
  have h₁ := proj_le h.sym h.idem (s • x + z)
  have h₂ : P *ᵥ (s • x + z) = (2:ℝ) • (P *ᵥ x) := by
    rw [mulVec_add, mulVec_smul, ← he, ← add_smul, add_sub_cancel]
  rw [← proj_norm h, h₂, smul_dotProduct, dotProduct_smul, proj_norm h] at h₁
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm z x] at h₁
  have h₃ := mul_le_mul_of_nonneg_left (h.lower x) hs.le
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (sub_nonneg.mpr hs'.le)
  rw [← proj_norm h z, ← he, smul_dotProduct, dotProduct_smul, proj_norm h]
  simp only [smul_eq_mul]
  linarith only [h₄]

/- On a nonpositive tail of the bridged matrix the projected map is injective.
The extra scalar supplies the strict count improvement in the balanced internal-hub case. -/
omit [DecidableEq V] in
theorem joint_zero (h : Projection A P) {s : ℝ} (hs : 6/5 < s) (hs' : s < 2)
    (x e u : V → ℝ) (t : ℝ)
    (hx : x ⬝ᵥ (A *ᵥ x) + s*(x ⬝ᵥ x) + 2*(e ⬝ᵥ x)*(u ⬝ᵥ x) ≤ 0)
    (he : let a := u ⬝ᵥ x + t
          let b := e ⬝ᵥ x + t
          let z := a • e + b • u
          P *ᵥ ((2-s) • x - z) = 0)
    (hz : ∀ a b : ℝ, a = 0 ∨ (9/5 < s ∧ 0 < u ⬝ᵥ u ∧ 2/5 ≤ e ⬝ᵥ (P *ᵥ e)) →
      let z := a • e + b • u
      (2/5:ℝ)*(z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) ∧ a^2 ≤ z ⬝ᵥ z ∧
        (0 < u ⬝ᵥ u → a^2 + b^2 ≤ z ⬝ᵥ z))
    (ha : u ⬝ᵥ x + t = 0 ∨ (9/5 < s ∧ 0 < u ⬝ᵥ u ∧ 2/5 ≤ e ⬝ᵥ (P *ᵥ e))) :
    x = 0 ∧ t = 0 := by
  let a := u ⬝ᵥ x + t
  let b := e ⬝ᵥ x + t
  let z := a • e + b • u
  have he' : P *ᵥ ((2-s) • x - z) = 0 := he
  obtain ⟨hl,_,hb⟩ := hz a b ha
  have hc := completion h s (by linarith) hs' x z he'
  have hcross : x ⬝ᵥ z = a*(e ⬝ᵥ x) + b*(u ⬝ᵥ x) := by
    unfold z
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm x e, dotProduct_comm x u]
    rfl
  have hm : x ⬝ᵥ (A *ᵥ x) + s*(x ⬝ᵥ x) + 2*(x ⬝ᵥ z) ≤ 2*a*b - 2*t^2 := by
    rw [hcross]; unfold a b; linarith
  have hp : 0 < (2-s)*s := mul_pos (by linarith) (by linarith)
  have hle := hc.trans (mul_le_mul_of_nonneg_left hm hp.le)
  have hz0 : z = 0 := by
    by_contra hn
    have hzz : 0 < z ⬝ᵥ z := (norm_nn z).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    change 2/5*(z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) at hl
    rcases ha with h0|⟨hs9,hu,_⟩
    · change a = 0 at h0
      rw [h0] at hle
      linarith only [hle,hl,mul_pos (sub_pos.mpr hs) hzz,
        mul_nonneg hp.le (sq_nonneg t)]
    · have hb' : 2*a*b - 2*t^2 ≤ z ⬝ᵥ z := by
        have hh : a^2 + b^2 ≤ z ⬝ᵥ z := hb hu
        linarith [sq_nonneg (a-b),sq_nonneg t]
      have hh := hle.trans (mul_le_mul_of_nonneg_left hb' hp.le)
      have ht : (2-s)*s < s-6/5 := by nlinarith
      linarith only [hh,hl,mul_lt_mul_of_pos_right ht hzz]
  have px : P *ᵥ x = 0 := by
    rw [hz0, sub_zero, mulVec_smul] at he'
    exact (smul_eq_zero.mp he').resolve_left (by linarith)
  have hlx := h.lower x
  rw [px,dotProduct_zero] at hlx
  have h0 : a = 0 := by
    have hh : a^2 ≤ z ⬝ᵥ z := (hz a b ha).2.1
    rw [hz0,dotProduct_zero] at hh
    nlinarith
  rw [hz0,dotProduct_zero,h0] at hm
  have hn := mul_nonneg (show 0 ≤ s by linarith) (norm_nn x)
  have ht : t = 0 := by nlinarith
  refine ⟨dotProduct_self_eq_zero.mp ?_, ht⟩
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [sq_nonneg t] :
    s*(x ⬝ᵥ x) ≤ 0) (by linarith)) (norm_nn _)

theorem tail_space (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) :
    ∃ f : ({i // adjacencyEigenvalue G i ≤ -s} → ℝ) →ₗ[ℝ] V → ℝ, Function.Injective f ∧
      ∀ x, f x ⬝ᵥ (G.adjMatrix ℝ *ᵥ f x) + s*(f x ⬝ᵥ f x) ≤ 0 := by
  let T := {i // adjacencyEigenvalue G i ≤ -s}
  let U : Matrix V V ℝ := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvectorUnitary
  let E : (T → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.pi fun i =>
    if hi : adjacencyEigenvalue G i ≤ -s then LinearMap.proj (⟨i,hi⟩ : T) else 0
  have ev (x : T → ℝ) (i : V) :
      E x i = if hi : adjacencyEigenvalue G i ≤ -s then x ⟨i,hi⟩ else 0 := by
    by_cases hi : adjacencyEigenvalue G i ≤ -s <;> simp [E,hi]
  let f := U.mulVecLin.comp E
  refine ⟨f, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he : E x = 0 := by
      have := congrArg (fun a => star U *ᵥ a) hx
      simpa [f, mulVec_mulVec, U, Unitary.coe_star_mul_self] using this
    funext i
    simpa [ev, i.property] using congrFun he i
  intro x
  have he := quadratic_in_eigenbasis (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) (E x) 1
  dsimp only at he
  rw [one_mul] at he
  have hn : f x ⬝ᵥ f x = ∑ i, E x i ^ 2 := by
    simpa only [dotProduct, pow_two] using! eigenbasis_preserves_squares (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) (E x)
  rw [hn]
  change (U *ᵥ E x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (U *ᵥ E x)) + _ ≤ 0
  rw [he, mul_sum, ← sum_add_distrib]
  apply sum_nonpos
  intro i _
  by_cases hi : adjacencyEigenvalue G i ≤ -s
  · rw [one_mul, ← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by change adjacencyEigenvalue G i + s ≤ 0; linarith)
      (sq_nonneg _)
  simp [ev,hi]

theorem rank_trace (h : Projection A P) :
    (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) = P.trace := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, h.idem]
  rw [← ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace, Matrix.trace_toLin'_eq]

omit [DecidableEq V] in
theorem projected (h : Projection A P) (e u : V → ℝ)
    (heu : e ⬝ᵥ u = 0) (hee : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 0 ∨ 1 ≤ u ⬝ᵥ u)
    (hpu : 2/5*(u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u)) (hpe : e ⬝ᵥ (P *ᵥ u) = 0)
    (s a b : ℝ) (ha : a = 0 ∨ (9/5 < s ∧ 0 < u ⬝ᵥ u ∧ 2/5 ≤ e ⬝ᵥ (P *ᵥ e))) :
    let z := a • e + b • u
    2/5*(z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) ∧ a^2 ≤ z ⬝ᵥ z ∧
      (0 < u ⬝ᵥ u → a^2 + b^2 ≤ z ⬝ᵥ z) := by
  intro z
  have he : z ⬝ᵥ z = a^2 + b^2*(u ⬝ᵥ u) := by
    simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm u e, heu, hee]
    ring
  rw [he]
  refine ⟨?_, le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (norm_nn _)), ?_⟩
  · have hpe' : u ⬝ᵥ (P *ᵥ e) = 0 := h.sym.dotProduct_mulVec_comm.trans hpe
    simp only [z, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hpe, hpe']
    have hb := mul_le_mul_of_nonneg_left hpu (sq_nonneg b)
    rcases ha with rfl|⟨_,_,h⟩
    · linarith
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  intro hp
  nlinarith [mul_le_mul_of_nonneg_left (hu.resolve_left hp.ne') (sq_nonneg b)]

/-- Inertia bounds for a star perturbation of a disjoint base matrix. -/
theorem star_count (G : SimpleGraph V) [DecidableRel G.Adj] (h : Projection A P)
    (e u : V → ℝ) (hadj : G.adjMatrix ℝ = A + vecMulVec e u + vecMulVec u e)
    (heu : e ⬝ᵥ u = 0) (hee : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 0 ∨ 1 ≤ u ⬝ᵥ u)
    (hpu : 2/5*(u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u)) (hpe : e ⬝ᵥ (P *ᵥ u) = 0)
    (s : ℝ) (hs : 6/5 < s) :
    let n := (Fintype.card {i // adjacencyEigenvalue G i ≤ -s} : ℝ)
    (2 < s → n ≤ 1) ∧ (s < 2 → n ≤ P.trace ∧
      (9/5 < s → 0 < u ⬝ᵥ u → 2/5 ≤ e ⬝ᵥ (P *ᵥ e) → n+1 ≤ P.trace)) := by
  classical
  intro n
  let T := {i // adjacencyEigenvalue G i ≤ -s}
  obtain ⟨f,hf,hq⟩ := tail_space G s
  have hv (x y w : V → ℝ) : vecMulVec y w *ᵥ x = (w ⬝ᵥ x) • y := by
    rw [vecMulVec_mulVec]; ext i; simp [mul_comm]
  have hform (y : T → ℝ) :
      f y ⬝ᵥ (A *ᵥ f y) + s*(f y ⬝ᵥ f y) + 2*(e ⬝ᵥ f y)*(u ⬝ᵥ f y) ≤ 0 := by
    have hh := hq y
    rw [hadj, add_mulVec, add_mulVec, hv, hv, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_comm (f y) e, dotProduct_comm (f y) u] at hh
    simp only [smul_eq_mul] at hh
    linarith
  have fzero (y : T → ℝ) (hy : f y = 0) : y = 0 := hf (hy.trans (map_zero f).symm)
  constructor
  · intro hs2
    let L : (T → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => e ⬝ᵥ f y
        map_add' := by intros; simp [dotProduct_add]
        map_smul' := by intros; simp [dotProduct_smul] }
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      change e ⬝ᵥ f y = 0 at hy
      have hh := hform y
      rw [hy] at hh
      apply fzero
      apply dotProduct_self_eq_zero.mp
      have h₁ := h.lower (f y)
      have h₂ := proj_le h.sym h.idem (f y)
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith :
        (s-2)*(f y ⬝ᵥ f y) ≤ 0) (by linarith)) (norm_nn _)
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hh
    change (Fintype.card T : ℝ) ≤ 1
    exact_mod_cast hh
  intro hs2
  let L : ((T → ℝ) × ℝ) →ₗ[ℝ] V → ℝ :=
    { toFun := fun p => (2-s) • f p.1 -
        ((u ⬝ᵥ f p.1 + p.2) • e + (e ⬝ᵥ f p.1 + p.2) • u)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]
        module
      map_smul' := by
        intro a x
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul,
          RingHom.id_apply, smul_eq_mul]
        module }
  let F := P.toLin'.rangeRestrict.comp L
  have hz (y : T → ℝ) (t : ℝ) (hy : F (y,t) = 0)
      (ha : u ⬝ᵥ f y + t = 0 ∨ (9/5 < s ∧ 0 < u ⬝ᵥ u ∧ 2/5 ≤ e ⬝ᵥ (P *ᵥ e))) :
      y = 0 ∧ t = 0 := by
    have hh : P *ᵥ L (y,t) = 0 := congrArg Subtype.val hy
    have h0 := joint_zero h hs hs2 (f y) e u t (hform y) hh
      (projected h e u heu hee hu hpu hpe s) ha
    exact ⟨fzero y h0.1,h0.2⟩
  rw [← rank_trace h]
  constructor
  · let I : (T → ℝ) →ₗ[ℝ] ((T → ℝ) × ℝ) :=
      { toFun := fun y => (y, -(u ⬝ᵥ f y))
        map_add' := by intros; simp [dotProduct_add, add_comm]
        map_smul' := by intros; simp [dotProduct_smul] }
    have hinj : Function.Injective (F.comp I) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      exact (hz y (-(u ⬝ᵥ f y)) hy (Or.inl (add_neg_cancel _))).1
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change (Fintype.card T : ℝ) ≤ _
    exact_mod_cast hh
  intro hs9 hu' he'
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y,t⟩ hy
    obtain ⟨rfl,rfl⟩ := hz y t hy (Or.inr ⟨hs9,hu',he'⟩)
    rfl
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hh
  change (Fintype.card T : ℝ)+1 ≤ _
  exact_mod_cast hh

end FormalChemResearch.MoharMedians.Extensions.Star
