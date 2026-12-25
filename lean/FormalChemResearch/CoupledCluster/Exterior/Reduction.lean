module

public import FormalChemResearch.CoupledCluster.Exterior.Action

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Reduction
open Cartan Chart Certificates Cone
noncomputable section
/-! ## The two projections of the incidence cone -/

abbrev halfIndex := finProdFinEquiv (m := 3) (n := 28)

def flattenHalf : Z412Half ≃ₗ[ℂ] Point 84 where
  toFun U j := U (halfIndex.symm j).1 (halfIndex.symm j).2
  invFun x a j := x (halfIndex (a,j))
  left_inv U := by funext i j; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flattenHalf_compat (U V : Z412Half) :
    flatten412 (U,V) = Fin.append (flattenHalf U) (flattenHalf V) := by
  funext j
  cases j using Fin.addCases (m := 84) (n := 84) with
  | left j =>
    rw [Fin.append_left]
    obtain ⟨⟨a,b⟩,rfl⟩ := halfIndex.surjective j
    have h : Fin.castAdd 84 (halfIndex (a,b)) = blockIndex a b := by
      apply Fin.ext; change b.val + 28 * a.val = 28 * a.val + b.val; omega
    rw [h]
    change flattenFn (U,V) (blockIndex a b) = _
    rw [flatten_block]
    simp [flattenHalf]
  | right j =>
    rw [Fin.append_right]
    obtain ⟨⟨a,b⟩,rfl⟩ := halfIndex.surjective j
    have h : Fin.natAdd 84 (halfIndex (a,b)) = dualIndex a b := by
      apply Fin.ext; change 84 + (b.val + 28 * a.val) = 28 * (a.val + 3) + b.val; omega
    rw [h]
    change flattenFn (U,V) (dualIndex a b) = _
    rw [flatten_dual]
    simp [flattenHalf]

private theorem half_dot (U V : Z412Half) :
    dotProduct (flattenHalf U) (flattenHalf V) = ∑ i, dotProduct (U i) (V i) := by
  unfold dotProduct
  rw [← halfIndex.sum_comp, Fintype.sum_prod_type]
  simp [flattenHalf]

def blockAction : Point 70 →ₗ[ℂ] Point 84 →ₗ[ℂ] Point 84 where
  toFun α := {
    toFun := fun x => flattenHalf (fun a => wedgeLin α *ᵥ flattenHalf.symm x a)
    map_add' := by
      intro x y
      rw [← map_add]
      refine congrArg flattenHalf ?_
      funext i
      simp only [map_add,Pi.add_apply,Matrix.mulVec_add]
    map_smul' := by
      intro c x
      rw [RingHom.id_apply, ← map_smul]
      refine congrArg flattenHalf ?_
      funext i
      simp only [map_smul,Pi.smul_apply, Matrix.mulVec_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply, map_add, Matrix.add_mulVec]
    rw [← map_add]; rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply, RingHom.id_apply,
      map_smul, Matrix.smul_mulVec]
    rw [← map_smul]; rfl

def alphaMatrix (α : Z412Alpha) := LinearMap.toMatrix' (blockAction α)
def baseMatrix (x : Point 84) := (LinearMap.toMatrix' (blockAction.flip x))ᵀ

private theorem matrix_polys {n m r : ℕ} (T : Point n →ₗ[ℂ] Point m →ₗ[ℂ] Point r)
    (i : Fin r) (j : Fin m) :
    ∃ p : Ordered.Poly n, ∀ x, eval x p = (T x).toMatrix' i j := by
  obtain ⟨f,h⟩ := linear_polys (T.flip (Pi.single j 1))
  exact ⟨f i,fun x => congrFun (congrFun h x) i⟩

theorem alpha_mul (α : Z412Alpha) (U : Z412Half) :
    alphaMatrix α *ᵥ flattenHalf U = flattenHalf (fun i => wedgeMatrix48 α *ᵥ U i) := by
  rw [alphaMatrix,LinearMap.toMatrix'_mulVec]
  change flattenHalf (fun i => wedgeMatrix48 α *ᵥ flattenHalf.symm (flattenHalf U) i) = _
  rw [LinearEquiv.symm_apply_apply]

theorem dual_mul (x : Point 84) (α : Z412Alpha) :
    (baseMatrix x)ᵀ *ᵥ α = alphaMatrix α *ᵥ x := by
  rw [baseMatrix, transpose_transpose,alphaMatrix, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  rfl

theorem zero_iff (U V : Z412Half) :
    (U,V) ∈ z412ZeroLocus ↔ baseMatrix (flattenHalf U) *ᵥ flattenHalf V = 0 := by
  rw [← dotProduct_eq_zero_iff]
  apply forall_congr'
  intro α
  rw [dotProduct_comm,← transpose_transpose (baseMatrix _), dotProduct_transpose_mulVec,
    dual_mul,alpha_mul,half_dot]
  apply iff_of_eq
  apply congrArg (· = (0 : ℂ))
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg (fun W => dotProduct (U i) (W *ᵥ V i)) (wedge_symm α).symm).trans
    (dotProduct_transpose_mulVec _ _ _)

theorem alpha_rank_bound (α : Z412Alpha) :
    84 ≤ (alphaMatrix α).rank + 3 * (28 - (wedgeMatrix48 α).rank) := by
  let K := LinearMap.ker (alphaMatrix α).mulVecLin
  let J := LinearMap.ker (wedgeMatrix48 α).mulVecLin
  have hmem (y : K) (i : Fin 3) : flattenHalf.symm y.val i ∈ J := by
    have he : alphaMatrix α *ᵥ y.val = 0 := y.property
    have h := alpha_mul α (flattenHalf.symm y.val)
    rw [LinearEquiv.apply_symm_apply,he] at h
    have hz := flattenHalf.injective (h.symm.trans (map_zero flattenHalf).symm)
    exact congrFun hz i
  let L : K →ₗ[ℂ] (Fin 3 → J) := {
    toFun := fun y i => ⟨_,hmem y i⟩
    map_add' := by intros; funext i; apply Subtype.ext; simp
    map_smul' := by intros; funext i; apply Subtype.ext; simp }
  have hi : Function.Injective L := by
    intro y z h
    exact Subtype.ext (flattenHalf.symm.injective (funext fun i =>
      congrArg Subtype.val (congrFun h i)))
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl
  have h1 := (alphaMatrix α).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (wedgeMatrix48 α).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h1 h2
  unfold K J at hl
  unfold Matrix.rank
  omega

def z412CorankBase (c : Fin 71) : Set Z412Half :=
  {U | (baseMatrix (flattenHalf U)).rank = 70 - c.val}

def corankBaseDim (c : Fin 71) : ℕ := krullDim (flattenHalf '' z412CorankBase c)

def z412IncidenceCone : Set (Point 154) :=
  puncturedFiber Set.univ (fun x => Matrix.transpose (baseMatrix x))

def incidenceDim : ℕ := krullDim z412IncidenceCone - 1

theorem incidence_iff (U : Z412Half) (α : Z412Alpha) :
    Fin.append (flattenHalf U) α ∈ z412IncidenceCone ↔
      α ≠ 0 ∧ ∀ i, wedgeMatrix48 α *ᵥ U i = 0 := by
  constructor
  · rintro ⟨x,_,y,hy,h,e⟩
    have hx : x = flattenHalf U := by
      funext j; simpa using congrFun e (Fin.castAdd 70 j)
    have ha : y = α := by
      funext j; simpa using congrFun e (Fin.natAdd 84 j)
    subst x y
    rw [dual_mul,alpha_mul] at h
    exact ⟨hy,fun i => congrFun (flattenHalf.injective (h.trans (map_zero flattenHalf).symm)) i⟩
  · rintro ⟨ha,h⟩
    exact ⟨_,Set.mem_univ _,α,ha,by rw [dual_mul,alpha_mul,show (fun i => wedgeMatrix48 α *ᵥ U i) = 0
      from funext h,map_zero],rfl⟩

private theorem incidence_lower {B : Set (Point 84)} {d : ℕ} (hb : B.Nonempty) (hd : 1 ≤ d)
    (hr : ∀ x ∈ B, (baseMatrix x).rank + d ≤ 70) :
    krullDim B + d ≤ krullDim z412IncidenceCone := by
  let M (x : Point 84) := (baseMatrix x)ᵀ
  have hh (x) (hx : x ∈ B) : (M x).rank + d ≤ 70 := by
    unfold M
    rw [Matrix.rank_transpose]
    exact hr x hx
  apply (linear_fiber_krullDim_ge B M hb hh).trans
  rw [← linear_fiber_remove_zero B M hd hh]
  apply krullDim_mono
  rintro _ ⟨x,_,y,hy,h,rfl⟩
  exact ⟨x,Set.mem_univ _,y,hy,h,rfl⟩

theorem incidence_origin : 70 ≤ krullDim z412IncidenceCone := by
  have hh := incidence_lower (B := {0}) (d := 70) (Set.singleton_nonempty _) (by decide)
    (by
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      simp [baseMatrix])
  omega

theorem incidence_over_base (c : Fin 71) (hc : 1 ≤ c.val) :
    corankBaseDim c + (c.val - 1) ≤ incidenceDim := by
  unfold incidenceDim corankBaseDim
  obtain he | hn := (flattenHalf '' z412CorankBase c).eq_empty_or_nonempty
  · rw [he, krullDim_empty]
    have := incidence_origin
    omega
  have hh := incidence_lower hn hc (by
    rintro _ ⟨U,hU,rfl⟩
    change (baseMatrix (flattenHalf U)).rank = 70 - c.val at hU
    omega)
  omega

private def alphaStratum (k : Fin 29) : Set Z412Alpha :=
  {α | α ≠ 0 ∧ (wedgeMatrix48 α).rank = k.val}

private def flipPolys : Fin (84+70) → Ordered.Poly (70+84) :=
  Fin.append (fun i => X (Fin.natAdd 70 i)) (fun i => X (Fin.castAdd 84 i))

private theorem flip_append (α : Z412Alpha) (x : Point 84) :
    polyMap flipPolys (Fin.append α x) = Fin.append x α := by
  funext j
  cases j using Fin.addCases <;> simp [polyMap,flipPolys]

theorem incidence_over_alpha :
    incidenceDim ≤ z412IncidenceBound (fun k => krullDim (z412RankLocus ℂ k)) := by
  unfold incidenceDim
  apply Nat.sub_le_iff_le_add.mpr
  let U (k : Fin 29) := polyMap flipPolys '' linearFiber (alphaStratum k) alphaMatrix
  apply krullDim_cover U
  · rintro _ ⟨x,_,α,ha,hy,rfl⟩
    have hk := (wedgeMatrix48 α).rank_le_card_width
    rw [Fintype.card_fin] at hk
    let k : Fin 29 := ⟨_,Nat.lt_succ_of_le hk⟩
    rw [dual_mul] at hy
    exact ⟨k,_,⟨α,⟨ha,rfl⟩,x,hy,rfl⟩,flip_append α x⟩
  · intro k
    by_cases hs : k.val ≤ 5
    · have hh : alphaStratum k = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro α ⟨ha,he⟩
        have h : α ∈ z412RankLocus ℂ k := he.le
        rw [z412_rank_locus_small ℂ k hs] at h
        exact ha h
      have he : U k = ∅ := by ext; simp [U,hh,linearFiber]
      rw [he, krullDim_empty]
      exact Nat.zero_le _
    apply (krullDim_poly_image_le _ _).trans
    have hl := linear_fiber_krullDim_le (d := 3 * (28 - k.val)) (alphaStratum k) alphaMatrix
      (matrix_polys blockAction) (by omega) (by
        rintro α ⟨_,h⟩
        exact h ▸ alpha_rank_bound α)
    have hm := krullDim_mono (show alphaStratum k ⊆ z412RankLocus ℂ k from
      fun _ h => h.2.le)
    unfold z412IncidenceBound
    apply le_trans _ (Nat.add_le_add_right (Finset.le_sup
      (f := fun j : Fin 29 => if j.val = 0 then 0 else
        krullDim (z412RankLocus ℂ j) - 1 + 3 * (28 - j.val))
      (Finset.mem_univ k)) 1)
    rw [ite_eq_right (by omega : k.val ≠ 0)]
    omega

theorem projection : zeroDim z412ZeroLocus ≤ max 98
    (Finset.univ.sup fun c : Fin 71 => if c.val = 0 then 0 else corankBaseDim c + (14+c.val)) := by
  let U (c : Fin 71) := linearFiber (flattenHalf '' z412CorankBase c) baseMatrix
  unfold zeroDim
  apply krullDim_cover U
  · rintro _ ⟨⟨x,y⟩,h,rfl⟩
    have hr := (baseMatrix (flattenHalf x)).rank_le_card_height
    rw [Fintype.card_fin] at hr
    let c : Fin 71 := ⟨70 - (baseMatrix (flattenHalf x)).rank, by omega⟩
    have hc : x ∈ z412CorankBase c := Nat.sub_sub_self hr |>.symm
    exact ⟨c,_,⟨x,hc,rfl⟩,_,(zero_iff x y).mp h,(flattenHalf_compat x y).symm⟩
  · intro c
    have hh := linear_fiber_krullDim_le (d := 14 + c.val)
      (flattenHalf '' z412CorankBase c) baseMatrix
      (fun i j => matrix_polys blockAction.flip j i) (by omega) (by
        rintro _ ⟨x,hx,rfl⟩
        change (baseMatrix (flattenHalf x)).rank = 70 - c.val at hx
        omega)
    apply hh.trans
    by_cases h : c.val = 0
    · apply le_max_of_le_left
      have := krullDim_le_ambient 84 (flattenHalf '' z412CorankBase c)
      omega
    · apply le_max_of_le_right
      apply le_trans _ (Finset.le_sup (f := fun c : Fin 71 =>
        if c.val = 0 then 0 else corankBaseDim c + (14 + c.val)) (Finset.mem_univ c))
      rw [ite_eq_right h]
      exact le_rfl

/-! ## Reduction to the four invariant-theoretic inputs -/

structure Z412MinimalGITPremises where
  p : Fin 7 → {f : MvPolynomial (Fin 70) ℂ // aeval (0 : Z412Alpha) f = 0}
  chevalley_image : ∀ k, (fun x i => aeval x (p i).1) '' z412RankLocus ℂ k =
    (fun x i => aeval x (p i).1) '' z412CartanSlice k
  nullcone_classification : ∀ x, (∀ i, aeval x (p i).1 = 0) →
    x = 0 ∨ ∃ i, x ∈ sl8Orbit i
  orbit_dimension : ∀ i, krullDim (sl8Orbit i) =
    ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank

theorem image_finite_cover (p : Fin 7 → Ordered.Poly 70) (S : Set Z412Alpha)
    (V : Finset (Fin 28) → Submodule ℂ (Point 7)) (n : ℕ)
    (h : ∀ x ∈ S, ∃ A, ∃ c ∈ V A, cartanEmbed c = x)
    (hv : ∀ A, Module.finrank ℂ (V A) ≤ n) : krullDim (polyMap p '' S) ≤ n := by
  obtain ⟨g,hg⟩ := linear_polys (cartanLinear ℂ)
  let f (i : Fin 7) := aeval g (p i)
  apply krullDim_cover (fun A => polyMap f '' (V A : Set (Point 7)))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,c,hc,rfl⟩ := h x hx
    refine ⟨A,c,hc,?_⟩
    funext i
    exact (eval_comp g c (p i)).trans (by rw [hg]; rfl)
  · exact fun A => (krullDim_poly_image_subspace_le (V A) f).trans (hv A)

def Z412MinimalGITPremises.toCoreAG (G : Z412MinimalGITPremises) : Z412CoreAGPremises where
  π := polyMap (fun i => (G.p i).1)
  chevalley_image := G.chevalley_image
  image_finite_cover := image_finite_cover _
  git_slice := by
    intro k S hs
    have h0 := component_zero k S hs
    obtain ⟨P,hP,rfl⟩ := hs
    have : P.IsPrime := hP.1.1
    exact krullDim_cone_le_image_add_zero_fiber P h0 _ (funext fun i => (G.p i).2)
  orbit := sl8Orbit
  nullcone_classification := fun x h => G.nullcone_classification x (congrFun h)
  orbit_dimension := G.orbit_dimension
  component_invariant := component_invariant
  bordered_minors := fun S hs hp hr hk _ => bordered_minors S hs hp hr hk
  incidenceDim := incidenceDim
  corankBaseDim := corankBaseDim
  incidence_over_alpha := incidence_over_alpha
  incidence_over_base := incidence_over_base
  projection := projection

theorem z412_complete_intersection_of_minimal_git (G : Z412MinimalGITPremises) :
    (∀ k : Fin 29, krullDim (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    incidenceDim ≤ 83 ∧ zeroDim z412ZeroLocus = 98 :=
  z412_complete_intersection_of_core_ag G.toCoreAG


end
end FormalChemResearch.CoupledCluster.Exterior.Reduction
