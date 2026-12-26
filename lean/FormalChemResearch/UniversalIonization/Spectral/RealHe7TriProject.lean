module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Decompose
public import FormalChemResearch.UniversalIonization.Operator.RadialBounds.GlobalDensityBarrier

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



open OAI.CoulombPauli (tensor tensorLeft tensor_ae tensor_inner eq_zero_of_tensor_orthogonal)

def putOrb (f : Orb) : PairL →L[ℂ] TriL :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ triSplit_mp).toContinuousLinearMap.comp (tensorLeft f)

theorem putOrb_eq (f : Orb) (k : PairL) : putOrb f k = directL k f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (tensor f k) triSplit_mp,
    triSplit_mp.quasiMeasurePreserving.ae (tensor_ae f k),directL_ae k f] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

theorem putOrb_inner (f g : Orb) (k l : PairL) :
    ⟪putOrb f k,putOrb g l⟫_ℂ = ⟪f,g⟫_ℂ * ⟪k,l⟫_ℂ :=
  ((Lp.compMeasurePreservingₗᵢ ℂ _ triSplit_mp).inner_map_map (tensor f k) (tensor g l)).trans
    (tensor_inner f g k l)

theorem directL_inner (f g : Orb) (k l : PairL) :
    ⟪directL k f,directL l g⟫_ℂ = ⟪f,g⟫_ℂ * ⟪k,l⟫_ℂ := by
  rw [← putOrb_eq,← putOrb_eq,putOrb_inner]

theorem putOrb_adj (f g : Orb) (k : PairL) :
    (putOrb f).adjoint (putOrb g k) = ⟪f,g⟫_ℂ • k := by
  apply ext_inner_left ℂ
  intro l
  rw [ContinuousLinearMap.adjoint_inner_right,putOrb_inner,inner_smul_right]

theorem putOrb_pairing (f : Orb) (k : PairL) (v : TriL) :
    ⟪putOrb f k,v⟫_ℂ = ∫ p, star (k p) * (∫ x, star (f x) * v (triJoin (x,p))) := by
  have hv := (Lp.memLp v).comp_measurePreserving triFlip_mp
  have hpair := OAI.Coulomb.integral_tensorPair (Lp.memLp k) (Lp.memLp f) hv
  simp only [OAI.Coulomb.fiberContract, Function.comp_apply] at hpair
  refine Eq.trans ?_ hpair
  rw [putOrb_eq,L2.inner_def,← triFlip_mp.integral_comp triFlip.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [triFlip_mp.quasiMeasurePreserving.ae (directL_ae k f)] with p hp
  rw [hp,triProduct]
  change ⟪f (triJoin.symm (triJoin (p.2,p.1))).1 *
    k (triJoin.symm (triJoin (p.2,p.1))).2,v (triFlip p)⟫_ℂ = _
  simp only [ContinuousLinearEquiv.symm_apply_apply,RCLike.inner_apply,Complex.star_def,
    mul_comm]

theorem putOrb_contract (f : Orb) (u : TriH) :
    ∃ k : H1, HeSpatial.val k = (putOrb f).adjoint (v3 u) ∧
      ∀ i a, grad k i a = (putOrb f).adjoint (triGrad i.succ a u) := by
  obtain ⟨k,hk,hd⟩ := contract_tri_pair u f
  have aux (l : PairL) (v : TriL)
      (he : ∀ᵐ p, l p = ∫ x, star (f x) * v (triJoin (x,p))) :
      l = (putOrb f).adjoint v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,putOrb_pairing,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with p hp
    simp only [hp,RCLike.inner_apply,Complex.star_def,mul_comm]
  exact ⟨k,aux _ _ hk,fun i a => aux _ _ (hd (i,a))⟩

def flip3 (i : Fin 3) := Equiv.swap (0:Fin 3) i

def turn (i : Fin 3) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
  (permuteConfiguration_preserving (flip3 i))

theorem turn_ae (i : Fin 3) (v : TriL) : ∀ᵐ x, turn i v x = v (x ∘ flip3 i) := by
  have h := Lp.coeFn_compMeasurePreserving v (permuteConfiguration_preserving (flip3 i))
  simp only [Function.comp_def,permuteConfiguration_apply] at h
  exact h

theorem turn_sq (i : Fin 3) (v : TriL) : turn i (turn i v) = v := by
  apply Lp.ext
  filter_upwards [turn_ae i (turn i v),
    (permuteConfiguration_preserving (flip3 i)).quasiMeasurePreserving.ae
      (turn_ae i v)] with x hx hy
  rw [permuteConfiguration_apply] at hy
  rw [hx,hy]
  exact congrArg (fun y => v y) (by funext k; simp [flip3])

theorem turn_zero (v : TriL) : turn 0 v = v := by
  apply Lp.ext
  filter_upwards [turn_ae 0 v] with x hx
  simpa [flip3] using hx

theorem turn_inner (i : Fin 3) (v w : TriL) : ⟪turn i v,w⟫_ℂ = ⟪v,turn i w⟫_ℂ := by
  rw [← (turn i).inner_map_map v (turn i w),turn_sq]

theorem turn_val (i : Fin 3) (u : TriH) : v3 (triPerm (flip3 i) u) = turn i (v3 u) := rfl

theorem turn_grad (i j a : Fin 3) (u : TriH) :
    triGrad j a (triPerm (flip3 i) u) = turn i (triGrad ((flip3 i).symm j) a u) := rfl

theorem turn_tri_sq (i : Fin 3) (u : TriH) :
    triPerm (flip3 i) (triPerm (flip3 i) u) = u :=
  v3_injective (turn_sq i (v3 u))

def projL (e : Orb) (i : Fin 3) : TriL →L[ℂ] TriL :=
  (turn i).toContinuousLinearMap.comp ((putOrb e).comp
    ((putOrb e).adjoint.comp (turn i).toContinuousLinearMap))

theorem projL_apply (e : Orb) (i : Fin 3) (v : TriL) :
    projL e i v = turn i (putOrb e ((putOrb e).adjoint (turn i v))) := rfl

theorem projL_zero (e : Orb) (v : TriL) :
    projL e 0 v = putOrb e ((putOrb e).adjoint v) := by
  rw [projL_apply,turn_zero,turn_zero]

theorem projL_inner (e : Orb) (i : Fin 3) (v w : TriL) :
    ⟪projL e i v,w⟫_ℂ = ⟪v,projL e i w⟫_ℂ := by
  rw [projL_apply,projL_apply,turn_inner,← turn_inner i v,
    ← (putOrb e).adjoint_inner_right,← (putOrb e).adjoint_inner_left]

theorem projL_idem {e : Orb} (he : ‖e‖ ^ 2 = 1) (i : Fin 3) (v : TriL) :
    projL e i (projL e i v) = projL e i v := by
  rw [projL_apply,projL_apply,turn_sq,putOrb_adj,he_inner_one he,one_smul]

theorem projL_regular (Z : ℕ) (i : Fin 3) (u : TriH) :
    ∃ w : TriH, v3 w = projL (hyd1s Z) i (v3 u) := by
  by_cases hz : 0 < (Z : ℝ)
  · obtain ⟨k,hk,_⟩ := putOrb_contract (hyd1s Z) (triPerm (flip3 i) u)
    refine ⟨triPerm (flip3 i) (directH k (OrbGround.state hz)),?_⟩
    rw [turn_val,directH_val,OrbGround.state_val,← putOrb_eq,hk,turn_val,projL_apply]
  refine ⟨0,?_⟩
  rw [v3_zero,hyd1s,dite_eq_right hz,projL_apply,putOrb_eq,map_zero,map_zero]

def P₃ (Z : ℕ) (i : Fin 3) : TriH →ₗ[ℂ] TriH where
  toFun v := Classical.choose (projL_regular Z i v)
  map_add' v w := by
    apply v3_injective
    rw [Classical.choose_spec (projL_regular Z i (v+w)),v3_add,v3_add,
      Classical.choose_spec (projL_regular Z i v),Classical.choose_spec (projL_regular Z i w),
      map_add]
  map_smul' c v := by
    apply v3_injective
    rw [Classical.choose_spec (projL_regular Z i (c • v)),v3_smul,v3_smul,
      Classical.choose_spec (projL_regular Z i v),map_smul]
    rfl

def Q₃ (Z : ℕ) (i : Fin 3) : TriH →ₗ[ℂ] TriH := LinearMap.id - P₃ Z i

theorem P₃_val (Z : ℕ) (i : Fin 3) (u : TriH) :
    v3 (P₃ Z i u) = projL (hyd1s Z) i (v3 u) :=
  Classical.choose_spec (projL_regular Z i u)

theorem Q₃_apply (Z : ℕ) (i : Fin 3) (u : TriH) : Q₃ Z i u = u - P₃ Z i u := rfl

theorem P₃_inner (Z : ℕ) (i : Fin 3) (u v : TriH) :
    ⟪v3 (P₃ Z i u),v3 v⟫_ℂ = ⟪v3 u,v3 (P₃ Z i v)⟫_ℂ := by
  rw [P₃_val,P₃_val,projL_inner]

theorem P₃_idem (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u : TriH) :
    P₃ Z i (P₃ Z i u) = P₃ Z i u := by
  apply v3_injective
  rw [P₃_val,P₃_val,projL_idem (hyd1s_norm_sq (by exact_mod_cast hZ))]

theorem tri_project (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u : TriH) :
    P₃ Z i (P₃ Z i u) = P₃ Z i u ∧ u = P₃ Z i u + Q₃ Z i u ∧
    ⟪v3 (P₃ Z i u),v3 (Q₃ Z i u)⟫_ℂ = 0 := by
  refine ⟨P₃_idem Z hZ i u,(add_sub_cancel _ _).symm,?_⟩
  rw [P₃_inner,Q₃_apply,map_sub,P₃_idem Z hZ,sub_self,v3_zero,inner_zero_right]


def pairKet (g h : Orb) : PairL :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_finTwoArrow Space) (tensor g h)

theorem pairKet_ae (g h : Orb) : ∀ᵐ p : X, pairKet g h p = g (p 0) * h (p 1) := by
  have hm := volume_preserving_finTwoArrow Space
  exact (Lp.coeFn_compMeasurePreserving (tensor g h) hm).trans
    (hm.quasiMeasurePreserving.ae (tensor_ae g h))

theorem pairKet_inner (f g h k : Orb) :
    ⟪pairKet f g,pairKet h k⟫_ℂ = ⟪f,h⟫_ℂ * ⟪g,k⟫_ℂ :=
  ((Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_finTwoArrow Space)).inner_map_map
    (tensor f g) (tensor h k)).trans (tensor_inner _ _ _ _)

theorem hyd1sPair_eq (Z : ℝ) : hyd1sPair Z = pairKet (hyd1s Z) (hyd1s Z) :=
  Lp.ext ((hyd1sPair_ae Z).trans (EventuallyEq.symm (pairKet_ae _ _)))

def triKet (f g h : Orb) := putOrb f (pairKet g h)

theorem triKet_ae (f g h : Orb) :
    ∀ᵐ x : Configuration 3, triKet f g h x = f (x 0) * (g (x 1) * h (x 2)) := by
  have ha : ∀ᵐ p : Space × X, pairKet g h p.2 = g (p.2 0) * h (p.2 1) :=
    Measure.quasiMeasurePreserving_snd.ae (pairKet_ae g h)
  rw [triKet,putOrb_eq]
  filter_upwards [directL_ae (pairKet g h) f,triSplit_mp.quasiMeasurePreserving.ae ha] with x hx hy
  rw [hx,triProduct,hy,triSplit_eq]
  rfl

theorem turn_one_ket (f g h : Orb) : turn 1 (triKet f g h) = triKet g f h := by
  apply Lp.ext
  filter_upwards [turn_ae 1 (triKet f g h),triKet_ae g f h,
    (permuteConfiguration_preserving (flip3 1)).quasiMeasurePreserving.ae (triKet_ae f g h)]
    with x hx hy hz
  rw [permuteConfiguration_apply] at hz
  rw [hx,hy,hz]
  simp only [Function.comp_apply,show flip3 1 0 = 1 by decide,show flip3 1 1 = 0 by decide,
    show flip3 1 2 = 2 by decide,mul_left_comm]

theorem turn_two_ket (f g h : Orb) : turn 2 (triKet f g h) = triKet h g f := by
  apply Lp.ext
  filter_upwards [turn_ae 2 (triKet f g h),triKet_ae h g f,
    (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae (triKet_ae f g h)]
    with x hx hy hz
  rw [permuteConfiguration_apply] at hz
  rw [hx,hy,hz]
  simp only [Function.comp_apply,show flip3 2 0 = 2 by decide,show flip3 2 1 = 1 by decide,
    show flip3 2 2 = 0 by decide]
  ring

theorem triKet_ext {v w : TriL} (h : ∀ f g k, ⟪triKet f g k,v⟫_ℂ = ⟪triKet f g k,w⟫_ℂ) :
    v = w := by
  let A := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ triJoin_mp
  let B := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ pairJoin_mp
  have ha (f : Orb) (l : PairL) : A (putOrb f l) = tensor f l := by
    apply Lp.ext
    rw [putOrb_eq]
    filter_upwards [Lp.coeFn_compMeasurePreserving (directL l f) triJoin_mp,
      triJoin_mp.quasiMeasurePreserving.ae (directL_ae l f),tensor_ae f l] with p hp hq hr
    exact hp.trans ((hq.trans (by simp [triProduct])).trans hr.symm)
  have hb (g k : Orb) : B (pairKet g k) = tensor g k := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (pairKet g k) pairJoin_mp,
      pairJoin_mp.quasiMeasurePreserving.ae (pairKet_ae g k),tensor_ae g k] with p hp hq hr
    exact hp.trans (hq.trans hr.symm)
  apply sub_eq_zero.mp
  apply A.injective
  rw [map_zero]
  apply eq_zero_of_tensor_orthogonal
  intro f l
  rw [← ha,A.inner_map_map,← ContinuousLinearMap.adjoint_inner_right]
  suffices hh : (putOrb f).adjoint (v-w) = 0 by rw [hh,inner_zero_right]
  apply B.injective
  rw [map_zero]
  apply eq_zero_of_tensor_orthogonal
  intro g k
  rw [← hb,B.inner_map_map,ContinuousLinearMap.adjoint_inner_right,inner_sub_right]
  exact sub_eq_zero.mpr (h f g k)

theorem projL_ket_zero (e f g h : Orb) :
    projL e 0 (triKet f g h) = ⟪e,f⟫_ℂ • triKet e g h := by
  rw [projL_zero,triKet,putOrb_adj,map_smul]
  rfl

theorem projL_ket_one (e f g h : Orb) :
    projL e 1 (triKet f g h) = ⟪e,g⟫_ℂ • triKet f e h := by
  rw [projL_apply,turn_one_ket,← projL_zero,projL_ket_zero,map_smul,turn_one_ket]

theorem projL_ket_two (e f g h : Orb) :
    projL e 2 (triKet f g h) = ⟪e,h⟫_ℂ • triKet f g e := by
  rw [projL_apply,turn_two_ket,← projL_zero,projL_ket_zero,map_smul,turn_two_ket]

theorem projL_comm (e : Orb) (i j : Fin 3) (v : TriL) :
    projL e i (projL e j v) = projL e j (projL e i v) := by
  apply triKet_ext
  intro f g h
  simp only [← projL_inner]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,projL_ket_zero,projL_ket_one,
      projL_ket_two,map_smul,smul_smul,mul_comm]

theorem P₃_comm (Z : ℕ) (i j : Fin 3) (u : TriH) :
    P₃ Z i (P₃ Z j u) = P₃ Z j (P₃ Z i u) := by
  apply v3_injective
  simp only [P₃_val,projL_comm (hyd1s Z) i j]

end
end AtomicIonization.Unconditional
