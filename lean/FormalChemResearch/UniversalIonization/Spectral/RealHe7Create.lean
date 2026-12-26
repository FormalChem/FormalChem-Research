module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Kernel
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriForm

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open HeSpatial
open OAI.Coulomb (tensorPair_memLp integrable_star_mul norm_toLp_sq_complex inner_toLp_complex)

def waveL (φ : Wave) : PairL := by
  classical
  exact if h : MemLp (amp φ) 2 then h.toLp _ else 0

theorem waveL_ae {φ : Wave} (h : MemLp (waveFn φ) 2) :
    (waveL φ : X → ℂ) =ᵐ[volume] amp φ := by
  have hm : MemLp (amp φ) 2 := h.comp_measurePreserving (volume_preserving_finTwoArrow Space)
  rw [waveL, dite_eq_left hm]
  exact hm.coeFn_toLp

theorem waveL_rep {u : H1} {φ : Wave} (h : Represents u φ) :
    waveL φ = HeSpatial.val u := Lp.ext ((waveL_ae (rep_mem h)).trans h.symm)

theorem waveL_mass {φ : Wave} (h : MemLp (waveFn φ) 2) :
    ‖waveL φ‖ ^ 2 = waveMass φ := by
  rw [lp_norm_sq]
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => ‖waveFn φ p‖ ^ 2))
  exact integral_congr_ae ((waveL_ae h).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

def triProduct (k : PairL) (f : Orb) (x : Configuration 3) : ℂ :=
  f (triJoin.symm x).1 * k (triJoin.symm x).2

theorem triProduct_mem (k : PairL) (f : Orb) : MemLp (triProduct k f) 2 :=
  (tensorPair_memLp (Lp.memLp f) (Lp.memLp k)).comp_measurePreserving triSplit_mp

theorem triProduct_inner (k : PairL) (f g : Orb) :
    (∫ x, star (triProduct k f x) * triProduct k g x) =
      ⟪f,g⟫_ℂ * ⟪k,k⟫_ℂ := by
  rw [← triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding,
    orb_inner, L2.inner_def, ← integral_prod_mul (fun x => star (f x)*g x)
      (fun p => ⟪k p,k p⟫_ℂ)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [triProduct, ContinuousLinearEquiv.symm_apply_apply, RCLike.inner_apply,
    Complex.star_def,map_mul]
  ring

def directL (k : PairL) : Orb →L[ℂ] TriL := by
  let T (f : Orb) := (triProduct_mem k f).toLp _
  let A : Orb →ₗ[ℂ] TriL :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        have ha : ∀ᵐ p : Space × X, (f+g) p.1 = f p.1 + g p.1 :=
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f g)
        filter_upwards [(triProduct_mem k (f+g)).coeFn_toLp, (triProduct_mem k f).coeFn_toLp,
          (triProduct_mem k g).coeFn_toLp, Lp.coeFn_add (T f) (T g),
          triSplit_mp.quasiMeasurePreserving.ae ha] with x hx hf hg hj ha'
        refine hx.trans (Eq.trans ?_ hj.symm)
        change T f x = _ at hf
        change T g x = _ at hg
        simp only [Pi.add_apply,hf,hg,triProduct,ha',add_mul]
      map_smul' := by
        intro c f
        apply Lp.ext
        have ha : ∀ᵐ p : Space × X, (c • f) p.1 = c * f p.1 :=
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)
        filter_upwards [(triProduct_mem k (c • f)).coeFn_toLp, (triProduct_mem k f).coeFn_toLp,
          Lp.coeFn_smul c (T f),triSplit_mp.quasiMeasurePreserving.ae ha] with x hx hf hs ha'
        refine hx.trans (Eq.trans ?_ hs.symm)
        change T f x = _ at hf
        simp only [Pi.smul_apply,smul_eq_mul,hf,triProduct,ha',mul_assoc] }
  refine A.mkContinuous ‖k‖ fun f => le_of_sq_le_sq ?_ (by positivity)
  change ‖(triProduct_mem k f).toLp _‖ ^ 2 ≤ _
  rw [norm_toLp_sq_complex,← triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding]
  simp only [triProduct,ContinuousLinearEquiv.symm_apply_apply,norm_mul,mul_pow]
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x => ‖f x‖^2) (fun p => ‖k p‖^2),
    ← lp_norm_sq,← lp_norm_sq,mul_comm]

theorem directL_ae (k : PairL) (f : Orb) : (directL k f : Configuration 3 → ℂ) =ᵐ[volume]
    triProduct k f := (triProduct_mem k f).coeFn_toLp

def Lχ (φ : Wave) := directL (waveL φ)

theorem Lχ_inner (φ : Wave) (f g : Orb) :
    ⟪Lχ φ f,Lχ φ g⟫_ℂ = ⟪f,g⟫_ℂ * ⟪waveL φ,waveL φ⟫_ℂ :=
  (inner_toLp_complex (triProduct_mem (waveL φ) f) (triProduct_mem (waveL φ) g)).trans
    (triProduct_inner (waveL φ) f g)

def swapTri := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
  (permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1))

theorem swapTri_ae (v : TriL) : ∀ᵐ x, swapTri v x = v (x ∘ Equiv.swap 0 1) := by
  have h := Lp.coeFn_compMeasurePreserving v
    (permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1))
  simp only [Function.comp_def,permuteConfiguration_apply] at h
  exact h

theorem swapTri_sq (v : TriL) : swapTri (swapTri v) = v := by
  apply Lp.ext
  filter_upwards [swapTri_ae (swapTri v),
    (permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1)).quasiMeasurePreserving.ae
      (swapTri_ae v)] with x hx hy
  rw [permuteConfiguration_apply] at hy
  rw [hx,hy]
  exact congrArg (fun y => v y) (by funext i; simp)

def Jχ (φ : Wave) : Orb →L[ℂ] TriL :=
  HeSpatial.c • (Lχ φ - swapTri.toContinuousLinearMap.comp (Lχ φ))

theorem Jχ_apply (φ : Wave) (f : Orb) :
    Jχ φ f = HeSpatial.c • (Lχ φ f - swapTri (Lχ φ f)) := rfl

def createL (u : H1) := Jχ (coreWave u)
def takeCore (u : H1) : TriL →L[ℂ] Orb := (createL u).adjoint

def xyz : (P × Space) ≃ᵐ Configuration 3 :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl Space).prodCongr
    pairJoin.toHomeomorph.toMeasurableEquiv).trans triJoin.toHomeomorph.toMeasurableEquiv)

theorem xyz_mp : MeasurePreserving xyz :=
  (triJoin_mp.comp ((MeasurePreserving.id _).prod pairJoin_mp)).comp volume_preserving_prodAssoc

theorem Lχ_ae {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    ∀ᵐ x, Lχ φ f x = f (x 0) * φ (x 1) (x 2) := by
  have ha : ∀ᵐ p : Space × X, waveL φ p.2 = amp φ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (waveL_ae hφ)
  filter_upwards [directL_ae (waveL φ) f,triSplit_mp.quasiMeasurePreserving.ae ha] with x hx hy
  refine hx.trans ?_
  rw [triProduct,hy,triSplit_eq]
  rfl

theorem swap_Lχ_ae {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    ∀ᵐ x, swapTri (Lχ φ f) x = f (x 1) * φ (x 0) (x 2) := by
  filter_upwards [swapTri_ae (Lχ φ f),
    (permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1)).quasiMeasurePreserving.ae
      (Lχ_ae hφ f)] with x hx hy
  rw [permuteConfiguration_apply] at hy
  rw [hx,hy]
  simp [show Equiv.swap (0:Fin 3) 1 2 = 2 by decide]

theorem Jχ_ae {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    ∀ᵐ x, Jχ φ f x = (f (x 0) * φ (x 1) (x 2) - f (x 1) * φ (x 0) (x 2)) / Real.sqrt 2 := by
  rw [Jχ_apply]
  filter_upwards [Lχ_ae hφ f,swap_Lχ_ae hφ f,Lp.coeFn_sub (Lχ φ f) (swapTri (Lχ φ f)),
    Lp.coeFn_smul HeSpatial.c (Lχ φ f - swapTri (Lχ φ f))] with x h1 h2 h3 h4
  rw [h4,Pi.smul_apply,h3,Pi.sub_apply,h1,h2,smul_eq_mul,HeSpatial.c]
  ring

private theorem xyz_eval (p : P × Space) : xyz p 0 = p.1.1 ∧ xyz p 1 = p.1.2 ∧ xyz p 2 = p.2 :=
  ⟨triJoin_zero p.1.1 (pairJoin (p.1.2,p.2)),triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 0,
    triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 1⟩

theorem Lχ_cross {φ : Wave} (hm : MemLp (waveFn φ) 2) (f g : Orb) :
    ⟪Lχ φ f,swapTri (Lχ φ g)⟫_ℂ = ⟪Rφ φ f,Rφ φ g⟫_ℂ := by
  let F (p : P × Space) := (φ p.1.1 p.2 * star (f p.1.1)) * (star (φ p.1.2 p.2) * g p.1.2)
  have he : (fun p => star (Lχ φ f (xyz p)) * swapTri (Lχ φ g) (xyz p)) =ᵐ[volume] F := by
    filter_upwards [xyz_mp.quasiMeasurePreserving.ae (Lχ_ae hm f),
      xyz_mp.quasiMeasurePreserving.ae (swap_Lχ_ae hm g)] with p hp hq
    obtain ⟨h0,h1,h2⟩ := xyz_eval p
    unfold F
    rw [hp,hq,h0,h1,h2,star_mul']
    ring
  have hi := (xyz_mp.integrable_comp_of_integrable
    (integrable_star_mul (Lp.memLp (Lχ φ f)) (Lp.memLp (swapTri (Lχ φ g))))).congr he
  rw [L2.inner_def,← xyz_mp.integral_comp',orb_inner]
  simp only [RCLike.inner_apply,← Complex.star_def,mul_comm (swapTri _ _)]
  rw [integral_congr_ae he,Measure.volume_eq_prod,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [Rφ_ae hm f,Rφ_ae hm g] with z hf hg
  rw [hf,hg,Measure.volume_eq_prod,integral_prod_mul
    (fun x => φ x z * star (f x)) (fun y => star (φ y z) * g y)]
  simp only [kernelFn,Complex.star_def,← integral_conj,map_mul,starRingEnd_self_apply]

theorem Jχ_inner {φ : Wave} (hm : MemLp (waveFn φ) 2) (f g : Orb) :
    ⟪Jχ φ f,Jχ φ g⟫_ℂ =
      ⟪f,g⟫_ℂ * ⟪waveL φ,waveL φ⟫_ℂ - ⟪Rφ φ f,Rφ φ g⟫_ℂ := by
  have hs : ⟪swapTri (Lχ φ f),Lχ φ g⟫_ℂ = ⟪Lχ φ f,swapTri (Lχ φ g)⟫_ℂ := by
    rw [← swapTri.inner_map_map (Lχ φ f) (swapTri (Lχ φ g)), swapTri_sq]
  rw [Jχ_apply,Jχ_apply,inner_smul_left,inner_smul_right,← mul_assoc,HeSpatial.c_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,swapTri.inner_map_map,hs,
    Lχ_cross hm,Lχ_inner]
  ring

theorem Jχ_norm {φ : Wave} (hm : MemLp (waveFn φ) 2) (f : Orb) :
    ‖Jχ φ f‖^2 = ‖f‖^2 * waveMass φ - ‖Rφ φ f‖^2 := by
  rw [← waveL_mass hm,norm_sq_eq_re_inner (𝕜 := ℂ),Jχ_inner hm]
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub]
  rfl

theorem createL_rep {φ : Wave} {u : H1} (hr : Represents u φ) : createL u = Jχ φ := by
  unfold createL Jχ Lχ
  rw [waveL_rep hr,waveL_rep (coreWave_rep u)]

theorem create_gram (Z : ℕ) (φ : Wave) (u : H1) (h : CoreBound Z u φ) (f : Orb) :
    takeCore u (createL u f) = f - γ φ f := by
  apply ext_inner_left ℂ
  intro g
  rw [takeCore,ContinuousLinearMap.adjoint_inner_right,createL_rep h.2.2.2,
    Jχ_inner (rep_mem h.2.2.2),waveL_rep h.2.2.2,he_inner_one h.1,mul_one,inner_sub_right,γ_inner]

def prodDeriv (u : H1) (f : OrbH) (k : Fin 3 × Fin 3) : Configuration 3 → ℂ :=
  Fin.cases (triProduct (HeSpatial.val u) (f.val (some k.2)))
    (fun i => triProduct (grad u i k.2) (v1 f)) k.1

theorem prodDeriv_mem (u : H1) (f : OrbH) (k : Fin 3 × Fin 3) :
    MemLp (prodDeriv u f k) 2 := by
  obtain ⟨i,a⟩ := k
  refine Fin.cases ?_ (fun j => ?_) i
  · exact triProduct_mem _ _
  · exact triProduct_mem _ _

theorem prodDeriv_weak (u : H1) (f : OrbH) (k : Fin 3 × Fin 3) :
    IsWeakDerivative (sectorDirections 3 k) (triProduct (HeSpatial.val u) (v1 f))
      (prodDeriv u f k) := by
  obtain ⟨i,a⟩ := k
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := ((mem_weakGraph _ _).mp f.property a).tensor_left (Lp.memLp _) (Lp.memLp _)
      (Lp.memLp (HeSpatial.val u))
    exact h.pullback triJoin.symm triSplit_mp (w := direction 0 a)
      (by rw [← triJoin_left,triJoin.symm_apply_apply])
  · have h := ((mem_weakGraph _ _).mp u.property (j,a)).tensor_right (Lp.memLp _) (Lp.memLp _)
      (Lp.memLp (v1 f))
    exact h.pullback triJoin.symm triSplit_mp (w := direction j.succ a)
      (by rw [← triJoin_right,triJoin.symm_apply_apply])

def directH (u : H1) (f : OrbH) : TriH :=
  graphOf (sectorDirections 3) (triProduct_mem (HeSpatial.val u) (v1 f))
    (prodDeriv_mem u f) (prodDeriv_weak u f)

theorem directH_val (u : H1) (f : OrbH) : v3 (directH u f) = directL (HeSpatial.val u) (v1 f) := rfl

theorem directH_grad_zero (u : H1) (f : OrbH) (a : Fin 3) :
    triGrad 0 a (directH u f) = directL (HeSpatial.val u) (f.val (some a)) := rfl

theorem directH_grad_succ (u : H1) (f : OrbH) (i : Fin 2) (a : Fin 3) :
    triGrad i.succ a (directH u f) = directL (grad u i a) (v1 f) := rfl

def addUp (u : H1) (f : OrbH) : TriH :=
  HeSpatial.c • (directH u f - triPerm (Equiv.swap 0 1) (directH u f))

theorem addUp_val (u : H1) (f : OrbH) : v3 (addUp u f) = createL u (v1 f) := by
  rw [createL,Jχ_apply,Lχ,waveL_rep (coreWave_rep u)]
  rfl

theorem addUp_alt (u : H1) (f : OrbH) : alt (addUp u f) := by
  have h : swapTri (v3 (addUp u f)) = -v3 (addUp u f) := by
    rw [addUp_val,createL,Jχ_apply,map_smul,map_sub,swapTri_sq,← neg_sub,smul_neg]
  filter_upwards [swapTri_ae (v3 (addUp u f)),Lp.coeFn_neg (v3 (addUp u f))] with x hx hy
  rw [h] at hx
  exact hx.symm.trans hy

def remOrth (Z : ℕ) (u : H1) (η : TriH) : Prop :=
  alt η ∧ Q₀Z Z (takeCore u (v3 η)) = 0

theorem directL_pairing (k : PairL) (v : TriL) (f : Orb) :
    ⟪directL k f,v⟫_ℂ = ∫ x, star (f x) * (∫ p, star (k p) * v (triJoin (x,p))) := by
  have hv := (Lp.memLp v).comp_measurePreserving triJoin_mp
  have hpair := OAI.Coulomb.integral_tensorPair (Lp.memLp f) (Lp.memLp k) hv
  simp only [OAI.Coulomb.fiberContract, Function.comp_apply] at hpair
  rw [← hpair]
  rw [L2.inner_def,← triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (directL_ae k f)] with p hp
  rw [hp,triProduct,triJoin.symm_apply_apply]
  simp only [RCLike.inner_apply,Complex.star_def,mul_comm]

theorem directL_adjoint_weak (k : PairL) (v : TriH) :
    ∃ g : OrbH, v1 g = (directL k).adjoint (v3 v) := by
  obtain ⟨g,hg,_⟩ := contract_tri v k
  refine ⟨g,?_⟩
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,directL_pairing,orb_inner]
  exact integral_congr_ae (hg.mono fun x hx => congrArg (star (f x) * ·) hx)

theorem takeCore_alt (u : H1) {v : TriH} (hv : alt v) :
    takeCore u (v3 v) = (Real.sqrt 2 : ℂ) • (directL (HeSpatial.val u)).adjoint (v3 v) := by
  have hs : swapTri (v3 v) = -v3 v := by
    apply Lp.ext
    filter_upwards [hv, swapTri_ae (v3 v), Lp.coeFn_neg (v3 v)] with x hx hy hz
    exact hy.trans (hx.trans hz.symm)
  have ht (w : TriL) : ⟪swapTri w,v3 v⟫_ℂ = -⟪w,v3 v⟫_ℂ := by
    have he := swapTri.inner_map_map w (swapTri (v3 v))
    rw [swapTri_sq,hs,inner_neg_right] at he
    exact he
  apply ext_inner_left ℂ
  intro f
  have he : Lχ (coreWave u) = directL (HeSpatial.val u) := by
    unfold Lχ
    rw [waveL_rep (coreWave_rep u)]
  simp only [takeCore,ContinuousLinearMap.adjoint_inner_right,createL,Jχ_apply,inner_smul_left,
    inner_sub_left,ht,he,inner_smul_right]
  have h : conj HeSpatial.c * 2 = Real.sqrt 2 := by
    rw [HeSpatial.c,map_div₀,map_one,Complex.conj_ofReal]
    have he : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
    exact he.symm
  simp only [← h]
  ring

theorem takeCore_weak (u : H1) {v : TriH} (hv : alt v) :
    ∃ f : OrbH, v1 f = takeCore u (v3 v) := by
  obtain ⟨f,hf⟩ := directL_adjoint_weak (HeSpatial.val u) v
  exact ⟨(Real.sqrt 2 : ℂ) • f, by rw [takeCore_alt u hv,← hf]; rfl⟩

end
end AtomicIonization.Unconditional
