module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Channels
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Decompose
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Remove

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



def coreFormZ (Z : ℕ) (u v : H1) : ℂ :=
  1/2 * (∑ i, ∑ a, ⟪grad u i a,grad v i a⟫_ℂ) -
    Z * (∑ i, pot (nuc i) u v) + pot sep u v

theorem coreFormZ_exchange (Z : ℕ) (u v : H1) :
    coreFormZ Z (exchange u) (exchange v) = coreFormZ Z u v := by
  have hn (i) := exchange_pot (nuc i) (nuc (heSpinSwap.symm i))
    (by intro x; simp [nuc]) u v
  have hp := exchange_pot sep sep
    (by intro x; simp [sep,heSpinSwap,norm_sub_rev]) u v
  simp only [coreFormZ,exchange_grad,hn,hp,Equiv.sum_comp heSpinSwap.symm (fun i =>
    ∑ a, ⟪grad u i a,grad v i a⟫_ℂ),Equiv.sum_comp heSpinSwap.symm (fun i => pot (nuc i) u v)]

theorem coreFormZ_smul (Z : ℕ) (z : ℂ) (u v : H1) :
    coreFormZ Z (z • u) (z • v) = conj z * z * coreFormZ Z u v := by
  have hg (i a) : grad (z • u) i a = z • grad u i a := rfl
  have hg' (i a) : grad (z • v) i a = z • grad v i a := rfl
  simp only [coreFormZ,pot_smul,hg,hg',inner_smul_left,inner_smul_right,← Finset.mul_sum]
  ring

private theorem graph_formZ (Z : ℕ) (F G : fermionGraph 2) :
    ⟪F,coulombFormOperator Z 2 G⟫_ℂ = ∑ s, coreFormZ Z (F.val s) (G.val s) := by
  have hn (s i) : ⟪graphNuclear s i F,graphNuclear s i G⟫_ℂ =
      pot (nuc i) (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphNuclear_ae s i F,graphNuclear_ae s i G] with x hf hg
    rw [hf,hg]
    rfl
  have hp (s) (h : (0 : Fin 2) ≠ 1) :
      ⟪graphPair s 0 1 h F,graphPair s 0 1 h G⟫_ℂ =
        pot sep (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphPair_ae s 0 1 h F,graphPair_ae s 0 1 h G] with x hf hg
    rw [hf,hg]
    rfl
  unfold coulombFormOperator coreFormZ
  simp only [add_apply,sub_apply,smul_apply,sum_apply,inner_add_right,inner_sub_right,
    inner_smul_right,inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    hn,Complex.ofReal_natCast,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.sum_univ_two,lt_self_iff_false,↓reduceDIte,
    show (0 : Fin 2) < 1 by decide,show ¬(1 : Fin 2) < 0 by decide,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,hp,
    zero_apply,inner_zero_right,add_zero,zero_add]

theorem CoreBound.weak_right {Z : ℕ} {u : H1} {φ : Wave} (h : CoreBound Z u φ) (k : H1) :
    coreFormZ Z k u = (E Z 2 : ℂ) * ⟪HeSpatial.val k,HeSpatial.val u⟫_ℂ := by
  have hz : coreFormZ Z 0 0 = 0 := by simpa using coreFormZ_smul Z 0 0 0
  have hh : ⟪lift k,coulombFormOperator Z 2 (lift u)⟫_ℂ = coreFormZ Z k u := by
    rw [graph_formZ,heSpin_sum]
    simp [-neg_smul,lift_slot,slot,coreFormZ_smul,hz,coreFormZ_exchange,c_sq]
    ring
  rw [← hh,h.2.2.1,lift_inner]

def coreNuc (i : Fin 2) : H1 →L[ℂ] PairL :=
  rootCoulombMap (sectorDirections 2) (ContinuousLinearMap.proj i) (fun a => (i,a))
    (by intro a; simp [sectorDirections,direction])

def corePair : H1 →L[ℂ] PairL :=
  rootCoulombMap (sectorDirections 2) (electronProjection 0 - electronProjection 1)
    (fun a => (0,a)) (by
      intro a
      change direction (N := 2) 0 a 0 - direction (N := 2) 0 a 1 = EuclideanSpace.single a 1
      simp [direction])

theorem coreNuc_ae (i : Fin 2) (u : H1) :
    ∀ᵐ p, coreNuc i u p = HeSpatial.val u p / (Real.sqrt (nuc i p) : ℂ) :=
  (rootCoulombFn_memLp (sectorDirections 2) (ContinuousLinearMap.proj i)
    (fun a => (i,a)) (by intro a; simp [sectorDirections,direction]) u).coeFn_toLp

theorem corePair_ae (u : H1) :
    ∀ᵐ p, corePair u p = HeSpatial.val u p / (Real.sqrt (sep p) : ℂ) :=
  (rootCoulombFn_memLp (sectorDirections 2) (electronProjection 0 - electronProjection 1)
    (fun a => (0,a)) (by
      intro a
      change direction (N := 2) 0 a 0 - direction (N := 2) 0 a 1 = EuclideanSpace.single a 1
      simp [direction]) u).coeFn_toLp

theorem tri_root_direct (A : TriH →L[ℂ] TriL) (K : H1 →L[ℂ] PairL) (w : X → ℝ)
    (ha : ∀ v, ∀ᵐ x, A v x = v3 v x / (Real.sqrt (w (triJoin.symm x).2) : ℂ))
    (hk : ∀ u, ∀ᵐ p, K u p = HeSpatial.val u p / (Real.sqrt (w p) : ℂ))
    (u : H1) (f : OrbH) :
    A (directH u f) = putOrb (v1 f) (K u) := by
  have h : ∀ᵐ p : Space × X, K u p.2 = HeSpatial.val u p.2 / (Real.sqrt (w p.2) : ℂ) :=
    Measure.quasiMeasurePreserving_snd.ae (hk u)
  rw [putOrb_eq]
  apply Lp.ext
  filter_upwards [ha (directH u f),directL_ae (HeSpatial.val u) (v1 f),directL_ae (K u) (v1 f),
    triSplit_mp.quasiMeasurePreserving.ae h] with x hx hy hz ht
  rw [hx,directH_val,hy,hz,triProduct,triProduct,ht,mul_div_assoc]

theorem tri_root_contract (A : TriH →L[ℂ] TriL) (K : H1 →L[ℂ] PairL) (w : X → ℝ)
    (ha : ∀ v, ∀ᵐ x, A v x = v3 v x / (Real.sqrt (w (triJoin.symm x).2) : ℂ))
    (hk : ∀ u, ∀ᵐ p, K u p = HeSpatial.val u p / (Real.sqrt (w p) : ℂ))
    (u : H1) (f : OrbH) (v : TriH) {k : H1}
    (hv : HeSpatial.val k = (putOrb (v1 f)).adjoint (v3 v)) :
    ⟪A v,A (directH u f)⟫_ℂ = pot w k u := by
  have he : (putOrb (v1 f)).adjoint (A v) = K k := by
    have hm : ∀ᵐ p : X, ∀ᵐ x : Space, A v (triJoin (x,p)) =
        v3 v (triJoin (x,p)) / (Real.sqrt (w p) : ℂ) := by
      apply Measure.ae_ae_of_ae_prod (p := fun y : X × Space => A v (triFlip y) =
        v3 v (triFlip y) / (Real.sqrt (w y.1) : ℂ))
      filter_upwards [triFlip_mp.quasiMeasurePreserving.ae (ha v)] with y hy
      rw [show triFlip y = triJoin (y.2,y.1) from rfl,triJoin.symm_apply_apply] at hy
      exact hy
    apply Lp.ext
    filter_upwards [putOrb_adj_ae (v1 f) (A v),hk k,putOrb_adj_ae (v1 f) (v3 v),hm]
      with p hp hq hr hs
    rw [hp,hq,hv,hr,← integral_div]
    exact integral_congr_ae (hs.mono fun x hx => by simp only [hx,mul_div_assoc])
  rw [tri_root_direct A K w ha hk,← (putOrb (v1 f)).adjoint_inner_left,he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk k,hk u] with p hp hq
  rw [hp,hq]


theorem triNuc_tail (i : Fin 2) (v : TriH) :
    ∀ᵐ x, triNuc i.succ v x = v3 v x / (Real.sqrt (nuc i (triJoin.symm x).2) : ℂ) := by
  filter_upwards [triNuc_ae i.succ v] with x hx
  rw [hx,triSplit_eq]
  rfl

theorem triPair_tail (v : TriH) :
    ∀ᵐ x, triPair 1 2 v x = v3 v x / (Real.sqrt (sep (triJoin.symm x).2) : ℂ) := by
  filter_upwards [triPair_ae 1 2 v] with x hx
  rw [hx,triSplit_eq]
  rfl

def rep3 (i j : Fin 3) (u v : TriH) := ⟪triPair i j u,triPair i j v⟫_ℂ

theorem core_block (Z : ℕ) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    (v : TriH) (f : OrbH) :
    one3 Z 1 v (directH u f) + one3 Z 2 v (directH u f) + rep3 1 2 v (directH u f) =
      (E Z 2:ℂ) * ⟪v3 v,v3 (directH u f)⟫_ℂ := by
  obtain ⟨k,hk,hd⟩ := putOrb_contract (v1 f) v
  have hn (i : Fin 2) := tri_root_contract (triNuc i.succ) (coreNuc i) (nuc i)
    (triNuc_tail i) (coreNuc_ae i) u f v hk
  have hp := tri_root_contract (triPair 1 2) corePair sep triPair_tail corePair_ae u f v hk
  have ho (i : Fin 2) :
      one3 Z i.succ v (directH u f) = (∑ a, ⟪grad k i a,grad u i a⟫_ℂ)/2 -
        Z * pot (nuc i) k u := by
    have he (a : Fin 3) : ⟪triGrad i.succ a v,triGrad i.succ a (directH u f)⟫_ℂ =
        ⟪grad k i a,grad u i a⟫_ℂ := by
      rw [directH_grad_succ,← putOrb_eq,hd,ContinuousLinearMap.adjoint_inner_left]
    simp only [one3,he,hn]
  have hm : ⟪v3 v,v3 (directH u f)⟫_ℂ = ⟪HeSpatial.val k,HeSpatial.val u⟫_ℂ := by
    rw [directH_val,← putOrb_eq,hk,ContinuousLinearMap.adjoint_inner_left]
  change one3 Z (0:Fin 2).succ v _ + one3 Z (1:Fin 2).succ v _ + _ = _
  rw [hm,← h.weak_right k,ho,ho,rep3,hp,coreFormZ,Fin.sum_univ_two,Fin.sum_univ_two]
  ring

theorem q3Z_expand (Z : ℕ) (v w : TriH) :
    q3Z Z v w = one3 Z 0 v w + one3 Z 1 v w + one3 Z 2 v w +
      rep3 0 1 v w + rep3 0 2 v w + rep3 1 2 v w - E Z 2 * ⟪v3 v,v3 w⟫_ℂ := by
  simp only [q3Z,one3,rep3,Fin.sum_univ_three,show (0:Fin 3)<1 by decide,
    show (0:Fin 3)<2 by decide,show (1:Fin 3)<2 by decide,lt_self_iff_false,
    show ¬(1:Fin 3)<0 by decide,show ¬(2:Fin 3)<0 by decide,show ¬(2:Fin 3)<1 by decide,
    ↓reduceIte]
  ring

theorem q3Z_direct (Z : ℕ) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    (v : TriH) (f : OrbH) :
    q3Z Z v (directH u f) = one3 Z 0 v (directH u f) +
      rep3 0 1 v (directH u f) + rep3 0 2 v (directH u f) := by
  rw [q3Z_expand]
  linear_combination core_block Z h v f

theorem rep3_turn (i j k : Fin 3) (v w : TriH) :
    rep3 j k (triPerm (flip3 i) v) (triPerm (flip3 i) w) =
      rep3 ((flip3 i).symm j) ((flip3 i).symm k) v w := by
  rw [rep3,turn_pair,turn_pair,LinearIsometry.inner_map_map]
  rfl

theorem triPair_rev (i j : Fin 3) (v : TriH) : triPair i j v = triPair j i v := by
  apply Lp.ext
  filter_upwards [triPair_ae i j v,triPair_ae j i v] with x hx hy
  rw [hx,hy,norm_sub_rev]

theorem rep3_swap (v w : TriH) :
    rep3 0 1 (triPerm (flip3 1) v) (triPerm (flip3 1) w) = rep3 0 1 v w := by
  rw [rep3_turn]
  change rep3 1 0 v w = _
  rw [rep3,triPair_rev 1 0,triPair_rev 1 0]
  rfl

theorem q3Z_herm (Z : ℕ) (v w : TriH) : conj (q3Z Z v w) = q3Z Z w v := by
  simp only [q3Z_expand,map_add,map_sub,map_mul,Complex.conj_ofReal,one3_herm,rep3,inner_conj_symm]

attribute [local irreducible] q3Z one3 rep3 triPerm turn E triOperator in
theorem q3Z_swap (Z : ℕ) (v w : TriH) :
    q3Z Z (triPerm (flip3 1) v) (triPerm (flip3 1) w) = q3Z Z v w := by
  simp only [q3Z_expand,rep3_swap,rep3_turn 1 0 2,rep3_turn 1 1 2,one3_turn,
    turn_val,LinearIsometry.inner_map_map]
  simp only [show (flip3 1).symm 0 = 1 by decide,show (flip3 1).symm 1 = 0 by decide,
    show (flip3 1).symm 2 = 2 by decide]
  ring

theorem c_twice : HeSpatial.c * 2 = (Real.sqrt 2:ℂ) := by
  have he : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [HeSpatial.c]
  field_simp
  exact he.symm

theorem q3Z_addUp (Z : ℕ) {v : TriH} (hv : alt v) (u : H1) (f : OrbH) :
    q3Z Z v (addUp u f) = (Real.sqrt 2:ℂ) * q3Z Z v (directH u f) := by
  have hα : triPerm (flip3 1) v = -v := v3_injective ((swapTri_alt_iff v).mp hv)
  have hs : q3Z Z v (triPerm (flip3 1) (directH u f)) = -q3Z Z v (directH u f) := by
    rw [← q3Z_swap Z v,turn_tri_sq,hα,← triOperator_inner,inner_neg_left,
      triOperator_inner]
  change q3Z Z v (HeSpatial.c • (directH u f - triPerm (flip3 1) (directH u f))) = _
  rw [← triOperator_inner,map_smul,map_sub,inner_smul_right,inner_sub_right,
    triOperator_inner,triOperator_inner,hs,← c_twice]
  ring

theorem remOrth.one3_zero {Z : ℕ} (hZ : 1 ≤ Z) {u : H1} {η : TriH}
    (hr : remOrth Z u η) {f : OrbH} (hf : perpZ Z (v1 f)) :
    one3 Z 0 η (directH u f) = 0 := by
  obtain ⟨g,hg,_⟩ := directL_contract (HeSpatial.val u) η
  have hh := hr.2
  rw [takeCore_alt u hr.1,← hg,map_smul] at hh
  have hq := (smul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [Q₀Z_apply,sub_eq_zero] at hq
  obtain ⟨e,he,hw⟩ := orb_1s_weak_nat Z hZ
  let z := ⟪hyd1s Z,v1 g⟫_ℂ
  have heq : g = z • e := weakGraphValue_injective spaceDirections
    (show v1 g = z • v1 e by rw [he]; exact hq)
  have ha : hPairZ Z g f = 0 := by
    have hs : hPairZ Z (z • e) f = conj z * hPairZ Z e f := by
      have hd i : (z • e).val (some i) = z • e.val (some i) := rfl
      simp only [hPairZ,hd,map_smul,inner_smul_left,← Finset.mul_sum]
      ring
    rw [heq,hs,hw,show ⟪hyd1s Z,v1 f⟫_ℂ = 0 from hf,mul_zero,mul_zero]
  have hb : conj (hPairZ Z g f) = hPairZ Z f g := by
    simp only [hPairZ,map_sub,map_div₀,map_ofNat,map_mul,map_sum,Complex.conj_ofReal,
      inner_conj_symm]
  rw [← one3_herm,one3_direct Z u f η hg,← hb,ha,map_zero,map_zero]

theorem tri_cross_pairs (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {η : TriH} {f : OrbH} (hr : remOrth Z u η) (hf : perpZ Z (v1 f)) :
    q3Z Z η (addUp u f) = (Real.sqrt 2 : ℂ) *
      (rep3 0 1 η (directH u f) + rep3 0 2 η (directH u f)) := by
  rw [q3Z_addUp Z hr.1,q3Z_direct Z h,hr.one3_zero hZ hf,zero_add]


theorem rep3_integrand (i j : Fin 3) (v w : TriH) :
    (fun x => ⟪triPair i j v x,triPair i j w x⟫_ℂ) =ᵐ[volume]
      fun x => star (v3 v x) * ((1 / ‖x i - x j‖ : ℝ) : ℂ) * v3 w x := by
  filter_upwards [triPair_ae i j v,triPair_ae i j w] with x hx hy
  simp only [hx,hy,RCLike.inner_apply,map_div₀,Complex.conj_ofReal,Complex.star_def,
    Complex.ofReal_div,Complex.ofReal_one,div_mul_div_comm,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (norm_nonneg _)]
  ring

theorem tri_cross (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {η : TriH} {f : OrbH} (hr : remOrth Z u η) (hf : perpZ Z (v1 f)) :
    q3Z Z η (addUp u f) = (Real.sqrt 2 : ℂ) * ∫ X : Configuration 3,
      star (v3 η X) * ((1 / ‖X 0-X 1‖ + 1 / ‖X 0-X 2‖ : ℝ) : ℂ) *
        v1 f (X 0) * φ (X 1) (X 2) := by
  have hh : v3 (directH u f) = Lχ φ (v1 f) := by rw [directH_val,Lχ,waveL_rep h.2.2.2]
  rw [tri_cross_pairs Z hZ h hr hf,rep3,rep3,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℂ) (triPair 0 1 η) (triPair 0 1 (directH u f)))
      (L2.integrable_inner (𝕜 := ℂ) (triPair 0 2 η) (triPair 0 2 (directH u f)))]
  apply congrArg (fun z : ℂ => (Real.sqrt 2 : ℂ) * z)
  apply integral_congr_ae
  filter_upwards [rep3_integrand 0 1 η (directH u f),rep3_integrand 0 2 η (directH u f),
    Lχ_ae (rep_mem h.2.2.2) (v1 f)] with x hx hy hz
  rw [hx,hy,hh,hz,Complex.ofReal_add]
  ring

end
end AtomicIonization.Unconditional
