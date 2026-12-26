module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Cross

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



open OAI.Coulomb (integrable_star_mul)

def pairAsWave (k : PairL) : Wave := fun x y => k ![x,y]

private theorem pairAsWave_mem (k : PairL) : MemLp (waveFn (pairAsWave k)) 2 :=
  (Lp.memLp k).comp_measurePreserving pairJoin_mp

private theorem pairAsWave_val (k : PairL) : waveL (pairAsWave k) = k := by
  apply Lp.ext
  filter_upwards [waveL_ae (pairAsWave_mem k)] with p hp
  exact hp.trans (congrArg (fun q => k q) (by funext i; fin_cases i <;> rfl :
    ![p 0,p 1] = p))

private theorem ket_exchange (k : PairL) (f l : Orb)
    (hl : ∀ᵐ y, l y = ∫ x, star (f x) * k ![x,y]) :
    ⟪directL k f,turn 1 (directL k f)⟫_ℂ = ((‖l‖^2 : ℝ):ℂ) := by
  have hm := pairAsWave_mem k
  have hh := Lχ_cross hm f f
  rw [Lχ,pairAsWave_val,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hh
  have ht : ‖Rφ (pairAsWave k) f‖^2 = ‖l‖^2 := by
    rw [lp_norm_sq,lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Rφ_ae hm f,hl] with y hy ht
    rw [hy,kernelFn_conj,Complex.norm_conj,ht]
    rfl
  rw [ht] at hh
  exact hh

private theorem conj_energy (Z : ℕ) (g r : OrbH)
    (hr : ∀ᵐ y, v1 r y = conj (v1 g y)) : h1Z Z g = h1Z Z r := by
  have hd (a : Fin 3) : IsWeakDerivative (spaceDirections a)
      (fun x => conj (v1 g x)) (fun x => conj (g.val (some a) x)) := by
    intro φ hφ hc
    have h := congrArg (conj : ℂ → ℂ) ((mem_weakGraph _ _).mp g.property a φ hφ hc)
    simp only [map_neg,← integral_conj,map_mul,Complex.conj_ofReal] at h
    exact h
  have hg : gradSq g = gradSq r := by
    apply Finset.sum_congr rfl
    intro i _
    have he : ∀ᵐ x, r.val (some i) x = conj (g.val (some i) x) :=
      (((mem_weakGraph _ _).mp r.property i).congr_ae hr (EventuallyEq.refl _ _)).unique
        (hd i) (Lp.memLp _) (Lp.memLp (g.val (some i))).star
    rw [lp_norm_sq,lp_norm_sq]
    exact integral_congr_ae (he.mono fun x hx => by simp only [hx,Complex.norm_conj])
  have hn : nuc1 (v1 g) = nuc1 (v1 r) :=
    integral_congr_ae (hr.mono fun x hx => by simp only [hx,Complex.norm_conj])
  rw [h1Z,h1Z,hg,hn]

theorem one3_exchange (Z : ℕ) {u : H1} {φ : Wave} (hr : Represents u φ)
    (f r : OrbH) (he : v1 r = Rφ φ (v1 f)) :
    one3 Z 2 (directH u f) (triPerm (flip3 1) (directH u f)) = (h1Z Z r : ℂ) := by
  obtain ⟨g,hg,hd⟩ := contract_block (d := sectorDirections 2) spaceDirections pairFlip
    pairFlip_mp (fun a => (1,a)) pairFlip_dir u (Lp.memLp (v1 f))
  have hconj : ∀ᵐ y, v1 r y = conj (v1 g y) := by
    rw [he,← Rφ_congr (rep_mem (coreWave_rep u)) (wave_rep_ae hr)]
    filter_upwards [Rφ_ae (rep_mem (coreWave_rep u)) (v1 f),hg] with y hy ht
    rw [hy,kernelFn_conj,show v1 g y = _ from ht]
    rfl
  have hno : ∀ᵐ y, orbRoot g y = ∫ x, star (v1 f x) * coreNuc 1 u ![x,y] := by
    have ha : ∀ᵐ y : Space, ∀ᵐ x : Space, coreNuc 1 u ![x,y] =
        HeSpatial.val u ![x,y] / (Real.sqrt ‖y‖ : ℂ) :=
      Measure.ae_ae_of_ae_prod (pairFlip_mp.quasiMeasurePreserving.ae (coreNuc_ae 1 u))
    filter_upwards [hg,ha,orbRoot_ae g] with y hy ht hq
    rw [hq,show v1 g y = _ from hy,← integral_div]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx,mul_div_assoc]
    rfl
  have hg' (a : Fin 3) :
      ⟪triGrad 2 a (directH u f),triGrad 2 a (triPerm (flip3 1) (directH u f))⟫_ℂ =
        ((‖g.val (some a)‖^2 : ℝ) : ℂ) := by
    rw [turn_grad,show (flip3 1).symm 2 = 2 by decide]
    exact ket_exchange (grad u 1 a) (v1 f) _ (hd a)
  have hn : ⟪triNuc 2 (directH u f),triNuc 2 (triPerm (flip3 1) (directH u f))⟫_ℂ =
      ((‖orbRoot g‖^2 : ℝ):ℂ) := by
    have ht : triNuc 2 (directH u f) = putOrb (v1 f) (coreNuc 1 u) :=
      tri_root_direct (triNuc (1:Fin 2).succ) (coreNuc 1) (nuc 1) (triNuc_tail 1)
        (coreNuc_ae 1) u f
    rw [turn_nuc,show (flip3 1).symm 2 = 2 by decide,ht,putOrb_eq]
    exact ket_exchange _ _ _ hno
  rw [← conj_energy Z g r hconj,h1Z,← orbRoot_sq]
  simp only [one3,hg',hn,gradSq,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_sum]

def flipYZ := Equiv.swap (1:Fin 3) 2
def swapYZ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
  (permuteConfiguration_preserving flipYZ)

theorem swapYZ_ae (v : TriL) : ∀ᵐ x, swapYZ v x = v (x ∘ flipYZ) := by
  have h := Lp.coeFn_compMeasurePreserving v (permuteConfiguration_preserving flipYZ)
  simp only [Function.comp_def,permuteConfiguration_apply] at h
  exact h

theorem swapYZ_direct (u : H1) (hs : exchange u = u) (g : Orb) :
    swapYZ (directL (HeSpatial.val u) g) = directL (HeSpatial.val u) g := by
  have he := exchange_val u
  rw [hs] at he
  have h' : ∀ᵐ p : Space × X, HeSpatial.val u p.2 = HeSpatial.val u (p.2 ∘ heSpinSwap) :=
    Measure.quasiMeasurePreserving_snd.ae he
  apply Lp.ext
  filter_upwards [swapYZ_ae (directL (HeSpatial.val u) g),directL_ae (HeSpatial.val u) g,
    (permuteConfiguration_preserving flipYZ).quasiMeasurePreserving.ae
      (directL_ae (HeSpatial.val u) g),triSplit_mp.quasiMeasurePreserving.ae h'] with x hx hy hz ht
  rw [permuteConfiguration_apply] at hz
  rw [hx,hz,hy,triProduct,triProduct,ht,triSplit_eq,triSplit_eq]
  have ha : (fun i : Fin 2 => (x ∘ flipYZ) i.succ) = (fun i : Fin 2 => x i.succ) ∘ heSpinSwap := by
    funext i; fin_cases i <;> rfl
  change g ((x ∘ flipYZ) 0) * HeSpatial.val u (fun i : Fin 2 => (x ∘ flipYZ) i.succ) = _
  rw [ha]
  rfl

theorem swapYZ_pair (v : TriH) :
    swapYZ (triPair 0 2 v) = triPair 0 1 (triPerm flipYZ v) := by
  apply Lp.ext
  filter_upwards [swapYZ_ae (triPair 0 2 v),triPair_ae 0 1 (triPerm flipYZ v),triPerm_ae flipYZ v,
    (permuteConfiguration_preserving flipYZ).quasiMeasurePreserving.ae (triPair_ae 0 2 v)]
    with x hx hy hz ht
  rw [permuteConfiguration_apply] at ht
  rw [hx,ht,hy,hz]
  rfl

theorem triPerm_YZ_direct (u : H1) (hs : exchange u = u) (f : OrbH) :
    triPerm flipYZ (directH u f) = directH u f := by
  apply v3_injective
  change swapYZ (v3 (directH u f)) = _
  rw [directH_val,swapYZ_direct _ hs]


theorem qZ_addUp (Z : ℕ) (u : H1) (f : OrbH) :
    qZ Z (addUp u f) = (q3Z Z (directH u f) (directH u f)).re -
      (q3Z Z (triPerm (flip3 1) (directH u f)) (directH u f)).re := by
  have hc : (Real.sqrt 2:ℂ) * conj HeSpatial.c = 1 := by
    rw [← c_twice]
    linear_combination 2 * HeSpatial.c_sq
  rw [qZ,q3Z_addUp Z (addUp_alt u f)]
  change ((Real.sqrt 2:ℂ) * q3Z Z (HeSpatial.c •
    (directH u f - triPerm (flip3 1) (directH u f))) (directH u f)).re = _
  rw [← triOperator_inner,inner_smul_left,inner_sub_left,triOperator_inner,
    triOperator_inner,← mul_assoc,hc,one_mul,Complex.sub_re]

theorem rep3_diag (i j : Fin 3) (v : TriH) : (rep3 i j v v).re = ‖triPair i j v‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) (triPair i j v)).symm

theorem rep3_addUp (u : H1) (f : OrbH) :
    ‖triPair 0 1 (addUp u f)‖^2 = ‖triPair 0 1 (directH u f)‖^2 -
      (rep3 0 1 (triPerm (flip3 1) (directH u f)) (directH u f)).re := by
  let v := directH u f
  have hc : ‖HeSpatial.c‖^2 = 1/2 := by
    rw [HeSpatial.c,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,div_pow,
      sq_abs,Real.sq_sqrt (by norm_num),one_pow]
  have he : ‖triPair 0 1 (triPerm (flip3 1) v)‖^2 = ‖triPair 0 1 v‖^2 := by
    rw [← rep3_diag,rep3_swap,rep3_diag]
  change ‖triPair 0 1 (HeSpatial.c • (v - triPerm (flip3 1) v))‖^2 =
    ‖triPair 0 1 v‖^2 - (rep3 0 1 (triPerm (flip3 1) v) v).re
  rw [map_smul,map_sub,norm_smul,mul_pow,hc,norm_sub_sq (𝕜 := ℂ),he,inner_re_symm,
    RCLike.re_to_complex,rep3]
  ring

theorem exchange_core_terms (Z : ℕ) {u : H1} {φ : Wave} (h : CoreBound Z u φ)
    (f r : OrbH) (hr : v1 r = Rφ φ (v1 f)) :
    let v := directH u f
    let w := triPerm (flip3 1) v
    (one3 Z 0 w v).re + (rep3 0 2 w v).re = E Z 2 * ‖v1 r‖^2 - h1Z Z r := by
  let v := directH u f
  let w := triPerm (flip3 1) v
  have he : one3 Z 1 w v = conj (one3 Z 0 w v) := by
    rw [one3_herm]
    have hh := one3_turn Z 1 0 w v
    rw [show triPerm (flip3 1) w = v from turn_tri_sq _ _,show (flip3 1).symm 0 = 1 by decide] at hh
    exact hh.symm
  have hw : rep3 1 2 w v = conj (rep3 0 2 w v) := by
    have hh := rep3_turn 1 0 2 w v
    rw [show triPerm (flip3 1) w = v from turn_tri_sq _ _,show (flip3 1).symm 0 = 1 by decide,
      show (flip3 1).symm 2 = 2 by decide] at hh
    rw [← hh,rep3,rep3,inner_conj_symm]
  have hz : one3 Z 2 w v = (h1Z Z r:ℂ) := by
    rw [← one3_herm,show one3 Z 2 v w = _ from one3_exchange Z h.2.2.2 f r hr,
      Complex.conj_ofReal]
  have hm : ⟪v3 w,v3 v⟫_ℂ = ((‖v1 r‖^2:ℝ):ℂ) := by
    have h0 : v3 v = Lχ φ (v1 f) := by rw [Lχ,waveL_rep h.2.2.2]; rfl
    change ⟪swapTri (v3 v),v3 v⟫_ℂ = _
    rw [← inner_conj_symm,h0,Lχ_cross (rep_mem h.2.2.2),← hr,inner_conj_symm,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]
  have hb : one3 Z 1 w v + one3 Z 2 w v + rep3 1 2 w v =
      (E Z 2:ℂ) * ⟪v3 w,v3 v⟫_ℂ := core_block Z h w f
  rw [he,hz,hw,hm,← Complex.ofReal_mul] at hb
  have ht := congrArg Complex.re hb
  simp only [Complex.add_re,Complex.conj_re,Complex.ofReal_re] at ht
  change (one3 Z 0 w v).re + (rep3 0 2 w v).re = _
  linarith only [ht]

theorem exchange_form (Z : ℕ) (_hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    (f r : OrbH) (hr : v1 r = Rφ φ (v1 f)) :
    qZ Z (addUp u f) = h1Z Z f + Vcost φ (v1 f) + h1Z Z r - E Z 2 * ‖v1 r‖^2 := by
  have hd : v1 f = (directL (HeSpatial.val u)).adjoint (v3 (directH u f)) := by
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right,directH_val,directL_inner,he_inner_one h.1,mul_one]
  have hw : ‖triPair 0 2 (directH u f)‖^2 = ‖triPair 0 1 (directH u f)‖^2 := by
    rw [← swapYZ.norm_map (triPair 0 2 (directH u f)),swapYZ_pair,triPerm_YZ_direct u h.2.1]
  have ht : Dcost φ (v1 f) = ‖triPair 0 1 (directH u f)‖^2 := by
    rw [triPair_sq,directH_val,Dcost,Lχ,waveL_rep h.2.2.2]
    rfl
  rw [qZ_addUp,q3Z_direct Z h,q3Z_direct Z h,one3_direct Z u f _ hd,hPairZ_self,
    Vcost_eq h.2.2.2,ht,rep3_addUp]
  simp only [Complex.add_re,Complex.ofReal_re,rep3_diag,hw]
  linarith only [exchange_core_terms Z h f r hr]


theorem qZ_add (Z : ℕ) (v w : TriH) :
    qZ Z (v+w) = qZ Z v + qZ Z w + 2 * (q3Z Z w v).re := by
  have he : q3Z Z (v+w) (v+w) =
      q3Z Z v v + conj (q3Z Z w v) + (q3Z Z w v + q3Z Z w w) := by
    rw [q3Z_herm]
    simp only [← triOperator_inner,map_add,inner_add_right,inner_add_left]
    ring
  rw [qZ,he,Complex.add_re,Complex.add_re,Complex.add_re,Complex.conj_re,qZ,qZ]
  ring

theorem core_form_split (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {η : TriH} {f r : OrbH} (hr : remOrth Z u η) (hf : perpZ Z (v1 f))
    (he : v1 r = Rφ φ (v1 f)) :
    qZ Z (addUp u f + η) = h1Z Z f + Vcost φ (v1 f) + h1Z Z r - E Z 2 * ‖v1 r‖^2 +
      qZ Z η + 2 * Real.sqrt 2 *
        (rep3 0 1 η (directH u f) + rep3 0 2 η (directH u f)).re := by
  rw [qZ_add,exchange_form Z hZ h f r he,tri_cross_pairs Z hZ h hr hf,
    Complex.re_ofReal_mul,mul_assoc]

theorem core_form_split_two {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    {η : TriH} {f r : OrbH} (hr : remOrth 2 u η) (hf : perpZ 2 (v1 f))
    (he : v1 r = Rφ φ (v1 f)) :
    qZ 2 (addUp u f + η) = h1Z 2 f + Vcost φ (v1 f) + h1Z 2 r - E 2 2 * ‖v1 r‖^2 +
      qZ 2 η + 2 * Real.sqrt 2 *
        (rep3 0 1 η (directH u f) + rep3 0 2 η (directH u f)).re := by
  simpa only [Nat.cast_ofNat] using core_form_split 2 (by decide) h (f := f) (r := r) hr
    (by simpa only [Nat.cast_ofNat] using hf) he

theorem core_form_split_three {φ : Wave} {u : H1} (h : CoreBound 3 u φ)
    {η : TriH} {f r : OrbH} (hr : remOrth 3 u η) (hf : perpZ 3 (v1 f))
    (he : v1 r = Rφ φ (v1 f)) :
    qZ 3 (addUp u f + η) = h1Z 3 f + Vcost φ (v1 f) + h1Z 3 r - E 3 2 * ‖v1 r‖^2 +
      qZ 3 η + 2 * Real.sqrt 2 *
        (rep3 0 1 η (directH u f) + rep3 0 2 η (directH u f)).re := by
  simpa only [Nat.cast_ofNat] using core_form_split 3 (by decide) h (f := f) (r := r) hr
    (by simpa only [Nat.cast_ofNat] using hf) he

end
end AtomicIonization.Unconditional
