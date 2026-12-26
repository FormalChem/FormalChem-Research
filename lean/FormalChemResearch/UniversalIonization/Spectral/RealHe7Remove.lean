module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriProject

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



open OAI.Coulomb (fiberContract_memLp)

theorem putOrb_adj_ae (f : Orb) (v : TriL) :
    ∀ᵐ p, (putOrb f).adjoint v p = ∫ x, star (f x) * v (triJoin (x,p)) := by
  have hm := fiberContract_memLp (Lp.memLp f) ((Lp.memLp v).comp_measurePreserving triFlip_mp)
  have he : hm.toLp _ = (putOrb f).adjoint v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,putOrb_pairing,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [hp,RCLike.inner_apply,mul_comm]
    rfl
  rw [← he]
  exact hm.coeFn_toLp

theorem directL_adj_ae (k : PairL) (v : TriL) :
    ∀ᵐ x, (directL k).adjoint v x = ∫ p, star (k p) * v (triJoin (x,p)) := by
  have hm := fiberContract_memLp (Lp.memLp k) ((Lp.memLp v).comp_measurePreserving triJoin_mp)
  have he : hm.toLp _ = (directL k).adjoint v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,directL_pairing,orb_inner]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (star (w x) * ·) hx)
  rw [← he]
  exact hm.coeFn_toLp

theorem projL_mult (e : Orb) (v w : TriL) (a : X → ℂ)
    (h : ∀ᵐ p : Space × X, w (triJoin p) = a p.2 * v (triJoin p)) :
    ∀ᵐ x, projL e 0 w x = a (triJoin.symm x).2 * projL e 0 v x := by
  have hf : ∀ᵐ p : X, ∀ᵐ x : Space, w (triJoin (x,p)) = a p * v (triJoin (x,p)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have hg : ∀ᵐ p, (putOrb e).adjoint w p = a p * (putOrb e).adjoint v p := by
    filter_upwards [hf,putOrb_adj_ae e v, putOrb_adj_ae e w] with p hp hv hw
    rw [hw,hv,← integral_const_mul]
    exact integral_congr_ae (hp.mono fun t ht => by simp only [ht,mul_left_comm])
  have hj : ∀ᵐ p : Space × X, (putOrb e).adjoint w p.2 = a p.2 * (putOrb e).adjoint v p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hg
  rw [projL_zero,projL_zero,putOrb_eq,putOrb_eq]
  filter_upwards [directL_ae ((putOrb e).adjoint w) e,directL_ae ((putOrb e).adjoint v) e,
    triSplit_mp.quasiMeasurePreserving.ae hj] with x hw hv hx
  rw [hw,hv,triProduct,triProduct,hx,mul_left_comm]

theorem triNuc_ae (i : Fin 3) (u : TriH) :
    ∀ᵐ x, triNuc i u x = v3 u x / (Real.sqrt ‖x i‖ : ℂ) :=
  (rootCoulombFn_memLp (sectorDirections 3) (ContinuousLinearMap.proj i)
    (fun a => (i,a)) (by intro a; simp [sectorDirections,direction]) u).coeFn_toLp

theorem triPair_ae (i j : Fin 3) (u : TriH) :
    ∀ᵐ x, triPair i j u x = v3 u x / (Real.sqrt ‖x i - x j‖ : ℂ) := by
  by_cases h : i = j
  · subst j
    simp only [triPair,sub_self,norm_zero,
      Real.sqrt_zero,Complex.ofReal_zero,div_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (Configuration 3))
  rw [triPair,dite_eq_right h]
  exact (rootCoulombFn_memLp (sectorDirections 3) (electronProjection i - electronProjection j)
    (fun a => (i,a)) (by
      intro a
      change direction i a i - direction i a j = EuclideanSpace.single a 1
      simp [direction, Ne.symm h]) u).coeFn_toLp

theorem turn_nuc (i j : Fin 3) (u : TriH) :
    triNuc j (triPerm (flip3 i) u) = turn i (triNuc ((flip3 i).symm j) u) := by
  apply Lp.ext
  filter_upwards [triNuc_ae j (triPerm (flip3 i) u),triPerm_ae (flip3 i) u,
    turn_ae i (triNuc ((flip3 i).symm j) u),
    (permuteConfiguration_preserving (flip3 i)).quasiMeasurePreserving.ae
      (triNuc_ae ((flip3 i).symm j) u)] with x hx hy ht he
  rw [permuteConfiguration_apply] at he
  rw [hx,hy,ht,he,Function.comp_apply,Equiv.apply_symm_apply]

theorem turn_pair (i j k : Fin 3) (u : TriH) :
    triPair j k (triPerm (flip3 i) u) =
      turn i (triPair ((flip3 i).symm j) ((flip3 i).symm k) u) := by
  apply Lp.ext
  filter_upwards [triPair_ae j k (triPerm (flip3 i) u),triPerm_ae (flip3 i) u,
    turn_ae i (triPair ((flip3 i).symm j) ((flip3 i).symm k) u),
    (permuteConfiguration_preserving (flip3 i)).quasiMeasurePreserving.ae
      (triPair_ae ((flip3 i).symm j) ((flip3 i).symm k) u)] with x hx hy ht he
  rw [permuteConfiguration_apply] at he
  rw [hx,hy,ht,he,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem turn_P₃ (Z : ℕ) (i : Fin 3) (u : TriH) :
    triPerm (flip3 i) (P₃ Z i u) = P₃ Z 0 (triPerm (flip3 i) u) := by
  apply v3_injective
  rw [turn_val,P₃_val,P₃_val,turn_val,projL_zero,projL_apply,turn_sq]

theorem triGrad_P₃_zero (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 2) (a : Fin 3) (u : TriH) :
    triGrad i.succ a (P₃ Z 0 u) = projL (hyd1s Z) 0 (triGrad i.succ a u) := by
  obtain ⟨k,hk,hd⟩ := putOrb_contract (hyd1s Z) u
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have he : P₃ Z 0 u = directH k (OrbGround.state hz) := by
    apply v3_injective
    rw [P₃_val,projL_zero,directH_val,OrbGround.state_val,← putOrb_eq,hk]
  rw [he,directH_grad_succ,hd,OrbGround.state_val,projL_zero,putOrb_eq]

theorem triNuc_P₃_zero (Z : ℕ) (i : Fin 2) (u : TriH) :
    triNuc i.succ (P₃ Z 0 u) = projL (hyd1s Z) 0 (triNuc i.succ u) := by
  let a : X → ℂ := fun p => (Real.sqrt ‖p i‖ : ℂ)⁻¹
  have h := projL_mult (hyd1s Z) (v3 u) (triNuc i.succ u) a (by
    filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (triNuc_ae i.succ u)] with p hp
    rw [hp,triJoin_succ,div_eq_inv_mul])
  apply Lp.ext
  filter_upwards [triNuc_ae i.succ (P₃ Z 0 u),h] with x hx hy
  rw [hx,hy,P₃_val,triSplit_eq,div_eq_inv_mul]

theorem triPair_P₃_zero (Z : ℕ) (u : TriH) :
    triPair 1 2 (P₃ Z 0 u) = projL (hyd1s Z) 0 (triPair 1 2 u) := by
  let a : X → ℂ := fun p => (Real.sqrt (sep p) : ℂ)⁻¹
  have h := projL_mult (hyd1s Z) (v3 u) (triPair 1 2 u) a (by
    filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (triPair_ae 1 2 u)] with p hp
    rw [hp,div_eq_inv_mul]
    simp only [a,sep,show triJoin p 1 = p.2 0 from triJoin_succ p.1 p.2 0,
      show triJoin p 2 = p.2 1 from triJoin_succ p.1 p.2 1])
  apply Lp.ext
  filter_upwards [triPair_ae 1 2 (P₃ Z 0 u),h] with x hx hy
  rw [hx,hy,P₃_val,triSplit_eq,div_eq_inv_mul]
  rfl


def pairW (i : Fin 3) (u : TriH) : ℝ := ‖triPair 1 2 (triPerm (flip3 i) u)‖^2

def one3 (Z : ℕ) (i : Fin 3) (u v : TriH) : ℂ :=
  (∑ a, ⟪triGrad i a u,triGrad i a v⟫_ℂ) / 2 - Z * ⟪triNuc i u,triNuc i v⟫_ℂ

def free3 (Z : ℕ) (u v : TriH) : ℂ := ∑ i, one3 Z i u v

def pairH (Z : ℕ) (i : Fin 3) (u : TriH) : ℝ :=
  (free3 Z u u).re - (one3 Z i u u).re + pairW i u

def reserve (Z : ℕ) (u : TriH) : ℝ :=
  ∑ i, (pairW i (P₃ Z i u) + 2 / 3 * pairW i (Q₃ Z i u))

theorem pairW_eq (i : Fin 3) (u : TriH) :
    pairW i u = ‖triPair (flip3 i 1) (flip3 i 2) u‖^2 := by
  rw [pairW,turn_pair,LinearIsometry.norm_map]
  rfl

theorem pairW_zero (u : TriH) : pairW 0 u = ‖triPair 1 2 u‖^2 := pairW_eq 0 u
theorem pairW_one (u : TriH) : pairW 1 u = ‖triPair 0 2 u‖^2 := pairW_eq 1 u
theorem pairW_two (u : TriH) : pairW 2 u = ‖triPair 0 1 u‖^2 := by
  rw [pairW_eq,triPair_sq,triPair_sq]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change ‖v3 u x‖ ^ 2 / ‖x 1 - x 0‖ = _
    rw [norm_sub_rev])

theorem pairW_split (Z : ℕ) (hZ : 1 ≤ Z) (i : Fin 3) (u : TriH) :
    pairW i u = pairW i (P₃ Z i u) + pairW i (Q₃ Z i u) := by
  let w := triPair 1 2 (triPerm (flip3 i) u)
  have hh : ⟪projL (hyd1s Z) 0 w,projL (hyd1s Z) 0 w⟫_ℂ = ⟪w,projL (hyd1s Z) 0 w⟫_ℂ := by
    rw [projL_inner,projL_idem (hyd1s_norm_sq (by exact_mod_cast hZ))]
  simp only [pairW,Q₃_apply,map_sub,turn_P₃,triPair_P₃_zero]
  rw [norm_sub_sq (𝕜 := ℂ),← hh,← norm_sq_eq_re_inner]
  ring

theorem remove_energy (Z : ℕ) (hZ : 1 ≤ Z) (η : TriH) :
    (∑ i, pairW i η) = ∑ i, (pairW i (P₃ Z i η) + pairW i (Q₃ Z i η)) :=
  Finset.sum_congr rfl fun i _ => pairW_split Z hZ i η

theorem one3_turn (Z : ℕ) (i j : Fin 3) (u v : TriH) :
    one3 Z j (triPerm (flip3 i) u) (triPerm (flip3 i) v) =
      one3 Z ((flip3 i).symm j) u v := by
  simp only [one3,turn_grad,turn_nuc,LinearIsometry.inner_map_map]

theorem one3_turn_zero (Z : ℕ) (i : Fin 3) (u v : TriH) :
    one3 Z 0 (triPerm (flip3 i) u) (triPerm (flip3 i) v) = one3 Z i u v := by
  rw [one3_turn]
  simp [flip3]

theorem one3_comm_other (Z : ℕ) (hZ : 1 ≤ Z) (i j : Fin 3) (h : i ≠ j) (u v : TriH) :
    one3 Z j (P₃ Z i u) v = one3 Z j u (P₃ Z i v) := by
  have hne : flip3 i j ≠ 0 := by
    intro he
    exact h ((flip3 i).injective ((show flip3 i i = 0 by simp [flip3]).trans he.symm))
  have hex : ∀ j : Fin 3, j ≠ 0 → ∃ k : Fin 2, k.succ = j :=
    Fin.cases (fun h0 => False.elim (h0 rfl)) (fun k _ => ⟨k,rfl⟩)
  obtain ⟨k,hk⟩ := hex _ hne
  have hw : (flip3 i).symm k.succ = j := by rw [hk,Equiv.symm_apply_apply]
  have he (x y) : one3 Z k.succ (triPerm (flip3 i) x) (triPerm (flip3 i) y) = one3 Z j x y := by
    rw [one3_turn,hw]
  rw [← he,← he u,turn_P₃,turn_P₃]
  simp only [one3,triGrad_P₃_zero Z hZ,triNuc_P₃_zero,projL_inner]

theorem one3_herm (Z : ℕ) (i : Fin 3) (u v : TriH) :
    conj (one3 Z i u v) = one3 Z i v u := by
  simp only [one3,map_sub,map_div₀,map_sum,map_mul,map_natCast,map_ofNat,inner_conj_symm]

theorem one3_self (Z : ℕ) (i : Fin 3) (u : TriH) :
    (one3 Z i u u).re = (∑ a, ‖triGrad i a u‖^2) / 2 - Z * ‖triNuc i u‖^2 := by
  unfold one3
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_sum,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub]
  rfl

theorem free3_eq (Z : ℕ) (u : TriH) :
    (free3 Z u u).re = qZ Z u + E Z 2 * ‖v3 u‖^2 - ∑ i, pairW i u := by
  rw [free3,Complex.re_sum,qZ_eq]
  simp only [one3_self,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum]
  simp only [Fin.sum_univ_three, pairW_zero,pairW_one,pairW_two, show (0:Fin 3)<1 by decide,
    show (0:Fin 3)<2 by decide,show (1:Fin 3)<2 by decide, lt_self_iff_false,
    show ¬(1:Fin 3)<0 by decide, show ¬(2:Fin 3)<0 by decide, show ¬(2:Fin 3)<1 by decide,
    ↓reduceIte]
  ring


theorem directL_contract (k : PairL) (v : TriH) :
    ∃ g : OrbH, v1 g = (directL k).adjoint (v3 v) ∧
      ∀ a, g.val (some a) = (directL k).adjoint (triGrad 0 a v) := by
  obtain ⟨g,hg,hd⟩ := contract_tri v k
  exact ⟨g,Lp.ext (EventuallyEq.trans hg (EventuallyEq.symm (directL_adj_ae k _))),
    fun a => Lp.ext (EventuallyEq.trans (hd a) (EventuallyEq.symm (directL_adj_ae k _)))⟩

theorem orbRoot_ae (f : OrbH) :
    ∀ᵐ x, orbRoot f x = v1 f x / (Real.sqrt ‖x‖ : ℂ) :=
  (rootCoulombFn_memLp spaceDirections (ContinuousLinearMap.id ℝ Space) id
    (fun _ => rfl) f).coeFn_toLp

theorem triNuc_direct (k : H1) (f : OrbH) :
    triNuc 0 (directH k f) = directL (HeSpatial.val k) (orbRoot f) := by
  have ha : ∀ᵐ p : Space × X, orbRoot f p.1 = v1 f p.1 / (Real.sqrt ‖p.1‖ : ℂ) :=
    Measure.quasiMeasurePreserving_fst.ae (orbRoot_ae f)
  apply Lp.ext
  filter_upwards [triNuc_ae 0 (directH k f),directL_ae (HeSpatial.val k) (v1 f),
    directL_ae (HeSpatial.val k) (orbRoot f),triSplit_mp.quasiMeasurePreserving.ae ha]
    with x hx hy hz ht
  rw [hx,directH_val,hy,hz,triProduct,triProduct,ht,triSplit_eq]
  ring

theorem orbRoot_contract (k : PairL) (v : TriH) {g : OrbH}
    (hg : v1 g = (directL k).adjoint (v3 v)) :
    orbRoot g = (directL k).adjoint (triNuc 0 v) := by
  have ha : ∀ᵐ x : Space, ∀ᵐ p : X, triNuc 0 v (triJoin (x,p)) =
      v3 v (triJoin (x,p)) / (Real.sqrt ‖x‖ : ℂ) := by
    apply Measure.ae_ae_of_ae_prod (p := fun p : Space × X =>
      triNuc 0 v (triJoin p) = v3 v (triJoin p) / (Real.sqrt ‖p.1‖ : ℂ))
    filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (triNuc_ae 0 v)] with p hp
    rw [hp,triJoin_zero]
  apply Lp.ext
  filter_upwards [orbRoot_ae g,ha,directL_adj_ae k (v3 v),directL_adj_ae k (triNuc 0 v)]
    with x hx hy hz ht
  rw [hx,hg,hz,ht,← integral_div]
  exact integral_congr_ae (hy.mono fun p hp => by simp only [hp,mul_div_assoc])

theorem one3_direct (Z : ℕ) (k : H1) (f : OrbH) (v : TriH) {g : OrbH}
    (hg : v1 g = (directL (HeSpatial.val k)).adjoint (v3 v)) :
    one3 Z 0 (directH k f) v = hPairZ Z f g := by
  obtain ⟨l,hl,hd⟩ := directL_contract (HeSpatial.val k) v
  have he : l = g := weakGraphValue_injective spaceDirections (hl.trans hg.symm)
  subst l
  simp only [one3,hPairZ,directH_grad_zero,triNuc_direct,hd,orbRoot_contract _ _ hg,
    ContinuousLinearMap.adjoint_inner_right,Complex.ofReal_natCast]

end
end AtomicIonization.Unconditional
