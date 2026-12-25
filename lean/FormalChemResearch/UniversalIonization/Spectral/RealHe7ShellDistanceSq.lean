module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellAngular

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

namespace HeShell

theorem coord_sum {f : Orb} (hf : wt f) :
    (∑ i, ‖coordMul i f‖^2) = rSq f := by
  simp_rw [lp_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (coordMul i f)).norm.integrable_sq),rSq]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (coordMul_ae hf)] with x hx
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hx,norm_smul,mul_pow]

theorem coord_symm {f g : Orb} (hf : wt f) (hg : wt g) (i : Fin 3) :
    ⟪coordMul i f,g⟫_ℂ = ⟪f,coordMul i g⟫_ℂ := by
  rw [orb_inner,orb_inner]
  apply integral_congr_ae
  filter_upwards [coordMul_ae hf i,coordMul_ae hg i] with x hx hy
  simp only [hx,hy,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  ring

theorem dip_even {f : Orb} (hf : ∀ᵐ x, f (-x) = f x) (i : Fin 3) :
    ⟪coordMul i e0,f⟫_ℂ = 0 := by
  let g := fun x => star (coordMul i e0 x) * f x
  have hh : (∫ x, g (-x)) = ∫ x, g x :=
    neg_mp.integral_comp (ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space).toHomeomorph.measurableEmbedding g
  have he : (∫ x, g (-x)) = -(∫ x, g x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hf,e_even,coordMul_ae e_wt i,
      neg_mp.quasiMeasurePreserving.ae (coordMul_ae e_wt i)] with x hf' he hx hy
    simp [g,hf',he,hx,hy]
  rw [orb_inner]
  exact neg_eq_self.mp (he.symm.trans hh)

theorem dip_tail {n : ℕ} (hn : 0 < n) (f : Orb) (i : Fin 3) :
    ‖⟪coordMul i e0,f⟫_ℂ‖ ≤ ‖coordMul i e0‖ * ‖tail n hn f‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (coordMul i e0) (tail n hn f)
  have he : ⟪coordMul i e0,tail n hn f⟫_ℂ = ⟪coordMul i e0,f⟫_ℂ := by
    rw [tail,inner_sub_right,inner_smul_right,dip_even (s_even hn),mul_zero,sub_zero]
  rwa [he] at h

def diffCoord (a b : Orb) (i : Fin 3) :=
  (tens true (coordMul i e0) a - tens true b (coordMul i e0)) +
  (tens true (coordMul i b) e0 - tens true e0 (coordMul i a))

theorem diffCoord_ae {a b : Orb} (ha : wt a) (hb : wt b) (i : Fin 3) :
    ∀ᵐ x, diffCoord a b i x = (x 0 - x 1) i • packPair a b x := by
  let e := coordMul i e0
  let f := coordMul i a
  let g := coordMul i b
  have hp : ∀ᵐ p : P, (e p.1 = p.1 i • e0 p.1 ∧ g p.1 = p.1 i • b p.1) ∧
      (e p.2 = p.2 i • e0 p.2 ∧ f p.2 = p.2 i • a p.2) :=
    (Measure.quasiMeasurePreserving_fst.ae ((coordMul_ae e_wt i).and (coordMul_ae hb i))).and
      (Measure.quasiMeasurePreserving_snd.ae ((coordMul_ae e_wt i).and (coordMul_ae ha i)))
  have ht : packPair a b = tens true e0 a + tens true b e0 := by
    rw [packPair,put_eq,put_eq,show tens false e0 b = tens true b e0 from tens_flip true _ _]
  rw [ht]
  filter_upwards [Lp.coeFn_add (tens true e a - tens true b e) (tens true g e0 - tens true e0 f),
    Lp.coeFn_sub (tens true e a) (tens true b e),Lp.coeFn_sub (tens true g e0) (tens true e0 f),
    Lp.coeFn_add (tens true e0 a) (tens true b e0),tens_ae true e a,tens_ae true b e,
    tens_ae true g e0,tens_ae true e0 f,tens_ae true e0 a,tens_ae true b e0,
    (split_mp true).quasiMeasurePreserving.ae hp] with x h h1 h2 h3 hu hv hw hz hr hs hc
  refine h.trans ?_
  simp only [Pi.add_apply,Pi.sub_apply,h1,h2,h3,hu,hv,hw,hz,hr,hs,hc.1.1,hc.1.2,hc.2.1,hc.2.2,
    Complex.real_smul,PiLp.sub_apply,Complex.ofReal_sub]
  change ((↑(x 0 i) * e0 (x 0)) * a (x 1) - b (x 0) * (↑(x 1 i) * e0 (x 1))) +
    ((↑(x 0 i) * b (x 0)) * e0 (x 1) - e0 (x 0) * (↑(x 1 i) * a (x 1))) =
    ((x 0 i : ℂ) - x 1 i) * (e0 (x 0)*a (x 1)+b (x 0)*e0 (x 1))
  ring

def dw (u : PairL) := MemLp (fun x => sep x • u x) 2

theorem diff_sum {a b : Orb} (ha : wt a) (hb : wt b) :
    dw (packPair a b) ∧ distMom 2 (packPair a b) = ∑ i, ‖diffCoord a b i‖^2 := by
  let u := packPair a b
  have hi i := (Lp.memLp (diffCoord a b i)).norm.integrable_sq
  have he : (fun x => sep x ^ 2 * ‖u x‖^2) =ᵐ[volume]
      fun x => ∑ i, ‖diffCoord a b i x‖^2 := by
    filter_upwards [ae_all_iff.mpr (diffCoord_ae ha hb)] with x hx
    rw [sep,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hx,norm_smul,mul_pow]
  constructor
  · have hc : Continuous sep := by unfold sep; fun_prop
    apply (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable)).mpr
    have hs : ∀ x, 0 ≤ sep x := fun _ => norm_nonneg _
    change Integrable (fun x => ‖sep x • u x‖^2)
    simp only [norm_smul,Real.norm_of_nonneg (hs _),mul_pow]
    exact (integrable_finsetSum _ fun i _ => hi i).congr he.symm
  rw [distMom,integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [← lp_norm_sq]

private theorem cross_bound {n : ℕ} (hn : 0 < n) (a b : Orb) (i : Fin 3) :
    -(2 * (⟪coordMul i e0,b⟫_ℂ * ⟪a,coordMul i e0⟫_ℂ).re) ≤
      ‖coordMul i e0‖^2 * (‖tail n hn a‖^2 + ‖tail n hn b‖^2) := by
  let e := coordMul i e0
  have h := (neg_le_abs _).trans (Complex.abs_re_le_norm (⟪e,b⟫_ℂ * ⟪a,e⟫_ℂ))
  rw [norm_mul,norm_inner_symm (𝕜 := ℂ) a e] at h
  have hx := mul_le_mul (dip_tail hn b i) (dip_tail hn a i) (norm_nonneg _) (by positivity)
  linarith only [h,hx,mul_nonneg (sq_nonneg ‖e‖)
    (sq_nonneg (‖tail n hn a‖-‖tail n hn b‖))]

theorem diff_bound {n : ℕ} (hn : 0 < n) {a b : Orb} (ha : wt a) (hb : wt b)
    (ea : ⟪e0,a⟫_ℂ = 0) (eb : ⟪e0,b⟫_ℂ = 0) (i : Fin 3) :
    ‖diffCoord a b i‖ ^ 2 ≤ ‖coordMul i a‖^2 + ‖coordMul i b‖^2 +
      ‖coordMul i e0‖^2 * (‖a‖^2+‖b‖^2+2*(‖tail n hn a‖^2+‖tail n hn b‖^2)) := by
  have ea' : ⟪a,e0⟫_ℂ = 0 := by rw [← inner_conj_symm,ea,map_zero]
  have eb' : ⟪b,e0⟫_ℂ = 0 := by rw [← inner_conj_symm,eb,map_zero]
  rw [diffCoord,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_sub_left,inner_sub_right,tens_inner,tens_sq,ea',eb',dip_even e_even,
    mul_zero,zero_mul,sub_zero,RCLike.re_to_complex,Complex.zero_re,e_norm,one_mul,mul_one,
    coord_symm hb e_wt,← coord_symm e_wt ha]
  rw [mul_comm ⟪b,coordMul i e0⟫_ℂ ⟪coordMul i e0,a⟫_ℂ]
  linarith only [cross_bound hn a b i,cross_bound hn b a i]

theorem pair_estimate {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) {a b : Orb}
    (ha : pN n a = a) (hb : pN n b = b) :
    distMom 2 (packPair a b) + 3/2 * (‖tail n (by omega) a‖^2 + ‖tail n (by omega) b‖^2) ≤
      (rOrb n 0 + 3/4) * ‖packPair a b‖ ^ 2 := by
  have wa := shell_wt hn' ha
  have wb := shell_wt hn' hb
  have ea := perp_e hn a
  have eb := perp_e hn b
  rw [ha] at ea
  rw [hb] at eb
  have h0 : 0 < n := by omega
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => diff_bound h0 wa wb ea eb i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,coord_sum wa,coord_sum wb,
    coord_sum e_wt,e_rSq] at h
  rw [(diff_sum wa wb).2,pack_sq ea eb]
  linarith only [h,angular_bound h0 hn' ha,angular_bound h0 hn' hb]

theorem shell_dw {n : ℕ} (hn : n ≤ 3) {u : PairL} (hu : shell n u) : dw u := by
  obtain ⟨a,b,ha,hb,rfl⟩ := unpack hu
  exact (diff_sum (shell_wt hn ha) (shell_wt hn hb)).1

end HeShell
open HeShell

theorem pair_distance_squared (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 3) (u : PairL)
    (hu : shell n u) : distMom 2 u ≤ (if n = 2 then 45/4 else 105/2) * ‖u‖^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := unpack hu
  have h0 : 0 < n := by omega
  have h := pair_estimate hn hn' ha hb
  rw [radial_second _ _ h0 hn' h0] at h
  have hi := add_nonneg (sq_nonneg ‖tail n h0 a‖) (sq_nonneg ‖tail n h0 b‖)
  interval_cases n <;> norm_num at h ⊢ <;> linarith only [h,hi]

namespace HeShell
open Classical

def timesD (u : PairL) : PairL := if h : dw u then (show MemLp (fun x => sep x • u x) 2 volume from h).toLp _ else 0

variable {u v : PairL}
theorem timesD_ae (hu : dw u) : ∀ᵐ x, timesD u x = sep x • u x := by
  rw [timesD,dite_eq_left hu]
  exact MemLp.coeFn_toLp hu

theorem dw.add (hu : dw u) (hv : dw v) : dw (u+v) := by
  unfold dw at *
  refine (hu.add hv).ae_eq ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  simp only [hx,Pi.add_apply,smul_add]

theorem dw.smul (hu : dw u) (z : ℂ) : dw (z • u) := by
  unfold dw at *
  refine (hu.const_smul z).ae_eq ?_
  filter_upwards [Lp.coeFn_smul z u] with x hx
  simp only [hx,Pi.smul_apply]
  exact smul_comm _ _ _

theorem timesD_add (hu : dw u) (hv : dw v) : timesD (u+v) = timesD u + timesD v := by
  apply Lp.ext
  filter_upwards [timesD_ae (hu.add hv),timesD_ae hu,timesD_ae hv,Lp.coeFn_add u v,
    Lp.coeFn_add (timesD u) (timesD v)] with x h ha hb h1 h2
  rw [h,h1,h2,Pi.add_apply,Pi.add_apply,ha,hb,smul_add]

theorem timesD_smul (hu : dw u) (z : ℂ) : timesD (z • u) = z • timesD u := by
  apply Lp.ext
  filter_upwards [timesD_ae (hu.smul z),timesD_ae hu,Lp.coeFn_smul z u,
    Lp.coeFn_smul z (timesD u)] with x h ha h1 h2
  rw [h,h1,h2,Pi.smul_apply,Pi.smul_apply,ha,smul_comm]

theorem timesD_pair (hu : dw u) (v : PairL) : ⟪timesD u,v⟫_ℂ = distPair u v := by
  rw [pair_inner,distPair]
  apply integral_congr_ae
  filter_upwards [timesD_ae hu] with x hx
  simp only [hx,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]

theorem timesD_symm (hu : dw u) (hv : dw v) : ⟪timesD u,v⟫_ℂ = ⟪u,timesD v⟫_ℂ := by
  rw [timesD_pair hu,distPair,pair_inner]
  apply integral_congr_ae
  filter_upwards [timesD_ae hv] with x hx
  rw [hx,Complex.real_smul]
  ring

theorem timesD_self (hu : dw u) : ⟪timesD u,u⟫_ℂ = (distMom 1 u : ℂ) := by
  rw [timesD_pair hu,distPair,distMom,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_assoc,Complex.star_def,Complex.conj_mul',pow_one,Complex.ofReal_mul,Complex.ofReal_pow]

theorem timesD_sq (hu : dw u) : ‖timesD u‖^2 = distMom 2 u := by
  rw [lp_norm_sq,distMom]
  apply integral_congr_ae
  filter_upwards [timesD_ae hu] with x hx
  rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem dist_add (hu : dw u) (hv : dw v) :
    distMom 1 (u+v) = distMom 1 u + 2*(⟪timesD u,v⟫_ℂ).re + distMom 1 v := by
  have h := timesD_self (hu.add hv)
  rw [timesD_add hu hv,inner_add_left,inner_add_right,inner_add_right,
    timesD_self hu,timesD_self hv,timesD_symm hv hu,← inner_conj_symm (𝕜 := ℂ) v (timesD u)] at h
  have k := congrArg Complex.re h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.conj_re] at k
  linarith

theorem dist_smul (hu : dw u) (z : ℂ) :
    distMom 1 (z • u) = ‖z‖^2 * distMom 1 u := by
  apply Complex.ofReal_injective
  rw [← timesD_self (hu.smul z),timesD_smul hu,inner_smul_left,inner_smul_right,
    timesD_self hu,← mul_assoc,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]

theorem dist_cs (hu : dw u) {t : ℝ} (ht : 0 ≤ t) (h : distMom 2 u ≤ t^2 * ‖u‖^2) :
    distMom 1 u ≤ t * ‖u‖^2 := by
  have hd : ‖timesD u‖ ≤ t * ‖u‖ := le_of_sq_le_sq
    (by rw [timesD_sq hu,mul_pow]; exact h) (by positivity)
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (timesD u) u)
  rw [timesD_self hu,Complex.ofReal_re] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (by ring))

end HeShell

end
end AtomicIonization.Unconditional
