module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ChannelSquare

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

open HeWeight Parity

open Classical in
def projectedColumn (φ : Wave) : Orb :=
  if h : MemLp (waveFn φ) 2 then (columnZ_mem 2 h).toLp _ else 0

namespace HeDipole
open HeChannel
open OAI.Coulomb (fiberContract)

variable {φ : Wave}

theorem column_eval (hm : MemLp (waveFn φ) 2) :
    (projectedColumn φ : Space → ℂ) =ᵐ[volume] columnZ 2 φ := by
  rw [projectedColumn,dite_eq_left hm]
  exact (columnZ_mem 2 hm).coeFn_toLp

theorem column_wt (h : IsHeGroundSpatialSinglet φ) : wt (projectedColumn φ) := by
  have hm := columnZ_mem 2 (radial_mem h)
  refine (memLp_congr_ae ?_).mp hm
  filter_upwards [column_eval h.mem] with x hx
  rw [weighted_column,hx,Complex.real_smul]

theorem column_pair (hm : MemLp (waveFn φ) 2) (v : Orb) :
    ⟪hyd1s 2,Rφ φ v⟫_ℂ = ⟪projectedColumn φ,v⟫_ℂ := by
  have he : (Rφ φ).adjoint (hyd1s 2) = projectedColumn φ := by
    apply Lp.ext
    filter_upwards [adjoint_eval hm (hyd1s 2),column_eval hm] with x hx hy
    rw [hx,hy,columnZ,fiberContract]
    apply integral_congr_ae
    filter_upwards [hyd1s_real (by norm_num : (0:ℝ) < 2)] with z hz
    rw [hz,mul_comm]
  rw [← he,ContinuousLinearMap.adjoint_inner_left]

theorem coord_pair {v w : Orb} (hv : wt v) (hw : wt w) (i : Fin 3) :
    ⟪w,coordMul i v⟫_ℂ = ⟪coordMul i w,v⟫_ℂ := by
  rw [orb_inner,orb_inner]
  apply integral_congr_ae
  filter_upwards [coordMul_ae hv i,coordMul_ae hw i] with x hx hy
  simp only [hx,hy,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  ring

theorem rotate (h : IsHeGroundSpatialSinglet φ) (i : Fin 3)
    (O : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ x, coordMul i (projectedColumn φ) (O x) = O x i • columnZ 2 φ x := by
  filter_upwards [O.measurePreserving.quasiMeasurePreserving.ae (coordMul_ae (column_wt h) i),
    O.measurePreserving.quasiMeasurePreserving.ae (column_eval h.mem),
    (ground_rotation φ h).column O] with x hx hy hz
  rw [hx,hy,hz]

theorem gram (h : IsHeGroundSpatialSinglet φ) (i j : Fin 3) :
    ⟪coordMul i (projectedColumn φ),coordMul j (projectedColumn φ)⟫_ℂ =
    if i = j then ((m₀ φ/3 : ℝ) : ℂ) else 0 := by
  let e (i : Fin 3) := coordMul i (projectedColumn φ)
  have he (i) : ∀ᵐ x, e i x = x i • columnZ 2 φ x := by
    filter_upwards [coordMul_ae (column_wt h) i,column_eval h.mem] with x hx hy
    rw [show e i x = _ from hx,hy]
  by_cases hij : i = j
  · subst j
    have heq (k : Fin 3) : ‖e k‖^2 = ‖e i‖^2 := by
      let O := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k i)
      have ho (x : Space) : O x k = x i := by
        change x ((Equiv.swap k i).symm k) = x i
        simp
      rw [lp_norm_sq,lp_norm_sq,← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
        (fun x => ‖e k x‖^2)]
      apply integral_congr_ae
      filter_upwards [rotate h k O,he i] with x hx hy
      rw [show e k (O x) = _ from hx,ho,hy]
    have hs : ∑ k, ‖e k‖^2 = m₀ φ := by
      rw [show ∑ k, ‖e k‖^2 = _ from coord_sum (column_wt h),← column_radius h]
      apply integral_congr_ae
      filter_upwards [column_eval h.mem] with x hx
      rw [hx]
    simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
      show ‖coordMul i (projectedColumn φ)‖^2 = m₀ φ / 3 by change ‖e i‖^2 = _; linarith]
  rw [ite_eq_right hij,orb_inner]
  let S (k : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ := if k = i then .neg ℝ else .refl ℝ ℝ
  let O : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2 S
  have hi (x : Space) : O x i = - x i := by change S i _ = _; simp [S]
  have hj (x : Space) : O x j = x j := by change S j _ = _; simp [S,Ne.symm hij]
  let g := fun x => star (e i x) * e j x
  have hn : (∫ x, g x) = -(∫ x, g x) := by
    conv_lhs => rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [rotate h i O,rotate h j O,he i,he j] with x hx hy hv hw
    change star (e i (O x)) * e j (O x) = -(star (e i x) * e j x)
    rw [show e i (O x) = _ from hx,show e j (O x) = _ from hy,hi,hj,hv,hw,neg_smul,star_neg,neg_mul]
  change (∫ x, g x) = 0
  linear_combination hn / 2

theorem odd (h : IsHeGroundSpatialSinglet φ) (i : Fin 3) (v : Orb) :
    ⟪coordMul i (projectedColumn φ),v⟫_ℂ =
      ⟪coordMul i (projectedColumn φ),part true v⟫_ℂ := by
  let e := coordMul i (projectedColumn φ)
  have he : ∀ᵐ x, e (-x) = -e x := by
    have hr : ∀ᵐ x, e (-x) = (-x : Space) i • columnZ 2 φ x :=
      rotate h i (LinearIsometryEquiv.neg ℝ)
    filter_upwards [hr,coordMul_ae (column_wt h) i,column_eval h.mem] with x hx hy hz
    rw [hx,show e x = _ from hy,hz,PiLp.neg_apply,neg_smul]
  have ho : ⟪e,part false v⟫_ℂ = 0 := by
    rw [orb_inner]
    have hn : (∫ x, star (e x) * part false v x) = -(∫ x, star (e x) * part false v x) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [he,neg_ae false v] with x hx hy
      simp [hx,hy,sign]
    linear_combination hn / 2
  change ⟪e,v⟫_ℂ = _
  conv_lhs => rw [← Parity.add v, inner_add_right,ho,zero_add]

theorem bessel (e : Fin 3 → Orb) (m : ℝ)
    (hg : ∀ i j, ⟪e i,e j⟫_ℂ = if i=j then (m : ℂ) else 0) (v : Orb) :
    (∑ i, ‖⟪e i,v⟫_ℂ‖^2) ≤ m * ‖v‖^2 := by
  let a (i) := ⟪e i,v⟫_ℂ
  let g := ∑ i, a i • e i
  let s := ∑ i, ‖a i‖^2
  have he : ⟪g,v⟫_ℂ = (s:ℂ) := by
    simp only [g,s,a,sum_inner,inner_smul_left,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  have hh : ‖g‖^2 = s*m := by
    have hi (i) : ⟪e i,g⟫_ℂ = a i * (m:ℂ) := by simp [g,inner_sum,inner_smul_right,hg]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h : ⟪g,g⟫_ℂ = ⟪g,v⟫_ℂ * (m:ℂ) := by
      rw [show ⟪g,g⟫_ℂ = ∑ i, ⟪a i • e i,g⟫_ℂ from sum_inner _ _ _]
      simp only [inner_smul_left,hi]
      rw [show ⟪g,v⟫_ℂ = ∑ i, conj (a i) * a i by simp only [g,sum_inner,inner_smul_left,a],
        Finset.sum_mul]
      simp only [mul_assoc]
    rw [h,he,← Complex.ofReal_mul]
    rfl
  have hn : 0 ≤ m := by
    have ht := hg 0 0
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at ht
    exact (Complex.ofReal_injective ht) ▸ sq_nonneg _
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change s ≤ _
  rcases hs.eq_or_lt with h|h
  · rw [← h]; positivity
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) g v) 2
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,hh] at hb
  exact (mul_le_mul_iff_right₀ h).mp (by rw [← sq,← mul_assoc]; exact hb)

end HeDipole

open HeDipole HeChannel in
theorem channel_dipole (φ : Wave) (h : Good φ) (v : Orb) (hv : wt v) :
    dipC 2 φ v ≤ m₀ φ/3 * oddSq v + 3/2 * heCrossProjectedR2 φ * ‖v‖^2 := by
  let ψ := residualZ 2 φ
  have hm : MemLp (waveFn ψ) 2 := residualZ_mem 2 h.1.mem
  have hw : wtPair ψ := residual_wt h.1
  have he (i) : Cnorm 2 φ (coordMul i v) =
      ‖⟪coordMul i (projectedColumn φ),part true v⟫_ℂ‖^2 + 3/2 * ‖Rφ (xwave i ψ) v‖^2 := by
    have hp := Q₀Z_sq (by norm_num : (0:ℝ)<2) (Rφ φ (coordMul i v))
    rw [column_pair h.1.mem,coord_pair hv (column_wt h.1),odd h.1] at hp
    rw [Cnorm,Nat.cast_ofNat,xkernel hm hw hv]
    unfold ψ
    rw [residualZ_kernel (by norm_num) h.1.mem]
    linarith only [hp]
  have hb := bessel (fun i => coordMul i (projectedColumn φ)) (m₀ φ/3) (gram h.1) (part true v)
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => Rφ_sq (xmem hm hw i) v
  rw [← Finset.sum_mul,xmass hm hw,show heOneElectronR2 ψ = _ from residual_radius h.1] at hc
  simp only [dipC,he,Finset.sum_add_distrib,← Finset.mul_sum,oddSq_eq]
  linarith only [hb,hc]

end
end AtomicIonization.Unconditional
