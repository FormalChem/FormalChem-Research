module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7DistanceEntries
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellDistanceSq

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

namespace HeShell

theorem add_sq_of_orth {u v : PairL} (ho : ⟪u,v⟫_ℂ = 0) :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v ho

abbrev s2 := sOrb 2 (by decide)
abbrev tail2 := tail 2 (by decide)

theorem twoS_fixed : pN 2 twoS = twoS := by
  obtain ⟨z,hz,he⟩ := twoS_phase
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hs := s_fixed (by decide : 0 < 2)
  rw [sOrb,he,map_smul] at hs
  exact smul_right_injective _ hn hs

theorem arr_dw (b : Bool) : dw (arr b) := by
  have h0 : pN 2 0 = 0 := map_zero _
  apply shell_dw (n := 2) (by decide)
  cases b
  · simpa only [arr,packPair,map_zero,zero_add] using
      pack_shell (by decide : 2 ≤ 2) h0 twoS_fixed
  · simpa only [arr,packPair,map_zero,add_zero] using
      pack_shell (by decide : 2 ≤ 2) twoS_fixed h0

theorem arr_mass (b : Bool) : ‖arr b‖ ^ 2 = 1 := by
  rw [arr,put_eq,tens_sq,e_norm,twoS,OAI.Coulomb.norm_toLp_sq_complex,twoFn_mass,one_mul]

theorem arr_perp : ⟪arr true,arr false⟫_ℂ = 0 := by
  have h := perp_e (by decide : 2 ≤ 2) twoS
  rw [twoS_fixed] at h
  rw [arr,arr,put_inner,take_left,h,zero_smul,inner_zero_right]

theorem s_distance (z w : ℂ) :
    distMom 1 (z • arr true + w • arr false) ≤
      47/15 * ‖z • arr true + w • arr false‖^2 := by
  have ho : ⟪z • arr true,w • arr false⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,arr_perp,mul_zero,mul_zero]
  rw [dist_add ((arr_dw _).smul z) ((arr_dw _).smul w),
    dist_smul (arr_dw _),dist_smul (arr_dw _),timesD_smul (arr_dw _),
    inner_smul_left,inner_smul_right,timesD_pair (arr_dw _),distance_entries.2,
    arr_direct,arr_direct,add_sq_of_orth ho,
    norm_smul,norm_smul,mul_pow,mul_pow,arr_mass,arr_mass]
  have h := Complex.re_le_norm (conj z * (w * -(448/19683:ℂ)))
  rw [norm_mul,norm_mul,RCLike.norm_conj,norm_neg,norm_div] at h
  rw [show ‖(448:ℂ)‖ = (448:ℝ) by norm_num,show ‖(19683:ℂ)‖ = (19683:ℝ) by norm_num] at h
  linarith only [h,sq_nonneg (‖z‖-‖w‖),sq_nonneg ‖z‖,sq_nonneg ‖w‖]

theorem scalar_distance (a b : ℂ) :
    distMom 1 (packPair (a • s2) (b • s2)) ≤ 47/15 * ‖packPair (a • s2) (b • s2)‖^2 := by
  obtain ⟨z,_,hz⟩ := twoS_phase
  change s2 = z • twoS at hz
  rw [hz,smul_smul,smul_smul,packPair,map_smul,map_smul]
  exact s_distance _ _

theorem p_distance {a b : Orb} (ha : pN 2 a = a) (hb : pN 2 b = b)
    (hoa : ⟪s2,a⟫_ℂ = 0) (hob : ⟪s2,b⟫_ℂ = 0) :
    distMom 1 (packPair a b) ≤ 47/15 * ‖packPair a b‖^2 := by
  have h := pair_estimate (by decide : 2 ≤ 2) (by decide) ha hb
  have ea := perp_e (by decide : 2 ≤ 2) a
  have eb := perp_e (by decide : 2 ≤ 2) b
  rw [ha] at ea
  rw [hb] at eb
  have hn := pack_sq ea eb
  rw [radial_second 2 0 (by decide) (by decide) (by decide),tail_sq,tail_sq,
    show ⟪sOrb 2 (by decide),a⟫_ℂ = 0 from hoa,show ⟪sOrb 2 (by decide),b⟫_ℂ = 0 from hob,
    norm_zero] at h
  apply dist_cs (shell_dw (by decide) (pack_shell (by decide) ha hb)) (by norm_num)
  norm_num at h
  linarith only [h,hn,sq_nonneg ‖packPair a b‖]

theorem pack_parity {a b : Orb} {z : ℂ} (ha : ∀ᵐ x, a (-x) = z*a x)
    (hb : ∀ᵐ x, b (-x) = z*b x) :
    ∀ᵐ x, packPair a b (-x) = z*packPair a b x := by
  have h : ∀ᵐ x, packPair a b x = e0 (x 0)*a (x 1)+e0 (x 1)*b (x 0) := by
    rw [show packPair a b = tens true e0 a + tens false e0 b from rfl]
    filter_upwards [Lp.coeFn_add (tens true e0 a) (tens false e0 b),
      tens_ae true e0 a,tens_ae false e0 b] with x hx hy hz
    rw [hx,Pi.add_apply,hy,hz]
    rfl
  have hm : ∀ᵐ p : P, (e0 (-p.1) = e0 p.1 ∧ b (-p.1) = z*b p.1) ∧
      (e0 (-p.2) = e0 p.2 ∧ a (-p.2) = z*a p.2) :=
    (Measure.quasiMeasurePreserving_fst.ae (e_even.and hb)).and
      (Measure.quasiMeasurePreserving_snd.ae (e_even.and ha))
  filter_upwards [h,neg_preserving.quasiMeasurePreserving.ae h,
    (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae hm] with x hx hy hp
  change (e0 (-x 0) = e0 (x 0) ∧ b (-x 0) = z*b (x 0)) ∧
    (e0 (-x 1) = e0 (x 1) ∧ a (-x 1) = z*a (x 1)) at hp
  rw [hx,hy,Pi.neg_apply,Pi.neg_apply,hp.1.1,hp.1.2,hp.2.1,hp.2.2]
  ring

theorem parity_perp {u v : PairL} (hu : ∀ᵐ x, u (-x) = u x)
    (hv : ∀ᵐ x, v (-x) = -v x) :
    ⟪u,v⟫_ℂ = 0 ∧ distPair u v = 0 := by
  have hh (w : X → ℂ) (hw : ∀ x, w (-x) = w x) :
      (∫ x, w x * star (u x) * v x) = 0 := by
    apply neg_eq_self.mp
    rw [← integral_neg]
    refine Eq.trans ?_ (neg_integral (fun x => w x * star (u x) * v x))
    apply integral_congr_ae
    filter_upwards [hu,hv] with x hx hy
    rw [hw,hx,hy,mul_neg]
  rw [pair_inner]
  refine ⟨by simpa only [one_mul] using hh (fun _ => 1) (fun _ => rfl),hh _ ?_⟩
  intro x
  rw [sep,sep,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]

theorem s_smul_even (z : ℂ) : ∀ᵐ x, (z • s2) (-x) = 1*(z • s2) x := by
  filter_upwards [Lp.coeFn_smul z s2,neg_mp.quasiMeasurePreserving.ae (Lp.coeFn_smul z s2),
    s_even (by decide : 0 < 2)] with x hx hy he
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,one_mul]
  exact congrArg (z • ·) he

theorem split_pack (a b : Orb) :
    packPair a b = packPair (⟪s2,a⟫_ℂ • s2) (⟪s2,b⟫_ℂ • s2) + packPair (tail2 a) (tail2 b) := by
  simp only [packPair,tail2,tail,s2,map_sub]
  abel

end HeShell
open HeShell

theorem shell_distance (u : PairL) (hu : shell 2 u) : distMom 1 u ≤ 47/15 * ‖u‖^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := unpack hu
  let x := ⟪s2,a⟫_ℂ
  let y := ⟪s2,b⟫_ℂ
  have h0 : 0 < 2 := by decide
  have ht := tail_fixed h0 ha
  have ht' := tail_fixed h0 hb
  have hs (z : ℂ) : pN 2 (z • s2) = z • s2 := by rw [map_smul,s2,s_fixed]
  have he := pack_parity (s_smul_even x) (s_smul_even y)
  have ho := pack_parity (z := -1) (a := tail2 a) (b := tail2 b)
    (by simpa only [neg_one_mul] using odd_two ht (tail_perp h0 a))
    (by simpa only [neg_one_mul] using odd_two ht' (tail_perp h0 b))
  simp only [one_mul] at he
  simp only [neg_one_mul] at ho
  obtain ⟨hp,hq⟩ := parity_perp he ho
  have hw := shell_dw (by decide) (pack_shell (by decide) (hs x) (hs y))
  have hw' := shell_dw (by decide) (pack_shell (by decide) ht ht')
  rw [split_pack,dist_add hw hw',timesD_pair hw,hq,Complex.zero_re,
    add_sq_of_orth hp]
  linarith only [scalar_distance x y,p_distance ht ht' (tail_perp h0 a) (tail_perp h0 b)]

end
end AtomicIonization.Unconditional
