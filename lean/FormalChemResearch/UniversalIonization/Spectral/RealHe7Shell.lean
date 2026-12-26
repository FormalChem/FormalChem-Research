module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGap
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Channels

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

namespace HeShell
open HydrogenAngular

abbrev Idx (n : ℕ) := ↥(below n)
abbrev sLab : Label := ⟨0,0⟩
def sIdx (n : ℕ) (hn : 0 < n) : Idx n := ⟨sLab,(mem_below _ _).mpr hn⟩
theorem deg {n : ℕ} (a : Idx n) : a.val.1 < n := (mem_below _ _).mp a.property

def basisOrb (n : ℕ) (a : Idx n) : Orb :=
  hydrogenL2 (by norm_num : (0:ℝ) < 2) ⟨(n,a.val),deg a⟩

theorem basis_ae {n : ℕ} (a : Idx n) : (basisOrb n a : Space → ℂ) =ᵐ[volume]
    scaledHydrogenOrbital 2 n a.val :=
  (scaledHydrogenOrbital_mem (by norm_num : (0:ℝ) < 2) (deg a)).coeFn_toLp

theorem basis_inner {n m : ℕ} (a : Idx n) (b : Idx m) :
    ⟪basisOrb n a,basisOrb m b⟫_ℂ = if n = m ∧ a.val = b.val then 1 else 0 := by
  rw [basisOrb,basisOrb,orthonormal_iff_ite.mp (hydrogenL2_orthonormal _)]
  simp only [Subtype.ext_iff,Prod.ext_iff]

theorem basis_same {n : ℕ} (a b : Idx n) :
    ⟪basisOrb n a,basisOrb n b⟫_ℂ = if a = b then 1 else 0 := by
  rw [basis_inner]
  simp only [true_and,Subtype.ext_iff]

theorem basis_norm {n : ℕ} (a : Idx n) : ‖basisOrb n a‖ ^ 2 = 1 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),basis_same,ite_eq_left rfl]
  rfl

theorem e_norm : ‖e0‖ ^ 2 = 1 := hyd1s_two ▸ hyd1s_norm_sq (by norm_num : (0:ℝ) < 2)

theorem e_phase : ∃ z : ℂ, ‖z‖ ^ 2 = 1 ∧ basisOrb 1 (sIdx 1 one_pos) = z • e0 := by
  obtain ⟨z,hz,h⟩ := OrbGap.ground_phase (by norm_num : (0:ℝ) < 2)
  refine ⟨z,hz,?_⟩
  rw [← hyd1s_two]
  apply Lp.ext
  refine (basis_ae _).trans (h.trans ?_)
  filter_upwards [hyd1s_ae (by norm_num : (0:ℝ) < 2),Lp.coeFn_smul z (hyd1s 2)] with x he hs
  rw [hs,Pi.smul_apply,he,smul_eq_mul]

theorem s_unique {n : ℕ} (hn : 0 < n) (a : Idx n) (ha : a.val.1 = 0) :
    a = sIdx n hn := by
  rcases a with ⟨⟨l,i⟩,h⟩
  change l = 0 at ha
  subst l
  apply Subtype.ext
  exact congrArg (Sigma.mk (β := fun k => Fin (2*k+1)) 0) (by apply Fin.ext; change i.val = 0; have ht := i.isLt; omega)

theorem one_univ : (Finset.univ : Finset (Idx 1)) = {sIdx 1 one_pos} := by
  ext a
  have hd := deg a
  simp [s_unique one_pos a (by omega)]

end HeShell
open HeShell

def pN (n : ℕ) : Orb →L[ℂ] Orb :=
  ∑ a : Idx n, (innerSL ℂ (basisOrb n a)).smulRight (basisOrb n a)

namespace HeShell
variable {n m : ℕ}

theorem pN_eq (n : ℕ) (f : Orb) :
    pN n f = ∑ a : Idx n, ⟪basisOrb n a,f⟫_ℂ • basisOrb n a := by
  simp [pN]

theorem pN_inner (a : Idx n) (f : Orb) :
    ⟪basisOrb n a,pN n f⟫_ℂ = ⟪basisOrb n a,f⟫_ℂ := by
  simp [pN_eq, inner_sum, inner_smul_right, basis_same]

theorem pN_idem (n : ℕ) (f : Orb) : pN n (pN n f) = pN n f := by
  rw [pN_eq]
  simp_rw [pN_inner]
  exact (pN_eq n f).symm

theorem pN_left (n : ℕ) (f g : Orb) : ⟪pN n f,g⟫_ℂ = ⟪f,pN n g⟫_ℂ := by
  simp only [pN_eq,sum_inner,inner_sum,inner_smul_left,inner_smul_right,inner_conj_symm,
    mul_comm]

theorem pN_self (n : ℕ) (f : Orb) : ⟪pN n f,f⟫_ℂ = (‖pN n f‖ ^ 2 : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pN n f)
  rw [pN_left n f (pN n f),pN_idem,← pN_left] at h
  exact h

theorem pN_sq (n : ℕ) (f : Orb) :
    ‖pN n f‖ ^ 2 = ∑ a : Idx n, ‖⟪basisOrb n a,f⟫_ℂ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← pN_self,pN_eq,sum_inner]
  simp only [inner_smul_left,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

theorem proj_orth (hne : n ≠ m) (f g : Orb) : ⟪pN n f,pN m g⟫_ℂ = 0 := by
  simp [pN_eq,sum_inner,inner_sum,inner_smul_left,inner_smul_right,basis_inner,hne]

theorem pN_one (f : Orb) : pN 1 f = ⟪e0,f⟫_ℂ • e0 := by
  obtain ⟨z,hz,h⟩ := e_phase
  rw [pN_eq,one_univ,Finset.sum_singleton,h,inner_smul_left,smul_smul,mul_right_comm,
    Complex.conj_mul',← Complex.ofReal_pow,hz,Complex.ofReal_one,one_mul]

theorem perp_e (hn : 2 ≤ n) (f : Orb) : ⟪e0,pN n f⟫_ℂ = 0 := by
  have h := proj_orth (show 1 ≠ n by omega) e0 f
  rwa [pN_one,he_inner_one e_norm,one_smul] at h

def axes (b : Bool) : P ≃L[ℝ] X := if b then pairJoin else pairFlip

theorem axes_mp (b : Bool) : MeasurePreserving (axes b) := by
  cases b
  · exact pairFlip_mp
  · exact pairJoin_mp

theorem split_mp (b : Bool) : MeasurePreserving (axes b).symm :=
  MeasurePreserving.symm (axes b).toHomeomorph.toMeasurableEquiv (axes_mp b)

theorem tens_mem (b : Bool) (f g : Orb) :
    MemLp (fun x => f ((axes b).symm x).1 * g ((axes b).symm x).2) 2 :=
  (OAI.Coulomb.tensorPair_memLp (Lp.memLp f) (Lp.memLp g)).comp_measurePreserving (split_mp b)

def tens (b : Bool) (f g : Orb) : PairL := (tens_mem b f g).toLp _

theorem tens_ae (b : Bool) (f g : Orb) :
    ∀ᵐ x, tens b f g x = f ((axes b).symm x).1 * g ((axes b).symm x).2 :=
  (tens_mem b f g).coeFn_toLp

theorem tens_flip (b : Bool) (f g : Orb) : tens (!b) f g = tens b g f := by
  apply Lp.ext
  filter_upwards [tens_ae (!b) f g,tens_ae b g f] with x hx hy
  rw [hx,hy,mul_comm]
  cases b <;> rfl

theorem tens_inner (b : Bool) (f g u v : Orb) :
    ⟪tens b f g,tens b u v⟫_ℂ = ⟪f,u⟫_ℂ * ⟪g,v⟫_ℂ := by
  rw [tens,tens,OAI.Coulomb.inner_toLp_complex,← (axes_mp b).integral_comp
    (axes b).toHomeomorph.measurableEmbedding,orb_inner,orb_inner,
    ← integral_prod_mul (fun x => star (f x)*u x) (fun y => star (g y)*v y)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [ContinuousLinearEquiv.symm_apply_apply,star_mul]
  ring

theorem tens_sq (b : Bool) (f g : Orb) : ‖tens b f g‖ ^ 2 = ‖f‖^2 * ‖g‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),tens_inner]
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  rfl

theorem pair_inner (u v : PairL) : ⟪u,v⟫_ℂ = ∫ x, star (u x) * v x := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,Complex.star_def,mul_comm]

theorem fiber_mem (b : Bool) (f : Orb) (u : PairL) :
    MemLp (fun y => ∫ x, star (f x) * u (axes b (x,y))) 2 :=
  by
    have h := OAI.Coulomb.fiberContract_memLp (Lp.memLp f)
      ((Lp.memLp u).comp_measurePreserving (axes_mp (!b)))
    unfold OAI.Coulomb.fiberContract at h
    cases b <;> exact h

def fibre (b : Bool) (f : Orb) (u : PairL) : Orb := (fiber_mem b f u).toLp _

theorem fibre_ae (b : Bool) (f : Orb) (u : PairL) :
    ∀ᵐ y, fibre b f u y = ∫ x, star (f x) * u (axes b (x,y)) :=
  (fiber_mem b f u).coeFn_toLp

theorem pairing (b : Bool) (f g : Orb) (u : PairL) :
    ⟪tens b f g,u⟫_ℂ = ⟪g,fibre b f u⟫_ℂ := by
  rw [show tens b f g = tens (!b) g f from (tens_flip b g f).symm,pair_inner]
  have h := OAI.Coulomb.integral_tensorPair (Lp.memLp g) (Lp.memLp f)
    ((Lp.memLp u).comp_measurePreserving (axes_mp (!b)))
  rw [← (axes_mp (!b)).integral_comp (axes (!b)).toHomeomorph.measurableEmbedding]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [(axes_mp (!b)).quasiMeasurePreserving.ae (tens_ae (!b) g f)] with p hp
    rw [hp,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [orb_inner]
  apply integral_congr_ae
  filter_upwards [fibre_ae b f u] with y hy
  rw [hy]
  cases b <;> rfl

def put (b : Bool) (f : Orb) : Orb →L[ℂ] PairL := by
  let T : Orb →ₗ[ℂ] PairL :=
    { toFun := tens b f
      map_add' := by
        intro g h
        apply ext_inner_right ℂ
        intro u
        rw [inner_add_left,pairing,pairing,pairing,inner_add_left]
      map_smul' := by
        intro z g
        apply ext_inner_right ℂ
        intro u
        simp only [RingHom.id_apply,inner_smul_left,pairing] }
  refine T.mkContinuous ‖f‖ fun g => le_of_sq_le_sq ?_ (by positivity)
  exact (tens_sq b f g).trans (mul_pow _ _ _).symm |>.le

def takeOrb (b : Bool) (f : Orb) : PairL →L[ℂ] Orb := (put b f).adjoint

theorem put_inner (b : Bool) (f g : Orb) (u : PairL) :
    ⟪put b f g,u⟫_ℂ = ⟪g,takeOrb b f u⟫_ℂ :=
  ((put b f).adjoint_inner_right _ _).symm

theorem take_eq (b : Bool) (f : Orb) (u : PairL) : takeOrb b f u = fibre b f u := by
  apply ext_inner_left ℂ
  intro g
  rw [← put_inner]
  exact pairing _ _ _ _

theorem put_eq (b : Bool) (f g : Orb) : put b f g = tens b f g := rfl

attribute [local irreducible] put tens pN takeOrb

theorem take_put (b : Bool) (f g h : Orb) :
    takeOrb b f (put b g h) = ⟪f,g⟫_ℂ • h := by
  apply ext_inner_left ℂ
  intro k
  rw [← put_inner,put_eq,put_eq,tens_inner,inner_smul_right]

theorem take_flip (b : Bool) (f g h : Orb) :
    takeOrb b f (put (!b) g h) = ⟪f,h⟫_ℂ • g := by
  rw [put_eq (!b),tens_flip,← put_eq,take_put]

theorem take_left (f g h : Orb) :
    takeOrb true f (put false g h) = ⟪f,h⟫_ℂ • g := take_flip true f g h

theorem take_right (f g h : Orb) :
    takeOrb false f (put true g h) = ⟪f,h⟫_ℂ • g := take_flip false f g h

theorem he_tens (b : Bool) : put b e0 e0 = he1sPairValue := by
  apply Lp.ext
  have he := he1sOrbital_mem.coeFn_toLp
  have hp : ∀ᵐ p : P, e0 p.1 = he1sOrbital p.1 ∧ e0 p.2 = he1sOrbital p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae he).and (Measure.quasiMeasurePreserving_snd.ae he)
  rw [put_eq]
  filter_upwards [tens_ae b e0 e0,he1sPair_mem.coeFn_toLp,
    (split_mp b).quasiMeasurePreserving.ae hp] with x hx hy hp'
  refine hx.trans (Eq.trans ?_ hy.symm)
  rw [hp'.1,hp'.2]
  cases b
  · exact mul_comm _ _
  · rfl

end HeShell

def pPair (n : ℕ) : PairL →L[ℂ] PairL :=
  (put true e0).comp ((pN n).comp (takeOrb true e0)) +
  (put false e0).comp ((pN n).comp (takeOrb false e0))

def shell (n : ℕ) (u : PairL) := pPair n u = u

namespace HeShell

def packPair (a b : Orb) := put true e0 a + put false e0 b

theorem pPair_eq (n : ℕ) (u : PairL) : pPair n u =
    packPair (pN n ((takeOrb true e0) u)) (pN n ((takeOrb false e0) u)) := rfl

attribute [local irreducible] pPair

theorem pack_inner {a b c d : Orb} (hc : ⟪e0,c⟫_ℂ = 0) (hd : ⟪e0,d⟫_ℂ = 0) :
    ⟪packPair a b,packPair c d⟫_ℂ = ⟪a,c⟫_ℂ + ⟪b,d⟫_ℂ := by
  rw [packPair,packPair,inner_add_left,put_inner,
    put_inner,map_add,map_add,take_put,take_put,
    take_left,take_right,he_inner_one e_norm,hc,hd]
  simp

theorem pack_sq {a b : Orb} (ha : ⟪e0,a⟫_ℂ = 0) (hb : ⟪e0,b⟫_ℂ = 0) :
    ‖packPair a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),pack_inner ha hb]
  simp only [RCLike.re_to_complex,Complex.add_re,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]

theorem pPair_sq {n : ℕ} (hn : 2 ≤ n) (u : PairL) :
    ‖pPair n u‖ ^ 2 = ‖pN n ((takeOrb true e0) u)‖ ^ 2 +
      ‖pN n ((takeOrb false e0) u)‖ ^ 2 :=
  by rw [pPair_eq,pack_sq (perp_e hn _) (perp_e hn _)]

theorem pack_shell {n : ℕ} (hn : 2 ≤ n) {a b : Orb}
    (ha : pN n a = a) (hb : pN n b = b) : shell n (packPair a b) := by
  have ea := perp_e hn a
  have eb := perp_e hn b
  rw [ha] at ea
  rw [hb] at eb
  have h1 : takeOrb true e0 (packPair a b) = a := by
    rw [packPair,map_add,take_put,take_left,he_inner_one e_norm,eb,one_smul,zero_smul,add_zero]
  have h2 : takeOrb false e0 (packPair a b) = b := by
    rw [packPair,map_add,take_right,take_put,he_inner_one e_norm,ea,one_smul,zero_smul,zero_add]
  rw [shell,pPair_eq,h1,h2,ha,hb]

theorem unpack {n : ℕ} {u : PairL} (h : shell n u) :
    ∃ a b, pN n a = a ∧ pN n b = b ∧ u = packPair a b :=
  ⟨_,_,pN_idem n ((takeOrb true e0) u),pN_idem n ((takeOrb false e0) u),
    (show pPair n u = u from h).symm.trans (pPair_eq _ _)⟩

theorem pair_orth {n m : ℕ} (hm : 2 ≤ m) (hne : n ≠ m) {u v : PairL}
    (hu : shell n u) (hv : shell m v) : ⟪u,v⟫_ℂ = 0 := by
  rw [← show pPair n u = u from hu,← show pPair m v = v from hv,pPair_eq,pPair_eq,
    pack_inner (perp_e hm _) (perp_e hm _),proj_orth hne,proj_orth hne,add_zero]

theorem shell_smul {n : ℕ} {u : PairL} (hu : shell n u) (z : ℂ) :
    shell n (z • u) := by rw [shell,map_smul,show pPair n u = u from hu]

end HeShell

theorem shell_projection : ∀ (n : ℕ), 2 ≤ n → n ≤ 3 → ∀ f : PairL,
    shell n (pPair n f) ∧ ⟪pPair n f,f⟫_ℂ = (‖pPair n f‖^2 : ℂ) := by
  intro n hn _ f
  constructor
  · rw [pPair_eq]
    exact pack_shell hn (pN_idem _ _) (pN_idem _ _)
  have h (b : Bool) : ⟪put b e0 (pN n (takeOrb b e0 f)),f⟫_ℂ =
      (‖pN n (takeOrb b e0 f)‖:ℂ)^2 := (put_inner _ _ _ _).trans (pN_self _ _)
  rw [← Complex.ofReal_pow,pPair_sq hn,pPair_eq,packPair,inner_add_left,h,h,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]

end
end AtomicIonization.Unconditional
