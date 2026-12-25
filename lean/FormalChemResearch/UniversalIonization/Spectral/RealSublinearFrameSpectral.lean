module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearSpinFrame
public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearOccRound

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory OAI.CoulombAtom
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι]

def combine (u : ι → Orbital) (c : ι → ℝ) : Orbital where
  f x := ∑ i, c i * (u i).f x
  df a x := ∑ i, c i * (u i).df a x

theorem combine_regular {u : ι → Orbital} (hu : ∀ i, Regular (u i)) (c : ι → ℝ) :
    Regular (combine u c) := by
  have h (i) := (hu i).scale (c i)
  simp only [Regular,combine,Complex.ofReal_sum]
  exact ⟨memLp_finsetSum _ (fun i _ => (h i).1),
    fun a => memLp_finsetSum _ (fun i _ => (h i).2.1 a),
    fun a => Occupation.sum_weak (fun i => (h i).1) (fun i => (h i).2.1 a)
      (fun i => (h i).2.2 a)⟩

theorem overlap_comm (f g : Space → ℝ) : overlap f g = overlap g f := by
  simp only [overlap,mul_comm]

theorem overlap_combine {u : ι → Orbital} (hu : ∀ i, Regular (u i))
    {f : Space → ℝ} (hf : MemLp f 2) (c : ι → ℝ) :
    overlap f (combine u c).f = ∑ i, c i * overlap f (u i).f := by
  have h (i) : Integrable (fun x => c i * (f x * (u i).f x)) :=
    (hf.integrable_mul (hu i).mem).const_mul _
  simp only [overlap,combine,Finset.mul_sum,mul_left_comm (f _) (c _)]
  rw [integral_finsetSum _ (fun i _ => h i)]
  simp only [integral_const_mul]

theorem orthogonal_sum_sq {A : Matrix ι ι ℝ}
    (ha : ∀ j k, ∑ i, A j i * A k i = if j = k then 1 else 0) (f : ι → ℝ) :
    ∑ i, (∑ j, A j i * f j)^2 = ∑ j, (f j)^2 := by
  have he (i) : (∑ j, A j i * f j)^2 =
      ∑ j, ∑ k, A j i * A k i * (f j * f k) := by
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ha,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,sq]

theorem diagonalize (u : ι → Orbital) (hu : ∀ i, Regular (u i)) (hb : Contractive u) :
    ∃ v : ι → Orbital, (∀ i, Regular (v i)) ∧ Contractive v ∧
      (∀ i j, i ≠ j → overlap (v i).f (v j).f = 0) ∧
      (∀ x, (∑ i, (v i).f x ^ 2) = ∑ i, (u i).f x ^ 2) ∧
      (∀ a x, (∑ i, (v i).df a x ^ 2) = ∑ i, (u i).df a x ^ 2) := by
  let M : Matrix ι ι ℝ := Matrix.of fun i j => overlap (u i).f (u j).f
  have hm : M.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simp only [M,Matrix.of_apply,star_trivial,overlap_comm (u j).f (u i).f]
  let A : Matrix ι ι ℝ := hm.eigenvectorUnitary.val
  have ha (j k) : ∑ i, A j i * A k i = if j = k then 1 else 0 := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B j k)
      (Unitary.coe_mul_star_self hm.eigenvectorUnitary)
    change (A * star A) j k = (1 : Matrix ι ι ℝ) j k at h
    simpa only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply] using h
  let v := fun i => combine u (fun j => A j i)
  have hv (i) : Regular (v i) := combine_regular hu _
  refine ⟨v,hv,?_,?_,fun x => orthogonal_sum_sq ha (fun i => (u i).f x),
    fun a x => orthogonal_sum_sq ha (fun i => (u i).df a x)⟩
  · intro f hf
    unfold v
    simp_rw [overlap_combine hu hf]
    exact (orthogonal_sum_sq ha (fun i => overlap f (u i).f)).trans_le (hb f hf)
  intro i j hij
  have he : (star A * M * A) i j = 0 := by
    have h := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change (star A * M * A) = _ at h
    rw [h,Matrix.diagonal_apply,ite_eq_right hij]
  rw [← he,Matrix.mul_apply,overlap_combine hu (hv i).mem]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [overlap_comm,overlap_combine hu (hu k).mem,Matrix.mul_apply,mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [M,Matrix.of_apply,Matrix.star_apply,star_trivial,overlap_comm (u k).f (u l).f]

theorem Contractive.mass_le_one {u : ι → Orbital} (hu : ∀ i, Regular (u i))
    (h : Contractive u) (i : ι) : mass (u i).f ≤ 1 := by
  have he := (Finset.single_le_sum (f := fun j => overlap (u i).f (u j).f ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h _ (hu i).mem)
  rw [show overlap (u i).f (u i).f = mass (u i).f by simp only [mass,overlap,sq]] at he
  nlinarith

theorem Regular.zero_gradient {u : Orbital} (hu : Regular u) (hz : mass u.f = 0)
    (a : Fin 3) : u.df a =ᵐ[volume] 0 := by
  have he : (fun x => (u.f x : ℂ)) =ᵐ[volume] 0 := by
    filter_upwards [mass_zero hu.mem hz] with x hx
    simp [hx]
  have h := (hu.2.2 a).congr_ae he Filter.EventuallyEq.rfl
  have h0 : IsWeakDerivative (spaceDirections a) 0 0 := by
    intro φ _ _
    simp
  filter_upwards [h.unique h0 (hu.2.1 a) MemLp.zero] with x hx
  simpa using hx

def unitOrb (u : Orbital) := scaleOrb (Real.sqrt (mass u.f))⁻¹ u

theorem unitOrb_regular {u : Orbital} (hu : Regular u) : Regular (unitOrb u) :=
  hu.scale _

theorem unitOrb_overlap {u v : Orbital} :
    overlap (unitOrb u).f (unitOrb v).f =
      (Real.sqrt (mass u.f))⁻¹ * (Real.sqrt (mass v.f))⁻¹ * overlap u.f v.f := by
  unfold overlap unitOrb scaleOrb
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp; ring)

theorem unitOrb_mass {u : Orbital} (hp : 0 < mass u.f) :
    overlap (unitOrb u).f (unitOrb u).f = 1 := by
  rw [unitOrb_overlap,← sq,inv_pow,Real.sq_sqrt hp.le,
    show overlap u.f u.f = mass u.f by simp only [overlap,mass,sq],inv_mul_cancel₀ hp.ne']

def frameDensity (u : Fin 2 → ι → Orbital) (x : Space) := ∑ s, ∑ i, (u s i).f x ^ 2
def frameGradient (u : Fin 2 → ι → Orbital) (a : Fin 3) (x : Space) :=
  ∑ s, ∑ i, (u s i).df a x ^ 2
def weightedDensity (u : ι → Orbital) (w : ι → ℝ) (x : Space) := ∑ i, w i * (u i).f x ^ 2
def weightedGradient (u : ι → Orbital) (w : ι → ℝ) (a : Fin 3) (x : Space) :=
  ∑ i, w i * (u i).df a x ^ 2

private theorem discard_zero (v : ι → Orbital) (f : ι → Space → ℝ)
    (h : ∀ i, mass (v i).f = 0 → f i =ᵐ[volume] 0) :
    ∀ᵐ x, (∑ i : {i // 0 < mass (v i).f},
      mass (v i.val).f * ((Real.sqrt (mass (v i.val).f))⁻¹ * f i.val x)^2) =
      ∑ i, (f i x)^2 := by
  have he (i) : ∀ᵐ x, ¬ 0 < mass (v i).f → f i x = 0 := by
    by_cases hp : 0 < mass (v i).f
    · exact ae_of_all _ fun _ hn => False.elim (hn hp)
    filter_upwards [h i (le_antisymm (not_lt.mp hp) (mass_nonneg _))] with x hx using fun _ => hx
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < mass (v i).f) (fun i => f i x ^ 2)]
  rw [Finset.sum_eq_zero (f := fun i : {i // ¬ 0 < mass (v i).f} => (f i.val x)^2)
    (fun i _ => by rw [hx i.val i.property]; simp),add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt i.property.le,← mul_assoc,
    mul_inv_cancel₀ i.property.ne',one_mul]

theorem spectral_frame (u : Fin 2 → ι → Orbital) (hu : ∀ s i, Regular (u s i))
    (hb : ∀ s, Contractive (u s)) :
    ∃ (κ : Type) (_ : Fintype κ) (v : κ → Orbital) (σ : κ → Fin 2) (w : κ → ℝ),
      (∀ i, Regular (v i)) ∧ spinON v σ ∧ (∀ i, w i ∈ Set.Ioc (0:ℝ) 1) ∧
      weightedDensity v w =ᵐ[volume] frameDensity u ∧
      (∀ a, weightedGradient v w a =ᵐ[volume] frameGradient u a) ∧
      (∑ i, w i) = ∫ x, frameDensity u x := by
  choose v hv hc ho hf hg using fun s => diagonalize (u s) (hu s) (hb s)
  let V := fun i : Fin 2 × ι => v i.1 i.2
  let κ := {i // 0 < mass (V i).f}
  let w := fun i : κ => mass (V i.val).f
  let U := fun i : κ => unitOrb (V i.val)
  have hr (i : κ) : Regular (U i) := unitOrb_regular (hv _ _)
  have hd : weightedDensity U w =ᵐ[volume] frameDensity u := by
    filter_upwards [discard_zero V (fun i => (V i).f)
      (fun _ => mass_zero (hv _ _).mem)] with x hx
    rw [Fintype.sum_prod_type] at hx
    exact hx.trans (Finset.sum_congr rfl fun s _ => hf s x)
  refine ⟨κ,inferInstance,U,fun i => i.val.1,w,hr,?_,fun i =>
    ⟨i.property,Contractive.mass_le_one (hv _) (hc _) _⟩,hd,?_,?_⟩
  · intro i j hij
    change overlap (unitOrb (V i.val)).f (unitOrb (V j.val)).f = _
    split
    next he => subst j; exact unitOrb_mass i.property
    next he =>
      have hne : i.val.2 ≠ j.val.2 := fun h => he (Subtype.ext (Prod.ext hij h))
      have h0 : overlap (V i.val).f (V j.val).f = 0 := by
        unfold V
        change i.val.1 = j.val.1 at hij
        rw [hij]
        exact ho _ _ _ hne
      rw [unitOrb_overlap,h0,mul_zero]
  · intro a
    filter_upwards [discard_zero V (fun i => (V i).df a)
      (fun _ hz => (hv _ _).zero_gradient hz a)] with x hx
    rw [Fintype.sum_prod_type] at hx
    exact hx.trans (Finset.sum_congr rfl fun s _ => hg s a x)
  rw [← integral_congr_ae hd]
  unfold weightedDensity
  rw [integral_finsetSum _ (fun i _ => (hr i).mem.integrable_sq.const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  have h : mass (U i).f = 1 := by
    simpa only [mass,overlap,sq,U] using unitOrb_mass (u := V i.val) i.property
  exact (congrArg (w i * ·) h).trans (mul_one _ ) |>.symm

end
end AtomicIonization.Unconditional.Slater
