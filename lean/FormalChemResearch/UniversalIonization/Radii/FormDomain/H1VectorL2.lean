module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.FieldAnalysis.FermionicCoefficients
public import FormalChemResearch.UniversalIonization.Radii.FormDomain.WeakFourierDerivative

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/FormDomain/H1VectorL2.lean (Apache-2.0). Imports narrowed. -/




namespace OAI

section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff BigOperators
noncomputable section
namespace Coulomb
namespace H1Vector
variable {n:ℕ}
def valueL2 (u:H1Vector n) (s:Spins n) : Lp ℂ 2 (volume:Measure (Configuration n)) :=
  (u.value_L2 s).toLp (u.value s)
def gradientL2 (u:H1Vector n) (s:Spins n) (a:Fin n × Fin 3) : Lp ℂ 2 (volume:Measure (Configuration n)) :=
  (u.partial_L2 s a).toLp (u.gradient s a)
lemma valueL2_ae (u:H1Vector n) (s:Spins n) : (u.valueL2 s:Configuration n → ℂ)=ᵐ[volume]u.value s :=
  (u.value_L2 s).coeFn_toLp
lemma gradientL2_ae (u:H1Vector n) (s:Spins n) (a:Fin n × Fin 3) :
    (u.gradientL2 s a:Configuration n → ℂ)=ᵐ[volume]u.gradient s a :=
  (u.partial_L2 s a).coeFn_toLp
lemma mass_eq_norm (u:H1Vector n) : mass u=∑ s,‖u.valueL2 s‖^2 := by
  apply Finset.sum_congr rfl
  intro s _
  rw [l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [u.valueL2_ae s] with x hx
  rw [hx]
lemma kinetic_eq_norm (u:H1Vector n) : kinetic u=(1/2:ℝ)*∑ s,∑ a,‖u.gradientL2 s a‖^2 := by
  unfold kinetic
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  rw [l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [u.gradientL2_ae s a] with x hx
  rw [hx]
lemma weak_partial_L2 (u:H1Vector n) (s:Spins n) (a:Fin n × Fin 3)
    (φ:Configuration n → ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    (∫ x,(fderiv ℝ φ x (EuclideanSpace.single a 1):ℂ)*u.valueL2 s x)=
      -(∫ x,(φ x:ℂ)*u.gradientL2 s a x) := by
  have h1:(∫ x,(fderiv ℝ φ x (EuclideanSpace.single a 1):ℂ)*u.valueL2 s x)=
      ∫ x,u.value s x*(fderiv ℝ φ x (EuclideanSpace.single a 1):ℂ) := by
    apply integral_congr_ae
    filter_upwards [u.valueL2_ae s] with x hx
    rw [hx,mul_comm]
  have h2:(∫ x,(φ x:ℂ)*u.gradientL2 s a x)=∫ x,u.gradient s a x*(φ x:ℂ) := by
    apply integral_congr_ae
    filter_upwards [u.gradientL2_ae s a] with x hx
    rw [hx,mul_comm]
  rw [h1,h2]
  exact u.weak_partial s a φ hφ hc

def ofL2 (v:Spins n → Lp ℂ 2 (volume:Measure (Configuration n)))
    (g:Spins n → (Fin n × Fin 3) → Lp ℂ 2 (volume:Measure (Configuration n)))
    (hw:∀ s a (φ:Configuration n → ℝ),ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x,(fderiv ℝ φ x (EuclideanSpace.single a 1):ℂ)*v s x)=-(∫ x,(φ x:ℂ)*g s a x)) : H1Vector n where
  value:=fun s => v s
  gradient:=fun s a => g s a
  value_L2:=fun s => Lp.memLp (v s)
  partial_L2:=fun s a => Lp.memLp (g s a)
  weak_partial:=by
    intro s a φ hφ hc
    simpa only [mul_comm] using hw s a φ hφ hc
lemma ofL2_valueL2 (v:Spins n → Lp ℂ 2 (volume:Measure (Configuration n)))
    (g:Spins n → (Fin n × Fin 3) → Lp ℂ 2 (volume:Measure (Configuration n))) hw (s:Spins n) :
    (ofL2 v g hw).valueL2 s=v s := by
  apply Lp.ext
  exact (Lp.memLp (v s)).coeFn_toLp
lemma ofL2_gradientL2 (v:Spins n → Lp ℂ 2 (volume:Measure (Configuration n)))
    (g:Spins n → (Fin n × Fin 3) → Lp ℂ 2 (volume:Measure (Configuration n))) hw (s:Spins n) (a:Fin n × Fin 3) :
    (ofL2 v g hw).gradientL2 s a=g s a := by
  apply Lp.ext
  exact (Lp.memLp (g s a)).coeFn_toLp
end H1Vector

lemma antisymmetric_iff_valueL2 {n:ℕ} (u:H1Vector n) : Antisymmetric u ↔
    ∀ (p:Equiv.Perm (Fin n)) (s:Spins n),
      Lp.compMeasurePreservingₗᵢ ℂ (permute p) (permute_measurePreserving p) (u.valueL2 (s ∘ p))=
        ((p.sign:ℤ):ℂ) • u.valueL2 s := by
  constructor
  · intro ha p s
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (u.valueL2 (s ∘ p)) (permute_measurePreserving p),
      (permute_measurePreserving p).quasiMeasurePreserving.ae (u.valueL2_ae (s ∘ p)),
      Lp.coeFn_smul ((p.sign:ℤ):ℂ) (u.valueL2 s),u.valueL2_ae s,ha p s] with x h1 h2 h3 h4 h5
    change Lp.compMeasurePreserving (permute p) (permute_measurePreserving p) (u.valueL2 (s ∘ p)) x = _
    rw [h1,h3]
    change u.valueL2 (s ∘ p) (permute p x) = ((p.sign:ℤ):ℂ) * u.valueL2 s x
    rw [h2,h4]
    exact h5
  · intro ha p s
    have he:=Lp.ext_iff.mp (ha p s)
    filter_upwards [he,Lp.coeFn_compMeasurePreserving (u.valueL2 (s ∘ p)) (permute_measurePreserving p),
      (permute_measurePreserving p).quasiMeasurePreserving.ae (u.valueL2_ae (s ∘ p)),
      Lp.coeFn_smul ((p.sign:ℤ):ℂ) (u.valueL2 s),u.valueL2_ae s] with x he h1 h2 h3 h4
    change Lp.compMeasurePreserving (permute p) (permute_measurePreserving p) (u.valueL2 (s ∘ p)) x = _ at he
    rw [h1,h3] at he
    change u.valueL2 (s ∘ p) (permute p x) = ((p.sign:ℤ):ℂ) * u.valueL2 s x at he
    rwa [h2,h4] at he

lemma antisymmetric_strong_limit {n:ℕ} (u:ℕ → H1Vector n) (v:H1Vector n)
    (ha:∀ k,Antisymmetric (u k))
    (hv:∀ s,Tendsto (fun k => (u k).valueL2 s) atTop (𝓝 (v.valueL2 s))) : Antisymmetric v := by
  rw [antisymmetric_iff_valueL2]
  intro p s
  have h1:=((Lp.compMeasurePreservingₗᵢ ℂ (permute p) (permute_measurePreserving p)).continuous.tendsto
    (v.valueL2 (s ∘ p))).comp (hv (s ∘ p))
  have h2:=(hv s).const_smul (((p.sign:ℤ):ℂ))
  exact tendsto_nhds_unique h1 (by
    convert h2 using 1
    apply funext
    intro k
    exact (antisymmetric_iff_valueL2 (u k)).mp (ha k) p s)
end Coulomb
end

end
section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators ContDiff
noncomputable section
namespace Coulomb
lemma memlp_real_inner_integrable {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {f g:X → ℂ} (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) : Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine (hf.norm.integrable_sq.add hg.norm.integrable_sq).mono' (f := fun x => inner ℝ (f x) (g x))
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    have hb:=norm_inner_le_norm (𝕜:=ℝ) (f x) (g x)
    have hs:=sq_nonneg (‖f x‖-‖g x‖)
    change ‖inner ℝ (f x) (g x)‖ ≤ ‖f x‖^2+‖g x‖^2
    nlinarith [sq_nonneg ‖f x‖,sq_nonneg ‖g x‖]
end Coulomb
end

end

end OAI
