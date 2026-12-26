module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Create
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGround
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7KernelBound

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



theorem swapTri_alt_iff (v : TriH) : alt v ↔ swapTri (v3 v) = -v3 v := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h, swapTri_ae (v3 v), Lp.coeFn_neg (v3 v)] with x hx hy hz
    exact hy.trans (hx.trans hz.symm)
  intro h
  filter_upwards [swapTri_ae (v3 v), Lp.coeFn_neg (v3 v)] with x hx hy
  rw [h] at hx
  exact hx.symm.trans hy

theorem v3_sub (u v : TriH) : v3 (u - v) = v3 u - v3 v := rfl
theorem v3_add (u v : TriH) : v3 (u + v) = v3 u + v3 v := rfl
theorem v3_smul (c : ℂ) (u : TriH) : v3 (c • u) = c • v3 u := rfl
theorem v3_neg (u : TriH) : v3 (-u) = -v3 u := rfl
theorem v3_zero : v3 0 = 0 := rfl
theorem v3_injective : Function.Injective v3 := weakGraphValue_injective _

theorem alt.sub {v w : TriH} (hv : alt v) (hw : alt w) : alt (v - w) := by
  rw [swapTri_alt_iff,v3_sub,map_sub,(swapTri_alt_iff v).mp hv,(swapTri_alt_iff w).mp hw]
  abel

theorem perpZ.fixed {Z : ℝ} {g : Orb} (hg : perpZ Z g) : Q₀Z Z g = g := by
  rw [Q₀Z_apply, show ⟪hyd1s Z,g⟫_ℂ = 0 from hg, zero_smul, sub_zero]

theorem remOrth.inner {Z : ℕ} {u : H1} {η : TriH} (h : remOrth Z u η)
    {g : Orb} (hg : perpZ Z g) : ⟪createL u g,v3 η⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← hg.fixed, Q₀Z_selfAdjoint]
  change ⟪g,Q₀Z Z (takeCore u (v3 η))⟫_ℂ = 0
  rw [h.2,inner_zero_right]

theorem remOrth.direct {Z : ℕ} {u : H1} {η : TriH} (h : remOrth Z u η)
    {g : Orb} (hg : perpZ Z g) : ⟪directL (HeSpatial.val u) g,v3 η⟫_ℂ = 0 := by
  have he : ⟪g,takeCore u (v3 η)⟫_ℂ = 0 := by
    rw [takeCore,ContinuousLinearMap.adjoint_inner_right,h.inner hg]
  rw [takeCore_alt u h.1,inner_smul_right,ContinuousLinearMap.adjoint_inner_right] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

theorem tri_decompose_of_bound (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1}
    (h : CoreBound Z u φ) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hb : ∀ f : Orb, perpZ Z f → ‖Q₀Z Z (γ φ f)‖ ≤ c * ‖f‖)
    (ψ : TriH) (hψ : alt ψ) :
    ∃! f : OrbH, perpZ Z (v1 f) ∧ remOrth Z u (ψ - addUp u f) := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  let a := takeCore u (v3 ψ)
  let T : Orb → Orb := fun x => Q₀Z Z (a + γ φ (Q₀Z Z x))
  have ht : ContractingWith ⟨c,hc⟩ T := by
    refine ⟨by exact_mod_cast hc',lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
    change dist (T x) (T y) ≤ c * dist x y
    rw [dist_eq_norm,dist_eq_norm]
    unfold T
    rw [← map_sub,add_sub_add_left_eq_sub,← map_sub,← map_sub]
    exact (hb _ (Q₀Z_perp hz _)).trans (mul_le_mul_of_nonneg_left (Q₀Z_le hz _) hc)
  let x := ContractingWith.fixedPoint T ht
  have hx : T x = x := ht.fixedPoint_isFixedPt
  have hp : perpZ Z x := hx ▸ (show perpZ Z (T x) from Q₀Z_perp hz _)
  have he : Q₀Z Z (a + γ φ x) = x := by
    unfold T at hx
    rwa [hp.fixed] at hx
  obtain ⟨y,hy⟩ := takeCore_weak u hψ
  obtain ⟨k,hk⟩ := (kernel_smoothing Z φ u h x).2
  obtain ⟨e,he',_⟩ := orb_1s_weak_nat Z hZ
  let f := y + k - ⟪hyd1s Z,a + γ φ x⟫_ℂ • e
  have hf : v1 f = x := by
    change v1 y + v1 k - ⟪hyd1s Z,a + γ φ x⟫_ℂ • v1 e = x
    rw [hy,hk,he']
    exact he
  have aux (g : OrbH) (hg : perpZ Z (v1 g)) :
      Q₀Z Z (takeCore u (v3 (ψ - addUp u g))) = T (v1 g) - v1 g := by
    rw [v3_sub,addUp_val,map_sub,create_gram Z φ u h,sub_sub_eq_add_sub,map_sub]
    unfold T a
    rw [hg.fixed]
  refine ⟨f,⟨hf.symm ▸ hp,hψ.sub (addUp_alt u f),?_⟩,?_⟩
  · rw [aux f (by rwa [hf]),hf,hx,sub_self]
  rintro g ⟨hg,_,hr⟩
  rw [aux g hg,sub_eq_zero] at hr
  apply weakGraphValue_injective spaceDirections
  exact (ht.fixedPoint_unique' hr hx).trans hf.symm

theorem tri_decompose (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1}
    (h : CoreBound Z u φ) (hc : 1 - pairMass Z φ < 1) (ψ : TriH) (hψ : alt ψ) :
    ∃! f : OrbH, perpZ Z (v1 f) ∧ remOrth Z u (ψ - addUp u f) := by
  have ht : 0 ≤ waveMass (residualZ Z φ) := integral_nonneg fun _ => by positivity
  exact tri_decompose_of_bound Z hZ h (ht.trans (residualZ_bounds Z hZ h).1) hc
    (fun f hf => (kernel_pairMass_bound Z hZ h f hf).2) ψ hψ

theorem core_valence (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1}
    (h : CoreBound Z u φ) (hc : 1 - pairMass Z φ < 1) (ψ : TriH) (hψ : alt ψ) :
    ∃ (f : OrbH) (η : TriH), perpZ Z (v1 f) ∧ remOrth Z u η ∧ ψ = addUp u f + η := by
  obtain ⟨f,⟨hf,hr⟩,_⟩ := tri_decompose Z hZ h hc ψ hψ
  exact ⟨f,_,hf,hr,(add_sub_cancel _ _).symm⟩


theorem core_valence_two {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    (ht : heProjectedOccupancy φ < 19 / 400) (ψ : TriH) (hψ : alt ψ) :
    ∃ (f : OrbH) (η : TriH), perpZ 2 (v1 f) ∧ remOrth 2 u η ∧ ψ = addUp u f + η := by
  simpa only [Nat.cast_ofNat] using core_valence 2 (by decide) h
    (by linarith only [he_pairMass_bound h,ht]) ψ hψ

theorem core_valence_three {φ : Wave} {u : H1} (h : CoreBound 3 u φ)
    (hm : 0 < pairMass 3 φ) (ψ : TriH) (hψ : alt ψ) :
    ∃ (f : OrbH) (η : TriH), perpZ 3 (v1 f) ∧ remOrth 3 u η ∧ ψ = addUp u f + η := by
  simpa only [Nat.cast_ofNat] using core_valence 3 (by decide) h
    (by linarith only [hm]) ψ hψ

end
end AtomicIonization.Unconditional
