import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIntegrals
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.FormDomain.Form
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Atom
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.LiGe6

namespace W4Ionization.Unconditional

open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open SecondPeriod.SlaterTrials LithiumDianion
noncomputable section
set_option maxHeartbeats 800000

private def a : ℚ := 27 / 10
private def b : ℚ := 7 / 10
private def c : ℝ := projection a b
private theorem ha : 0 < a := by norm_num [a]
private theorem hb : 0 < b := by norm_num [b]

def li1s (x : Space) : ℝ := radialPrimitive 0 a ‖x‖
def li2s (x : Space) : ℝ := radialPrimitive 1 b ‖x‖ - c * li1s x

private def du (x : Space) : ℝ := radialSlope 0 a ‖x‖
private def dv (x : Space) : ℝ := radialSlope 1 b ‖x‖ - c * du x

private def single (k : ℕ) (t : ℝ) : FormVector 1 where
  value _ x := slaterOrbital k t (x 0)
  gradient _ _ d x := slaterGradient k t d (x 0)

private theorem single_sobolev (k : ℕ) {t : ℝ} (ht : 0 < t) :
    SobolevVector (single k t) := by
  let e : Configuration 1 ≃L[ℝ] Space := ContinuousLinearEquiv.piUnique ℝ (fun _ => Space)
  have he : MeasurePreserving e := volume_preserving_piUnique (fun _ : Fin 1 => Space)
  refine ⟨fun _ => (slater_memLp k ht).comp_measurePreserving he,
    fun _ _ d => (slaterGradient_memLp k ht d).comp_measurePreserving he, ?_⟩
  intro s i d
  have hd : e (direction i d) = EuclideanSpace.single d 1 := by
    change direction i d 0 = _
    fin_cases i
    simp [direction]
  exact (slater_weakDerivative k ht d).pullback e he hd

private def diffForm {N : ℕ} (f g : FormVector N) : FormVector N :=
  sumForm (fun i : Fin 2 => if i = 0 then f else scaleForm (-1) g)

private theorem diff_sobolev {N : ℕ} {f g : FormVector N}
    (hf : SobolevVector f) (hg : SobolevVector g) : SobolevVector (diffForm f g) := by
  apply SobolevVector.sum
  intro i
  split
  · exact hf
  · exact hg.scale _

private def core := single 0 a
private def valence := diffForm (single 1 b) (scaleForm c core)
private def spatial := tensorForm
  (diffForm (tensorForm valence core) (tensorForm core valence)) core

private theorem spatial_sobolev : SobolevVector spatial := by
  have hu : SobolevVector core := single_sobolev 0 (by exact_mod_cast ha)
  have hv : SobolevVector valence :=
    diff_sobolev (single_sobolev 1 (by exact_mod_cast hb)) (hu.scale _)
  exact (diff_sobolev (hv.tensor hu) (hu.tensor hv)).tensor hu

private def up (i : Fin 2) : ℝ := if i = 0 then 1 else 0
private def down (i : Fin 2) : ℝ := if i = 1 then 1 else 0
private def spin (s : Spins 3) := up (s 0) * up (s 1) * down (s 2)

private def seed : FormVector 3 where
  value s := (scaleForm (spin s) spatial).value s
  gradient s := (scaleForm (spin s) spatial).gradient s

private theorem seed_sobolev : SobolevVector seed := by
  have h (s : Spins 3) := spatial_sobolev.scale (spin s)
  exact ⟨fun s => (h s).1 s, fun s => (h s).2.1 s, fun s => (h s).2.2 s⟩

private def minor (f g : Space → ℝ) (x y : Space) := g x * li1s y - f x * li2s y
private def amplitude (x : Configuration 3) := minor li1s li2s (x 0) (x 1) * li1s (x 2)

private theorem left₀ : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = 0 := rfl
private theorem right₀ : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = 1 := rfl
private theorem left₁ : finSumFinEquiv (m := 2) (n := 1) (Sum.inl 0) = 0 := rfl
private theorem left₂ : finSumFinEquiv (m := 2) (n := 1) (Sum.inl 1) = 1 := rfl
private theorem right₁ : finSumFinEquiv (m := 2) (n := 1) (Sum.inr 0) = 2 := rfl

private theorem seed_value (s : Spins 3) (x : Configuration 3) :
    seed.value s x = ↑(spin s * amplitude x) := by
  simp [seed, spatial, diffForm, sumForm, Fin.sum_univ_two, scaleForm, tensorForm, valence,
    core, single, slaterOrbital, amplitude, minor, li1s, li2s, leftList, rightList,
    left₀, right₀, left₁, left₂, right₁]
  ring_nf
  simp

/-- The three columns are 1s spin up, 1s spin down and projected 2s spin up. -/
def liSlaterMatrix (s : Spins 3) (x : Configuration 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![up (s i) * li1s (x i), down (s i) * li1s (x i),
    up (s i) * li2s (x i)]

/-- Unnormalized Slater determinant with two 1s electrons and one 2s electron. -/
def liSlater : FormVector 3 := wedgeForm seed

theorem liSlater_value (s : Spins 3) (x : Configuration 3) :
    liSlater.value s x = ↑(liSlaterMatrix s x).det := by
  have h₀ : insertionSwap (0 : Fin 3) = Equiv.swap 0 2 := rfl
  have h₁ : insertionSwap (1 : Fin 3) = Equiv.swap 1 2 := rfl
  have h₂ : insertionSwap (2 : Fin 3) = 1 := Equiv.swap_self _
  simp [liSlater, wedgeForm, sumForm, Fin.sum_univ_succ, insertionTerm_value, seed_value,
    h₀, h₁, h₂, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide),
    Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide), spin, amplitude, minor,
    Matrix.det_fin_three, liSlaterMatrix, Equiv.swap_apply_def]
  ring

theorem liSlater_sobolev : SobolevFermion liSlater := by
  have h : SobolevVector liSlater := SobolevVector.sum seed_sobolev.insertionTerm
  refine ⟨h.1, h.2.1, h.2.2, fun p s => Eventually.of_forall fun x => ?_⟩
  have he : liSlaterMatrix (s ∘ p) (x ∘ p) = (liSlaterMatrix s x).submatrix p id := rfl
  rw [liSlater_value, liSlater_value, he, Matrix.det_permute]
  push_cast
  rfl

private def active : Spins 3 := ![0, 0, 1]

private theorem spin_ne {s : Spins 3} (hs : s ≠ active) : spin s = 0 := by
  have h : ¬ (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 1) := by
    rintro ⟨h₀,h₁,h₂⟩
    exact hs (by funext i; fin_cases i <;> simp [active, h₀, h₁, h₂])
  unfold spin up down
  split_ifs <;> simp_all

private theorem disjoint : FormsDisjoint (insertionTerm seed) := by
  have h (i j : Fin 3) (hne : i ≠ j) (s : Spins 3) :
      spin (s ∘ insertionSwap i) = 0 ∨ spin (s ∘ insertionSwap j) = 0 := by
    by_cases hi : s ∘ insertionSwap i = active
    · right
      apply spin_ne
      intro hj
      have he : ∀ k l : Fin 3, active (insertionSwap k l) = 1 ↔ l = k := by decide
      have hj' := congrFun hj (Fin.last 2)
      simp only [Function.comp_apply, insertionSwap_last] at hj'
      have hi' := congrFun hi (insertionSwap i j)
      simp only [Function.comp_apply, insertionSwap, Equiv.swap_apply_self] at hi'
      exact hne ((he i j).mp (hi'.symm.trans hj')).symm
    · exact Or.inl (spin_ne hi)
  constructor
  · intro i j hij s x
    rcases h i j hij s with hi | hj <;>
      simp [insertionTerm, reindexForm, scaleForm, seed, insertionSwap_symm, *]
  · intro i j hij s k d x
    rcases h i j hij s with hi | hj <;>
      simp [insertionTerm, reindexForm, scaleForm, seed, insertionSwap_symm, *]

private theorem spin_norm : ∑ s : Spins 3, spin s ^ 2 = 1 := by
  rw [Finset.sum_eq_single active]
  · simp [spin, up, down, active]
  · intro s _ hs
    rw [spin_ne hs, zero_pow (by decide)]
  · simp

private def slope (i : Fin 3) (x : Configuration 3) : ℝ :=
  if i = 0 then minor du dv (x 0) (x 1) * li1s (x 2)
  else if i = 1 then -minor du dv (x 1) (x 0) * li1s (x 2)
  else minor li1s li2s (x 0) (x 1) * du (x 2)

private theorem seed_gradient (s : Spins 3) (i d : Fin 3) (x : Configuration 3) :
    seed.gradient s i d x = ↑(spin s * slope i x * (x i d / ‖x i‖)) := by
  have e₀ : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have e₁ : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have e₂ : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
  have f₀ : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have f₁ : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
  fin_cases i <;>
    simp [seed, spatial, diffForm, sumForm, Fin.sum_univ_two, scaleForm, tensorForm,
      valence, core, single, slaterOrbital, slaterGradient, slope, minor, li1s, li2s, du, dv,
      leftList, rightList, e₀, e₁, e₂, f₀, f₁, left₀, right₀, left₁, left₂, right₁] <;> ring

private theorem kinetic_integral (s : Spins 3) (i : Fin 3) :
    (∑ d, ∫ x, ‖seed.gradient s i d x‖ ^ 2) =
      spin s ^ 2 * ∫ x, slope i x ^ 2 := by
  rw [← integral_finsetSum _ (fun d _ => (seed_sobolev.2.1 s i d).norm.integrable_sq),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure Space)) i 0] with x hx
  have hn := EuclideanSpace.norm_sq_eq (x i)
  simp only [Real.norm_eq_abs, sq_abs] at hn
  simp only [seed_gradient, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
    ← Finset.mul_sum, ← Finset.sum_div, ← hn, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    mul_one]

private theorem seed_norm (s : Spins 3) (x : Configuration 3) :
    ‖seed.value s x‖ ^ 2 = spin s ^ 2 * amplitude x ^ 2 := by
  rw [seed_value, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

/- Track integrability alongside each value. This is needed when expanding
   an integral of a square, in particular at the Coulomb singularities. -/
private def Eval {X : Type} [MeasureSpace X] (f : X → ℝ) (v : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = v

section
variable {X : Type} [MeasureSpace X] {f g : X → ℝ} {r t : ℝ}

private theorem Eval.add (hf : Eval f r) (hg : Eval g t) :
    Eval (fun x => f x + g x) (r + t) :=
  ⟨hf.1.fun_add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Eval.scale (hf : Eval f r) (k : ℝ) :
    Eval (fun x => k * f x) (k * r) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul, hf.2]⟩

private theorem Eval.eq (hf : Eval f r) (h : ∀ x, f x = g x) (e : r = t) : Eval g t := by
  rwa [← funext h, ← e]

end

private def K : ℝ := 4 * Real.pi
private def R (i : ℕ) (t : ℚ) (x : Space) := radialPrimitive i t ‖x‖

private theorem prodR (i j : ℕ) (t u : ℚ) (x : Space) :
    R i t x * R j u x = R (i+j) (t+u) x := by
  simp only [R, radialPrimitive_mul, Rat.cast_add]

private theorem massR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (R i t) (K * (moment (i+2) t : ℝ)) := by
  have h := space_moment i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold K moment
  push_cast
  rw [mul_div_assoc]

private theorem nuclearR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (fun x => R i t x / ‖x‖) (K * (moment (i+1) t : ℝ)) := by
  have h := space_moment_div_norm i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold K moment
  push_cast
  rw [mul_div_assoc]

private def s₁ : List Primitive := [(1, 0, a)]
private def s₂ : List Primitive := [(1, 1, b), (-projection a b, 0, a)]
private def m₁ := overlap s₁ s₁ 2
private def m₂ := overlap s₂ s₂ 2
private def n₁ := overlap s₁ s₁ 1
private def n₂ := overlap s₂ s₂ 1
private def t₁ := overlap (derivative s₁) (derivative s₁) 0
private def t₂ := overlap (derivative s₂) (derivative s₂) 0
private def j₁ := repulsion s₁ s₁ 0 false * (m₁ * m₁)
private def j₂ := repulsion s₁ s₂ 0 false * (m₁ * m₂)
private def exchange := repulsion s₁ s₂ 0 true * (m₁ * m₂)

private theorem u_eq (x : Space) : li1s x = R 0 a x := rfl
private theorem v_eq (x : Space) : li2s x = R 1 b x - c * R 0 a x := rfl

private theorem du_eq (x : Space) : du x = -(a : ℝ) * R 0 a x := by
  simp [du, radialSlope, R]

private theorem dv_eq (x : Space) :
    dv x = R 0 b x - (b : ℝ) * R 1 b x + c * (a : ℝ) * R 0 a x := by
  simp [dv, du_eq, radialSlope, R]
  ring

private theorem massU : Eval (fun x => li1s x ^ 2) (K * ↑m₁) := by
  refine (massR 0 (add_pos ha ha)).eq (fun x => ?_) ?_
  · rw [u_eq, sq, prodR]
  · rw [show m₁ = moment 2 (a+a) by decide +kernel]

private theorem v_sq (x : Space) :
    li2s x ^ 2 = R 2 (b+b) x - 2*c*R 1 (a+b) x + c^2*R 0 (a+a) x := by
  have h₀ : R 0 a x * R 0 a x = R 0 (a+a) x := prodR 0 0 a a x
  have h₁ : R 0 a x * R 1 b x = R 1 (a+b) x := prodR 0 1 a b x
  have h₂ : R 1 b x * R 1 b x = R 2 (b+b) x := prodR 1 1 b b x
  rw [v_eq, ← h₀, ← h₁, ← h₂]
  ring

private theorem massV : Eval (fun x => li2s x ^ 2) (K * ↑m₂) := by
  refine (((massR 2 (add_pos hb hb)).add ((massR 1 (add_pos ha hb)).scale (-2*c))).add
    ((massR 0 (add_pos ha ha)).scale (c^2))).eq (fun x => ?_) ?_
  · rw [v_sq]
    ring
  · rw [show m₂ = moment 4 (b+b) - 2 * projection a b * moment 3 (a+b) +
        projection a b ^ 2 * moment 2 (a+a) by decide +kernel]
    unfold c
    push_cast
    ring

private theorem orthogonal : Eval (fun x => li1s x * li2s x) 0 := by
  constructor
  · have h := (massR 1 (add_pos ha hb)).1.sub ((massR 0 (add_pos ha ha)).1.const_mul c)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, u_eq, v_eq, mul_sub, mul_left_comm (R 0 a x) c, prodR]
  · let f (r : ℝ) := Real.exp (-((a:ℝ)*r)) *
      (r * Real.exp (-((b:ℝ)*r)) - c * Real.exp (-((a:ℝ)*r)))
    have he (x : Space) : li1s x * li2s x = f ‖x‖ := by
      simp [li1s, li2s, radialPrimitive, f, neg_mul]
    simp_rw [he]
    have h : (∫ r in Set.Ioi (0 : ℝ), f r * r ^ 2) = 0 := by
      refine Eq.trans ?_ (orthogonality_1s_2s a b ha hb)
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by unfold f c; ring
    rw [integral_radial f, h, mul_zero]

private theorem nuclearU : Eval (fun x => li1s x ^ 2 / ‖x‖) (K * ↑n₁) := by
  refine (nuclearR 0 (add_pos ha ha)).eq (fun x => ?_) ?_
  · rw [u_eq, sq, prodR]
  · rw [show n₁ = moment 1 (a+a) by decide +kernel]

private theorem nuclearV : Eval (fun x => li2s x ^ 2 / ‖x‖) (K * ↑n₂) := by
  refine (((nuclearR 2 (add_pos hb hb)).add ((nuclearR 1 (add_pos ha hb)).scale (-2*c))).add
    ((nuclearR 0 (add_pos ha ha)).scale (c^2))).eq (fun x => ?_) ?_
  · rw [v_sq]
    ring
  · rw [show n₂ = moment 3 (b+b) - 2 * projection a b * moment 2 (a+b) +
        projection a b ^ 2 * moment 1 (a+a) by decide +kernel]
    unfold c
    push_cast
    ring

private theorem uv_eq (x : Space) :
    li1s x * li2s x = R 1 (a+b) x - c * R 0 (a+a) x := by
  rw [u_eq, v_eq, mul_sub, mul_left_comm (R 0 a x) c, prodR, prodR]

private theorem nuclearUV : ∃ z, Eval (fun x => li1s x * li2s x / ‖x‖) z := by
  refine ⟨_, ((nuclearR 1 (add_pos ha hb)).add
    ((nuclearR 0 (add_pos ha ha)).scale (-c))).eq (fun x => ?_) rfl⟩
  rw [uv_eq]
  ring

private theorem kineticU : Eval (fun x => du x ^ 2) (K * ↑t₁) := by
  refine (massU.scale ((a : ℝ)^2)).eq (fun x => ?_) ?_
  · rw [du_eq, u_eq, mul_pow, neg_sq]
  · rw [show t₁ = a^2 * m₁ by decide +kernel]
    push_cast
    ring

private theorem kineticV : Eval (fun x => dv x ^ 2) (K * ↑t₂) := by
  have h₀ := massR 0 (add_pos hb hb)
  have h₁ := (massR 1 (add_pos hb hb)).scale (-2 * (b : ℝ))
  have h₂ := (massR 2 (add_pos hb hb)).scale ((b : ℝ)^2)
  have h₃ := (massR 0 (add_pos ha hb)).scale (2 * c * (a : ℝ))
  have h₄ := (massR 1 (add_pos ha hb)).scale (-2 * b * c * (a : ℝ))
  have h₅ := (massR 0 (add_pos ha ha)).scale ((c * (a : ℝ))^2)
  refine (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅).eq (fun x => ?_) ?_
  · rw [dv_eq, ← prodR 0 0 b b, ← prodR 0 1 b b, ← prodR 1 1 b b,
      ← prodR 0 0 a b, ← prodR 0 1 a b, ← prodR 0 0 a a]
    ring
  · have ht : t₂ = moment 2 (b+b) - 2*b*moment 3 (b+b) + b^2*moment 4 (b+b) +
        2*projection a b*a*moment 2 (a+b) - 2*b*projection a b*a*moment 3 (a+b) +
        (projection a b*a)^2*moment 2 (a+a) := by decide +kernel
    rw [ht]
    unfold c
    push_cast
    ring

private theorem kineticUV : ∃ z, Eval (fun x => du x * dv x) z := by
  have h₀ := (massR 0 (add_pos ha hb)).scale (-(a : ℝ))
  have h₁ := (massR 1 (add_pos ha hb)).scale ((a : ℝ) * b)
  have h₂ := (massR 0 (add_pos ha ha)).scale (-c * (a : ℝ)^2)
  refine ⟨_, ((h₀.add h₁).add h₂).eq (fun x => ?_) rfl⟩
  rw [du_eq, dv_eq, ← prodR 0 0 a b, ← prodR 0 1 a b, ← prodR 0 0 a a]
  ring

private def shell (i j : ℕ) (t u : ℚ) :=
  triangular (i+1) (j+2) t u + triangular (j+1) (i+2) u t

private def pair (f g : Space → ℝ) (p : Space × Space) :=
  f p.1 * g p.2 / ‖p.1 - p.2‖

private theorem pairR (i j : ℕ) {t u : ℚ} (ht : 0 < t) (hu : 0 < u) :
    Eval (pair (R i t) (R j u)) (K^2 * ↑(shell i j t u)) := by
  have hi : Integrable (pair (R i t) (R j u)) :=
    integrable_space_repulsion i j (by exact_mod_cast ht) (by exact_mod_cast hu)
  exact ⟨hi, (integral_prod _ hi).trans (space_repulsion i j ht hu)⟩

private theorem Eval.flip {f g : Space → ℝ} {z : ℝ} (h : Eval (pair f g) z) :
    Eval (pair g f) z := by
  have hh : Eval (fun p : Space × Space => pair f g p.swap) z :=
    ⟨h.1.swap, (integral_prod_swap (pair f g)).trans h.2⟩
  refine hh.eq (fun p => ?_) rfl
  simp [pair, norm_sub_rev p.2 p.1, mul_comm]

private def uu (x : Space) := li1s x ^ 2
private def uv (x : Space) := li1s x * li2s x
private def vv (x : Space) := li2s x ^ 2

private theorem uu_eq (x : Space) : uu x = R 0 (a+a) x := by
  rw [uu, u_eq, sq, prodR]

private theorem directCore : Eval (pair uu uu) (K^2 * ↑j₁) := by
  refine (pairR 0 0 (add_pos ha ha) (add_pos ha ha)).eq (fun p => ?_) ?_
  · simp only [pair, uu_eq]
  · rw [show j₁ = shell 0 0 (a+a) (a+a) by decide +kernel]

private theorem mixedCore : ∃ z, Eval (pair uv uu) z := by
  have h₀ := pairR 1 0 (add_pos ha hb) (add_pos ha ha)
  have h₁ := pairR 0 0 (add_pos ha ha) (add_pos ha ha)
  refine ⟨_, (h₀.add (h₁.scale (-c))).eq (fun p => ?_) rfl⟩
  simp only [pair, uv, uv_eq, uu_eq]
  ring

set_option maxRecDepth 10000 in
private theorem directValence : Eval (pair vv uu) (K^2 * ↑j₂) := by
  have h₀ := pairR 2 0 (add_pos hb hb) (add_pos ha ha)
  have h₁ := pairR 1 0 (add_pos ha hb) (add_pos ha ha)
  have h₂ := pairR 0 0 (add_pos ha ha) (add_pos ha ha)
  refine ((h₀.add (h₁.scale (-2*c))).add (h₂.scale (c^2))).eq (fun p => ?_) ?_
  · simp only [pair, vv, v_sq, uu_eq]
    ring
  · have hj : j₂ = shell 2 0 (b+b) (a+a) - 2 * projection a b * shell 1 0 (a+b) (a+a) +
        projection a b ^ 2 * shell 0 0 (a+a) (a+a) := by decide +kernel
    rw [hj]
    unfold c
    push_cast
    ring

set_option maxRecDepth 10000 in
private theorem exchangeValence : Eval (pair uv uv) (K^2 * ↑exchange) := by
  have h₀ := pairR 1 1 (add_pos ha hb) (add_pos ha hb)
  have h₁ := pairR 1 0 (add_pos ha hb) (add_pos ha ha)
  have h₂ := pairR 0 0 (add_pos ha ha) (add_pos ha ha)
  refine ((h₀.add ((h₁.add h₁.flip).scale (-c))).add (h₂.scale (c^2))).eq (fun p => ?_) ?_
  · simp only [pair, uv, uv_eq]
    ring
  · have he : exchange = shell 1 1 (a+b) (a+b) -
        2 * projection a b * shell 1 0 (a+b) (a+a) +
        projection a b ^ 2 * shell 0 0 (a+a) (a+a) := by decide +kernel
    rw [he]
    unfold c
    push_cast
    ring

/- Split off one coordinate, keeping the other two in their original order.
   For a pair interaction only the spectator factor is integrated separately. -/
private theorem Eval.spectator {f : Space × Space → ℝ} {g : Space → ℝ} {r t : ℝ}
    (hf : Eval f r) (hg : Eval g t) (i : Fin 3) :
    Eval (fun x : Configuration 3 =>
      f (x (i.succAbove 0), x (i.succAbove 1)) * g (x i)) (r*t) := by
  let e : Configuration 3 ≃ᵐ Space × (Space × Space) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space) i).trans
      ((MeasurableEquiv.refl Space).prodCongr MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow Space)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space) i)
  let F (p : Space × (Space × Space)) := g p.1 * f p.2
  have hi : Integrable F := hg.1.mul_prod hf.1
  have hh : Eval (F ∘ e) (t*r) := by
    refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hi, ?_⟩
    exact (he.integral_comp' F).trans ((integral_prod_mul g f).trans (by rw [hg.2, hf.2]))
  exact hh.eq (fun x => mul_comm _ _) (mul_comm _ _)

private theorem triple {f g h : Space → ℝ} {r t z : ℝ}
    (hf : Eval f r) (hg : Eval g t) (hh : Eval h z) :
    Eval (fun x : Configuration 3 => f (x 0) * g (x 1) * h (x 2)) (r*t*z) := by
  have hp : Eval (fun p : Space × Space => f p.1 * g p.2) (r*t) :=
    ⟨hf.1.mul_prod hg.1, (integral_prod_mul f g).trans (by rw [hf.2, hg.2])⟩
  exact hp.spectator hh 2

set_option maxHeartbeats 1500000 in
private theorem minor_integral (f g w : Space → ℝ) {r t z : ℝ}
    (hf : Eval (fun x => f x ^ 2 / w x) r) (hg : Eval (fun x => g x ^ 2 / w x) t)
    (hfg : Eval (fun x => f x * g x / w x) z)
    {h : Space → ℝ} {q : ℝ} (hh : Eval h q) :
    (∫ x : Configuration 3, minor f g (x 0) (x 1) ^ 2 / w (x 0) * h (x 2)) =
      (t * (K * ↑m₁) + r * (K * ↑m₂)) * q := by
  have hd := (triple hg massU hh).add (triple hf massV hh)
  have hm := (triple hfg orthogonal hh).scale (-2)
  have alg (a b c d e k : ℝ) :
      b ^ 2 / e * c ^ 2 * k + a ^ 2 / e * d ^ 2 * k +
        -2 * (a * b / e * (c * d) * k) = (b * c - a * d) ^ 2 / e * k := by ring
  have val (a b : ℝ) : t * a * q + r * b * q + -2 * (z * 0 * q) =
      (t * a + r * b) * q := by ring
  have e := (hd.add hm).2
  simp only [alg, val] at e
  exact e

private theorem minor_unweighted (f g : Space → ℝ) {r t z : ℝ}
    (hf : Eval (fun x => f x ^ 2) r) (hg : Eval (fun x => g x ^ 2) t)
    (hfg : Eval (fun x => f x * g x) z)
    {h : Space → ℝ} {q : ℝ} (hh : Eval h q) :
    (∫ x : Configuration 3, minor f g (x 0) (x 1) ^ 2 * h (x 2)) =
      (t * (K * ↑m₁) + r * (K * ↑m₂)) * q := by
  simpa only [div_one] using minor_integral f g (fun _ => 1) (r := r) (t := t) (z := z)
    (by simpa only [div_one] using hf) (by simpa only [div_one] using hg)
    (by simpa only [div_one] using hfg) hh

private theorem amp_mass :
    (∫ x, amplitude x ^ 2) = 2 * K^3 * (m₁ : ℝ)^2 * m₂ := by
  simp only [amplitude, mul_pow]
  rw [minor_unweighted li1s li2s massU massV orthogonal massU]
  ring

private theorem seed_mass : formMass seed = 2 * K^3 * (m₁ : ℝ)^2 * m₂ := by
  simp only [formMass, seed_norm, integral_const_mul, ← Finset.sum_mul, spin_norm, one_mul,
    amp_mass]

theorem liSlater_mass :
    formMass liSlater = 6 * (4 * Real.pi)^3 *
      (overlap [(1, 0, 27/10)] [(1, 0, 27/10)] 2 : ℝ)^2 *
      (overlap [(1, 1, 7/10), (-projection (27/10) (7/10), 0, 27/10)]
        [(1, 1, 7/10), (-projection (27/10) (7/10), 0, 27/10)] 2 : ℝ) := by
  change formMass (wedgeForm seed) = 6 * K^3 * (m₁ : ℝ)^2 * m₂
  rw [formMass_wedge seed_sobolev disjoint, seed_mass]
  push_cast
  ring

theorem liSlater_mass_pos : 0 < formMass liSlater := by
  have hm₁ : 0 < (m₁ : ℝ) := by exact_mod_cast (show 0 < m₁ by decide +kernel)
  have hm₂ : 0 < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by decide +kernel)
  rw [liSlater_mass]
  change 0 < 6 * (4 * Real.pi)^3 * (m₁ : ℝ)^2 * m₂
  positivity

private theorem slope₀ :
    (∫ x, slope 0 x ^ 2) = K^3 * (↑t₂ * ↑m₁ + ↑t₁ * ↑m₂) * ↑m₁ := by
  obtain ⟨z,hz⟩ := kineticUV
  simp only [slope, ↓reduceIte, mul_pow]
  rw [minor_unweighted du dv kineticU kineticV hz massU]
  ring

private theorem slope₁ : (∫ x, slope 1 x ^ 2) = ∫ x, slope 0 x ^ 2 := by
  rw [← integral_reindex (Equiv.swap 0 1) (fun x => slope 0 x ^ 2)]
  simp [slope, mul_pow, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]

private theorem slope₂ :
    (∫ x, slope 2 x ^ 2) = 2 * K^3 * ↑m₁ * ↑m₂ * ↑t₁ := by
  simp [slope, mul_pow]
  rw [minor_unweighted li1s li2s massU massV orthogonal kineticU]
  ring

private theorem nuclear₀ :
    (∫ x, amplitude x ^ 2 / ‖x 0‖) = K^3 * (↑n₂ * ↑m₁ + ↑n₁ * ↑m₂) * ↑m₁ := by
  obtain ⟨z,hz⟩ := nuclearUV
  simp only [amplitude, mul_pow, mul_div_right_comm]
  rw [minor_integral li1s li2s (fun x => ‖x‖) nuclearU nuclearV hz massU]
  ring

private theorem amp_swap (x : Configuration 3) :
    amplitude (x ∘ Equiv.swap 0 1) = -amplitude x := by
  simp [amplitude, minor, Equiv.swap_apply_def]
  ring

private theorem nuclear₁ :
    (∫ x, amplitude x ^ 2 / ‖x 1‖) = ∫ x, amplitude x ^ 2 / ‖x 0‖ := by
  rw [← integral_reindex (Equiv.swap 0 1) (fun x => amplitude x ^ 2 / ‖x 0‖)]
  simp only [amp_swap, neg_sq, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left]

private theorem nuclear₂ :
    (∫ x, amplitude x ^ 2 / ‖x 2‖) = 2 * K^3 * ↑m₁ * ↑m₂ * ↑n₁ := by
  simp only [amplitude, mul_pow, mul_div_assoc]
  rw [minor_unweighted li1s li2s massU massV orthogonal nuclearU]
  ring

private theorem repulsion₀₁ :
    (∫ x, amplitude x ^ 2 / ‖x 0 - x 1‖) = 2 * K^3 * (↑j₂ - ↑exchange) * ↑m₁ := by
  have hd := (directValence.spectator massU 2).add (directValence.flip.spectator massU 2)
  have he := (exchangeValence.spectator massU 2).scale (-2)
  suffices Eval (fun x => amplitude x ^ 2 / ‖x 0 - x 1‖)
      (2 * K^3 * (↑j₂ - ↑exchange) * ↑m₁) from this.2
  refine (hd.add he).eq (fun x => ?_) (by ring)
  simp only [show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, pair, uu, uv, vv, amplitude, minor]
  ring

private theorem repulsion₀₂ :
    (∫ x, amplitude x ^ 2 / ‖x 0 - x 2‖) = K^3 * (↑j₂ * ↑m₁ + ↑j₁ * ↑m₂) := by
  obtain ⟨z,hz⟩ := mixedCore
  have hd := (directValence.spectator massU 1).add (directCore.spectator massV 1)
  have he := (hz.spectator orthogonal 1).scale (-2)
  suffices Eval (fun x => amplitude x ^ 2 / ‖x 0 - x 2‖)
      (K^3 * (↑j₂ * ↑m₁ + ↑j₁ * ↑m₂)) from this.2
  refine (hd.add he).eq (fun x => ?_) (by ring)
  simp only [show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, pair, uu, uv, vv, amplitude, minor]
  ring

private theorem repulsion₁₂ :
    (∫ x, amplitude x ^ 2 / ‖x 1 - x 2‖) = ∫ x, amplitude x ^ 2 / ‖x 0 - x 2‖ := by
  rw [← integral_reindex (Equiv.swap 0 1) (fun x => amplitude x ^ 2 / ‖x 0 - x 2‖)]
  simp only [amp_swap, neg_sq, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]

/- The seed has one nonzero spin component. Its norm squared is
   2 K³ m₁² m₂. Among the three pairs only (0,1) contributes exchange. -/
set_option maxRecDepth 10000 in
private theorem rational_energy :
    (t₂ - 6*n₂)*m₁^2 + 2*(t₁ - 6*n₁)*m₁*m₂ +
      2*((2*j₂ - exchange)*m₁ + j₁*m₂) = liTrialEnergy * (2*m₁^2*m₂) := by
  rw [li_trial_energy_exact]
  decide +kernel

private theorem seed_energy :
    formEnergy 3 seed = (liTrialEnergy : ℝ) * formMass seed := by
  have he := congrArg (fun z : ℚ => (z : ℝ)) rational_energy
  push_cast at he
  rw [seed_mass]
  simp only [formEnergy, kinetic_integral, seed_norm, mul_div_assoc (spin _ ^ 2),
    integral_const_mul]
  simp only [Fin.sum_univ_three]
  norm_num [Finset.sum_add_distrib, ← Finset.sum_mul, spin_norm]
  rw [slope₁, slope₀, slope₂, nuclear₁, nuclear₀, nuclear₂, repulsion₁₂, repulsion₀₂, repulsion₀₁]
  linear_combination K^3 * he

theorem liSlater_energy :
    formEnergy 3 liSlater = (LithiumDianion.liTrialEnergy : ℝ) * formMass liSlater := by
  rw [liSlater, formEnergy_wedge seed_sobolev disjoint, formMass_wedge seed_sobolev disjoint,
    seed_energy]
  ring

theorem liSlater_quotient :
    formEnergy 3 liSlater / formMass liSlater = (LithiumDianion.liTrialEnergy : ℝ) :=
  (div_eq_iff liSlater_mass_pos.ne').mpr liSlater_energy

theorem real_li_trial_exact :
    W4Ionization.RealHamiltonian.E 3 3 ≤ (W4Ionization.LithiumDianion.liTrialEnergy : ℝ) := by
  rw [E_eq_variational, ← liSlater_quotient, le_div_iff₀ liSlater_mass_pos]
  exact liSlater_sobolev.energy_mul_mass_le (by positivity)

theorem real_li_trial_upper :
    W4Ionization.RealHamiltonian.E 3 3 ≤ (-7 : ℝ) :=
  real_li_trial_exact.trans (by exact_mod_cast li_trial_energy_le)

end
end W4Ionization.Unconditional
