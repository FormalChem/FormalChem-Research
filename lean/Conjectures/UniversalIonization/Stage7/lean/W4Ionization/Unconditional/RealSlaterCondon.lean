import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLiTrial

-- Expose the existing rational bounds at the SecondPeriod namespace.
namespace W4Ionization.SecondPeriod
export SlaterTrials (boronUpper carbonUpper nitrogenUpper oxygenUpper fluorineUpper neonUpper)
end W4Ionization.SecondPeriod

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian SecondPeriod.SlaterTrials
noncomputable section
set_option maxHeartbeats 1200000

namespace Slater

/-- Real spatial orbital and its three weak partial derivatives. -/
structure Orbital where
  f : Space → ℝ
  df : Fin 3 → Space → ℝ

def Regular (u : Orbital) : Prop :=
  MemLp (fun x => (u.f x : ℂ)) 2 ∧
  (∀ d, MemLp (fun x => (u.df d x : ℂ)) 2) ∧
  ∀ d, IsWeakDerivative (EuclideanSpace.single d 1)
    (fun x => (u.f x : ℂ)) (fun x => (u.df d x : ℂ))

def single (u : Orbital) : FormVector 1 where
  value _ x := ↑(u.f (x 0))
  gradient _ _ d x := ↑(u.df d (x 0))

theorem Regular.single_sobolev {u : Orbital} (h : Regular u) :
    SobolevVector (single u) := by
  let e : Configuration 1 ≃L[ℝ] Space := ContinuousLinearEquiv.piUnique ℝ (fun _ => Space)
  have he : MeasurePreserving e := volume_preserving_piUnique (fun _ : Fin 1 => Space)
  refine ⟨fun _ => h.1.comp_measurePreserving he,
    fun _ _ d => (h.2.1 d).comp_measurePreserving he, ?_⟩
  intro s i d
  have hd : e (direction i d) = EuclideanSpace.single d 1 := by
    change direction i d 0 = _
    fin_cases i
    simp [direction]
  exact (h.2.2 d).pullback e he hd

variable {N : ℕ}
abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

/-- Tensor product before spin selection and antisymmetrization. -/
def productForm (u : Fin N → Orbital) : FormVector N where
  value _ x := ↑(∏ k, (u k).f (x k))
  gradient _ i d x := ↑(∏ k, if k = i then (u k).df d (x k) else (u k).f (x k))

theorem product_regular (u : Fin N → Orbital) (hu : ∀ i, Regular (u i)) :
    SobolevVector (productForm u) := by
  induction N with
  | zero =>
    refine ⟨fun s => ?_, fun s i => Fin.elim0 i, fun s i => Fin.elim0 i⟩
    simp only [productForm, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one]
    exact memLp_const _
  | succ n ih =>
    let v := fun i : Fin n => u i.castSucc
    have he : productForm u = tensorForm (productForm v) (single (u (Fin.last n))) := by
      have hl (i : Fin n) : finSumFinEquiv (n := 1) (Sum.inl i) = i.castSucc := rfl
      have hr : finSumFinEquiv (m := n) (n := 1) (Sum.inr 0) = Fin.last n := rfl
      unfold tensorForm productForm single
      congr 1
      · funext s x
        simp only [Fin.prod_univ_castSucc, leftList,
          rightList, hl, hr, v, Complex.ofReal_mul]
      · funext s i d x
        obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective i
        cases i with
        | inl i =>
          simp only [Fin.prod_univ_castSucc, leftList,
            rightList, Equiv.symm_apply_apply, Sum.elim_inl, v, Complex.ofReal_mul]
          simp [hl,hr,(Fin.castSucc_ne_last i).symm]
        | inr i =>
          fin_cases i
          simp only [Fin.prod_univ_castSucc, leftList,
            rightList, Equiv.symm_apply_apply, Sum.elim_inr, v, Complex.ofReal_mul]
          simp [hl,hr]
    rw [he]
    exact (ih v (fun _ => hu _)).tensor (hu _).single_sobolev

def parity (p : Perm N) : ℝ := ((Equiv.Perm.sign p : ℤ) : ℝ)
def weight (σ s : Spins N) (p : Perm N) := if s = σ ∘ p then parity p else 0

/-- Unnormalized determinant with a prescribed spin for each column. -/
def determinant (u : Fin N → Orbital) (σ : Spins N) : FormVector N where
  value s := (sumForm (fun p : Perm N =>
    scaleForm (weight σ s p) (productForm (u ∘ p)))).value s
  gradient s := (sumForm (fun p : Perm N =>
    scaleForm (weight σ s p) (productForm (u ∘ p)))).gradient s

def matrix (u : Fin N → Orbital) (σ s : Spins N) (x : Configuration N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if s i = σ j then (u j).f (x i) else 0

theorem determinant_value (u : Fin N → Orbital) (σ s : Spins N) (x : Configuration N) :
    (determinant u σ).value s x = ↑(matrix u σ s x).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [scaleForm, productForm, Function.comp_apply, Matrix.transpose_apply, matrix,
    Matrix.of_apply, ← Complex.ofReal_mul]
  by_cases h : s = σ ∘ p
  · simp [h, weight, parity]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hp : (∏ j, if s j = σ (p j) then (u (p j)).f (x j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hp]
    simp [weight,h]

theorem determinant_sobolev (u : Fin N → Orbital) (σ : Spins N) (hu : ∀ i, Regular (u i)) :
    SobolevFermion (determinant u σ) := by
  have h (s : Spins N) := SobolevVector.sum (fun p : Perm N =>
    (product_regular (u ∘ p) (fun _ => hu _)).scale (weight σ s p))
  refine ⟨fun s => (h s).1 s, fun s => (h s).2.1 s, fun s => (h s).2.2 s,
    fun p s => Eventually.of_forall fun x => ?_⟩
  have he : matrix u σ (s ∘ p) (x ∘ p) = (matrix u σ s x).submatrix p id := rfl
  rw [determinant_value, determinant_value, he, Matrix.det_permute]
  push_cast
  rfl

def Orthonormal (u : Fin N → Orbital) (σ : Spins N) : Prop :=
  ∀ i j, σ i = σ j → (∫ x, (u i).f x * (u j).f x) = if i = j then 1 else 0

def row (f : Fin N → Space → ℝ) (x : Configuration N) := ∏ k, f k (x k)

def term (u : Fin N → Orbital) (p : Perm N) (k : Fin N) := (u (p k)).f
def differentiated (u : Fin N → Orbital) (i : Fin N) (d : Fin 3) (p : Perm N)
    (k : Fin N) := if k = i then (u (p k)).df d else (u (p k)).f

-- Sum over spins first. Only permutations inducing the same spin configuration survive.
private theorem expand (σ : Spins N) (f : Perm N → Fin N → Space → ℝ)
    (w : Configuration N → ℝ)
    (h : ∀ p, Integrable fun x => row (f p) x ^ 2 / w x)
    (hw : ∀ x, 0 ≤ w x) (mw : Measurable w)
    (mf : ∀ p, AEStronglyMeasurable (row (f p)) volume) :
    (∑ s : Spins N, ∫ x, (∑ p, weight σ s p * row (f p) x)^2 / w x) =
      ∑ p : Perm N, ∑ q : Perm N, if σ ∘ p = σ ∘ q then
        parity p * parity q * ∫ x, row (f p) x * row (f q) x / w x
      else 0 := by
  let C (s : Spins N) (p q : Perm N) (x : Configuration N) :=
    weight σ s p * weight σ s q * (row (f p) x * row (f q) x / w x)
  have hi (s : Spins N) (p q : Perm N) : Integrable (C s p q) := by
    apply Integrable.const_mul
    have hm := ((h p).add (h q))
    refine hm.mono (((mf p).aemeasurable.mul (mf q).aemeasurable).div mw.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw _)]
    rw [abs_of_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (hw _))
      (div_nonneg (sq_nonneg _) (hw _))), ← add_div]
    apply div_le_div_of_nonneg_right _ (hw x)
    nlinarith [sq_nonneg (|row (f p) x| - |row (f q) x|), sq_abs (row (f p) x),
      sq_abs (row (f q) x)]
  have he (s : Spins N) (x : Configuration N) :
      (∑ p, weight σ s p * row (f p) x)^2 / w x =
        ∑ p, ∑ q, C s p q x := by
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by unfold C; ring
  simp_rw [he, integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi _ p q)),
    integral_finsetSum _ (fun q _ => hi _ _ q)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (σ ∘ p)]
  · by_cases heq : σ ∘ p = σ ∘ q <;> simp [C, weight, heq, integral_const_mul]
  · intro s _ hs
    simp [C, weight, hs]
  · simp

private theorem parity_sq (p : Perm N) : parity p * parity p = 1 := by
  have he : Equiv.Perm.sign p * Equiv.Perm.sign p = 1 := by
    simpa only [Equiv.Perm.sign_inv, Equiv.Perm.sign_one, inv_mul_cancel] using
      (Equiv.Perm.sign_mul p⁻¹ p).symm
  unfold parity
  rw [← Int.cast_mul, ← Units.val_mul, he]; simp

private theorem perm_ext {p q : Perm N} (i : Fin N) (h : ∀ k, k ≠ i → p k = q k) :
    p = q := by
  obtain ⟨j,hj⟩ := q.surjective (p i)
  have hji : j = i := by
    by_contra hn
    exact hn (p.injective ((h j hn).trans hj))
  subst j
  apply Equiv.ext
  intro k
  by_cases hk : k = i
  · exact hk.symm ▸ hj.symm
  exact h k hk

private theorem prod_one (u : Fin N → Orbital) {σ : Spins N} (ho : Orthonormal u σ)
    (i : Fin N) (g : Orbital → Space → ℝ) (w : Space → ℝ)
    (f : Perm N → Fin N → Space → ℝ)
    (hf : ∀ p k, f p k = if k = i then g (u (p k)) else (u (p k)).f)
    (p q : Perm N) (hs : σ ∘ p = σ ∘ q) :
    (∫ x, row (f p) x * row (f q) x / w (x i)) =
      if p = q then ∫ t, g (u (p i)) t ^ 2 / w t else 0 := by
  let F (k : Fin N) (x : Space) :=
    f p k x * f q k x / (if k = i then w x else 1)
  have he (x : Configuration N) :
      row (f p) x * row (f q) x / w (x i) = ∏ k, F k (x k) := by
    simp [F, Finset.prod_div_distrib, Finset.prod_mul_distrib, row]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod F]
  have h (k : Fin N) (hk : k ≠ i) : (∫ x, F k x) = if p k = q k then 1 else 0 := by
    simpa only [F, hf, ite_eq_right hk, div_one] using ho (p k) (q k) (congrFun hs k)
  split
  next heq =>
    subst q
    rw [Finset.prod_eq_single i]
    · simp [F, hf, sq]
    · intro k _ hk
      simp [h k hk]
    · simp
  next heq =>
    have hm : ¬∀ k, k ≠ i → p k = q k := fun hh => heq (perm_ext i hh)
    push Not at hm
    obtain ⟨k,hk,hne⟩ := hm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h k hk, hne])

private theorem one (u : Fin N → Orbital) {σ : Spins N} (ho : Orthonormal u σ)
    (i : Fin N) (g : Orbital → Space → ℝ) (w : Space → ℝ)
    (f : Perm N → Fin N → Space → ℝ)
    (hf : ∀ p k, f p k = if k = i then g (u (p k)) else (u (p k)).f)
    (h : ∀ p, Integrable fun x => row (f p) x ^ 2 / w (x i))
    (hw : ∀ x, 0 ≤ w x) (mw : Measurable w)
    (mf : ∀ p, AEStronglyMeasurable (row (f p)) volume) :
    (∑ s : Spins N, ∫ x, (∑ p, weight σ s p * row (f p) x)^2 / w (x i)) =
      ∑ p : Perm N, ∫ t, g (u (p i)) t ^ 2 / w t := by
  rw [expand σ f _ h (fun _ => hw _) (mw.comp (measurable_pi_apply i)) mf]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp [prod_one u ho i g w f hf p p rfl, parity_sq]
  · intro q _ hq
    split
    next he => simp [prod_one u ho i g w f hf p q he, Ne.symm hq]
    rfl
  · simp

private theorem term_meas (u : Fin N → Orbital) (hu : ∀ i, Regular (u i)) (p : Perm N) :
    AEStronglyMeasurable (row (term u p)) volume := by
  have h := ((product_regular (u ∘ p) (fun _ => hu _)).1 0).aestronglyMeasurable
  unfold row term
  simpa only [productForm, Function.comp_def, Complex.ofReal_re] using!
    Complex.continuous_re.comp_aestronglyMeasurable h

private theorem det_sq (u : Fin N → Orbital) (σ s : Spins N) (x : Configuration N) :
    ‖(determinant u σ).value s x‖^2 = (∑ p, weight σ s p * row (term u p) x)^2 := by
  simp only [determinant, sumForm, scaleForm, productForm, Function.comp_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, row, term]

theorem determinant_mass (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) : formMass (determinant u σ) = N.factorial := by
  unfold formMass
  simp_rw [det_sq]
  have h (p : Perm N) : Integrable fun x => row (term u p) x ^ 2 / 1 := by
    simpa only [div_one, productForm, row, term, Function.comp_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using
      ((product_regular (u ∘ p) (fun _ => hu _)).1 0).norm.integrable_sq
  have e := expand σ (term u) (fun _ => 1) h (fun _ => zero_le_one) measurable_const
    (term_meas u hu)
  simp only [div_one] at e
  rw [e]
  have ee (p q : Perm N) (hs : σ ∘ p = σ ∘ q) :
      (∫ x, row (term u p) x * row (term u q) x) = if p = q then 1 else 0 := by
    simp only [row, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_volume_eq_prod (fun k x => term u p k x * term u q k x)]
    have h' (k : Fin N) := ho (p k) (q k) (congrFun hs k)
    simp only [term,h']
    split
    next hq => simp [hq]
    next hq =>
      obtain ⟨k,hk⟩ := Function.ne_iff.mp (show (p : Fin N → Fin N) ≠ q from
        fun hh => hq (Equiv.ext (congrFun hh)))
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  have he (p : Perm N) :
      (∑ q : Perm N, if σ ∘ p = σ ∘ q then
        parity p * parity q * ∫ x, row (term u p) x * row (term u q) x else 0) = 1 := by
    rw [Finset.sum_eq_single p]
    · simp [ee p p rfl, parity_sq]
    · intro q _ hq
      split
      next hs => simp [ee p q hs, Ne.symm hq]
      rfl
    · simp
  simp [he, Perm, Fintype.card_perm]

def nuclear (u : Orbital) := ∫ x, u.f x ^ 2 / ‖x‖
def kinetic (u : Orbital) := ∑ d, ∫ x, u.df d x ^ 2
def oneEnergy (Z : ℝ) (u : Orbital) := kinetic u / 2 - Z * nuclear u

private theorem nuclear_eq (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (i : Fin N) :
    (∑ s, ∫ x, ‖(determinant u σ).value s x‖ ^ 2 / ‖x i‖) =
      ∑ p : Perm N, nuclear (u (p i)) := by
  simp_rw [det_sq]
  refine one u ho i Orbital.f (fun x => ‖x‖) (term u)
    (fun p k => by simp [term]) (fun p => ?_) norm_nonneg measurable_norm (term_meas u hu)
  simpa only [productForm, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    row, term] using (product_regular (u ∘ p) (fun _ => hu _)).nuclear_integrable 0 i

private theorem kinetic_eq (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (i : Fin N) (d : Fin 3) :
    (∑ s, ∫ x, ‖(determinant u σ).gradient s i d x‖ ^ 2) =
      ∑ p : Perm N, ∫ t, (u (p i)).df d t ^ 2 := by
  have h (p : Perm N) : MemLp (row (differentiated u i d p)) 2 := by
    have hm := ((product_regular (u ∘ p) (fun _ => hu _)).2.1 0 i d)
    unfold row differentiated
    simpa only [productForm, Function.comp_apply, ite_apply, Complex.ofReal_re,
      RCLike.re_to_complex] using! hm.re
  have e := one u ho i (fun v => v.df d) (fun _ => 1) (differentiated u i d)
    (fun _ _ => rfl) (fun p => by simpa only [div_one] using (h p).integrable_sq)
    (fun _ => zero_le_one) measurable_const (fun p => (h p).aestronglyMeasurable)
  simpa only [determinant, sumForm, scaleForm, productForm, Function.comp_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, row, differentiated, ite_apply, div_one] using e

def coulomb (f g : Space → ℝ) :=
  ∫ z : Space × Space, f z.1 * g z.2 / ‖z.1-z.2‖

def direct (u v : Orbital) := coulomb (fun x => u.f x * u.f x) (fun x => v.f x * v.f x)
def exchange (u v : Orbital) := coulomb (fun x => u.f x * v.f x) (fun x => v.f x * u.f x)

-- Isolate the interacting pair. The remaining coordinates contribute scalar overlaps.
private theorem factor_pair {n : ℕ} (i : Fin (n+2)) (l : Fin (n+1))
    (f : Fin (n+2) → Space → ℝ) :
    (∫ x : Configuration (n+2), row f x / ‖x i - x (i.succAbove l)‖) =
    coulomb (f i) (f (i.succAbove l)) *
      ∏ k : Fin n, ∫ x, f (i.succAbove (l.succAbove k)) x := by
  let e : Configuration (n+2) ≃ᵐ (Space × Space) × Configuration n :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => Space) i).trans
      ((MeasurableEquiv.refl Space).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space) l))).trans
      MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e :=
    volume_preserving_prodAssoc.symm.comp
      (((MeasurePreserving.id volume).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space) l)).comp
          (volume_preserving_piFinSuccAbove (fun _ : Fin (n+2) => Space) i))
  let G (z : Space × Space) := f i z.1 * f (i.succAbove l) z.2 / ‖z.1-z.2‖
  let H (k : Fin n) := f (i.succAbove (l.succAbove k))
  rw [← integral_fintype_prod_volume_eq_prod H]
  exact Eq.trans (integral_congr_ae (Eventually.of_forall fun x => by
    show row f x / ‖x i - x (i.succAbove l)‖ = G (e x).1 * row H (e x).2
    unfold row
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ l]
    change _ = f i (x i) * f (i.succAbove l) (x (i.succAbove l)) / ‖x i-x (i.succAbove l)‖ *
      ∏ k : Fin n, f (i.succAbove (l.succAbove k)) (x (i.succAbove (l.succAbove k)))
    ring)) ((he.integral_comp' (fun z => G z.1 * row H z.2)).trans (integral_prod_mul G (row H)))

private theorem pair_integral (u : Fin N → Orbital) {σ : Spins N} (ho : Orthonormal u σ)
    (p q : Perm N) (hs : σ ∘ p = σ ∘ q) (i j : Fin N) (hij : i ≠ j) :
    (∫ x, row (term u p) x * row (term u q) x / ‖x i - x j‖) =
      if ∀ k, k ≠ i → k ≠ j → p k = q k then
        coulomb (fun x => (u (p i)).f x * (u (q i)).f x)
          (fun x => (u (p j)).f x * (u (q j)).f x)
      else 0 := by
  match N with
  | 0 => exact Fin.elim0 i
  | 1 => exact (hij (Subsingleton.elim _ _)).elim
  | n+2 =>
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let F (k : Fin (n+2)) (x : Space) := (u (p k)).f x * (u (q k)).f x
    have he (x : Configuration (n+2)) :
        row (term u p) x * row (term u q) x = row F x := by
      simp [row, F, term, Finset.prod_mul_distrib]
    simp_rw [he]
    rw [factor_pair i l F]
    split
    next h =>
      rw [Finset.prod_eq_one, mul_one]
      intro k _
      have h' := h (i.succAbove (l.succAbove k)) (Fin.succAbove_ne _ _)
        (Fin.succAbove_right_injective.ne (Fin.succAbove_ne _ _))
      exact (ho _ _ (congrFun hs _)).trans (ite_eq_left h')
    next h =>
      push Not at h
      obtain ⟨z,hzi,hzj,hne⟩ := h
      obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hzi
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show r ≠ l by exact fun H => hzj (congrArg _ H))
      rw [Finset.prod_eq_zero (Finset.mem_univ k) ((ho _ _ (congrFun hs _)).trans
        (ite_eq_right hne)), mul_zero]

-- Orthogonality leaves only the identity and the transposition on the two active rows.
private theorem same_or_swap {i j : Fin N} (p q : Perm N)
    (h : ∀ k, k ≠ i → k ≠ j → p k = q k) :
    q = p ∨ q = p * Equiv.swap i j := by
  by_cases hi : p i = q i
  · left
    symm
    exact perm_ext j (fun k hk => by
      by_cases hki : k = i
      · rwa [hki]
      exact h k hki hk)
  right
  obtain ⟨a,ha⟩ := p.surjective (q i)
  have hai : a ≠ i := by rintro rfl; exact hi ha
  have haj : a = j := by
    by_contra hn
    exact hai (q.injective ((h a hai hn).symm.trans ha))
  subst a
  apply perm_ext j
  intro k hk
  by_cases hki : k = i
  · simpa [hki] using ha.symm
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hk, h k hki hk]

def interaction (u : Fin N → Orbital) (σ : Spins N) (i j : Fin N) :=
  direct (u i) (u j) - if σ i = σ j then exchange (u i) (u j) else 0

private theorem pair_eq (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (i j : Fin N) (hij : i ≠ j) :
    (∑ s, ∫ x, ‖(determinant u σ).value s x‖ ^ 2 / ‖x i-x j‖) =
      ∑ p : Perm N, interaction u σ (p i) (p j) := by
  have h (p : Perm N) : Integrable fun x => row (term u p) x ^ 2 / ‖x i-x j‖ := by
    simpa only [productForm, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      row, term] using (product_regular (u ∘ p) (fun _ => hu _)).pair_integrable 0 i j hij
  simp_rw [det_sq]
  rw [expand σ _ _ h (fun _ => norm_nonneg _) (by fun_prop) (term_meas u hu)]
  refine Finset.sum_congr rfl fun p _ => ?_
  let t := p * Equiv.swap i j
  have hne : p ≠ t := by
    intro he
    exact hij (p.injective (by simpa [t] using congrArg (fun r : Perm N => r i) he))
  have hpar : parity t = -parity p := by
    simp [parity, t, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  have het : σ ∘ p = σ ∘ t ↔ σ (p i) = σ (p j) := by
    constructor
    · intro e
      simpa [t] using congrFun e i
    · intro he
      funext k
      simp only [t, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs with hk hk'
      · rw [hk, he]
      · rw [hk', he]
      rfl
  have ht (k : Fin N) (hi : k ≠ i) (hj : k ≠ j) : p k = t k := by
    simp [t, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← Finset.sum_subset (Finset.subset_univ ({p,t} : Finset (Perm N))) (by
    intro q _ hq
    split
    next hs =>
      have h' : ¬∀ k, k ≠ i → k ≠ j → p k = q k := by
        intro H
        exact hq (by simpa only [Finset.mem_insert, Finset.mem_singleton] using same_or_swap p q H)
      rw [pair_integral u ho p q hs i j hij, ite_eq_right h', mul_zero]
    rfl), Finset.sum_pair hne]
  simp only [ite_true, pair_integral u ho p p rfl i j hij, parity_sq, one_mul, interaction, direct]
  by_cases he : σ ∘ p = σ ∘ t
  · rw [ite_eq_left he, pair_integral u ho p t he i j hij, ite_eq_left ht, hpar,
      mul_neg, parity_sq, ite_eq_left (het.mp he)]
    simp [exchange, t, sub_eq_add_neg]
  · simp [he, mt het.mpr he]

theorem coulomb_flip (f g : Space → ℝ) : coulomb f g = coulomb g f := by
  unfold coulomb
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp [norm_sub_rev z.1 z.2, mul_comm]

private theorem interaction_symm (u : Fin N → Orbital) (σ : Spins N) (i j : Fin N) :
    interaction u σ i j = interaction u σ j i := by
  unfold interaction direct exchange
  rw [coulomb_flip, coulomb_flip (fun x => (u i).f x * (u j).f x)]
  simp only [eq_comm (a := σ i) (b := σ j)]

def pairSum (F : Fin N → Fin N → ℝ) := ∑ i, ∑ j, if i < j then F i j else 0

private theorem pair_double (F : Fin N → Fin N → ℝ) (h : ∀ i j, F i j = F j i)
    (hz : ∀ i, F i i = 0) : pairSum F + pairSum F = ∑ i, ∑ j, F i j := by
  unfold pairSum
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hh | hh | hh
  · simp [hh, not_lt.mpr hh.le]
  · simp [hh, hz]
  · simp [hh, not_lt.mpr hh.le, h j i]

private theorem perm_pair (u : Fin N → Orbital) (σ : Spins N) (p : Perm N) :
    pairSum (fun i j => interaction u σ (p i) (p j)) = pairSum (interaction u σ) := by
  have hz (i : Fin N) : interaction u σ i i = 0 := by simp [interaction, direct, exchange]
  have e := pair_double (fun i j => interaction u σ (p i) (p j))
    (fun i j => interaction_symm u σ _ _) (fun _ => hz _)
  simp_rw [Equiv.sum_comp p (interaction u σ _)] at e
  rw [Equiv.sum_comp p (fun i => ∑ j, interaction u σ i j),
    ← pair_double _ (interaction_symm u σ) hz] at e
  linarith only [e]

theorem determinant_energy (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (Z : ℝ) :
    formEnergy Z (determinant u σ) =
      ((∑ i, oneEnergy Z (u i)) + pairSum (interaction u σ)) *
        formMass (determinant u σ) := by
  let ψ := determinant u σ
  have hn : (∑ s, ∑ i, ∫ x, ‖ψ.value s x‖^2 / ‖x i‖) =
      (N.factorial : ℝ) * ∑ i, nuclear (u i) := by
    rw [Finset.sum_comm]
    simp_rw [ψ, nuclear_eq u hu ho]
    rw [Finset.sum_comm]
    have h (p : Perm N) : ∑ i, nuclear (u (p i)) = ∑ i, nuclear (u i) :=
      Equiv.sum_comp p (fun i => nuclear (u i))
    simp [h, Perm, Fintype.card_perm]
  have hk : (∑ s, ∑ i, ∑ d, ∫ x, ‖ψ.gradient s i d x‖^2) =
      (N.factorial : ℝ) * ∑ i, kinetic (u i) := by
    rw [Finset.sum_comm]
    have he (i : Fin N) :
        (∑ s, ∑ d, ∫ x, ‖ψ.gradient s i d x‖^2) = ∑ p : Perm N, kinetic (u (p i)) := by
      rw [Finset.sum_comm]
      simp_rw [ψ, kinetic_eq u hu ho]
      rw [Finset.sum_comm]
      rfl
    simp_rw [he]
    rw [Finset.sum_comm]
    have h (p : Perm N) : ∑ i, kinetic (u (p i)) = ∑ i, kinetic (u i) :=
      Equiv.sum_comp p (fun i => kinetic (u i))
    simp [h, Perm, Fintype.card_perm]
  have hp : (∑ s, ∑ i, ∑ j, if i < j then ∫ x, ‖ψ.value s x‖^2 / ‖x i-x j‖ else 0) =
      (N.factorial : ℝ) * pairSum (interaction u σ) := by
    rw [Finset.sum_comm]
    have he (i j : Fin N) :
        (∑ s, if i < j then ∫ x, ‖ψ.value s x‖^2 / ‖x i-x j‖ else 0) =
          ∑ p : Perm N, if i < j then interaction u σ (p i) (p j) else 0 := by
      by_cases h : i < j
      · simpa only [ite_eq_left h, ψ] using pair_eq u hu ho i j h.ne
      simp [h]
    calc
      _ = ∑ i, ∑ p : Perm N, ∑ j, if i < j then interaction u σ (p i) (p j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp_rw [he]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        change (∑ p : Perm N, pairSum (fun i j => interaction u σ (p i) (p j))) = _
        simp [perm_pair, Perm, Fintype.card_perm]
  rw [formEnergy, hn, hk, hp, determinant_mass _ hu ho]
  simp only [oneEnergy, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

theorem variational (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (Z : ℕ) :
    E Z N ≤ (∑ i, oneEnergy Z (u i)) + pairSum (interaction u σ) := by
  have hm : 0 < formMass (determinant u σ) := by
    rw [determinant_mass u hu ho]
    positivity
  rw [E_eq_variational]
  apply le_of_mul_le_mul_right _ hm
  rw [← determinant_energy u hu ho]
  exact (determinant_sobolev u σ hu).energy_mul_mass_le (by positivity)

/-- Slater–Condon energy for an orthonormal family of real spin orbitals. -/
theorem determinant_quotient (u : Fin N → Orbital) {σ : Spins N} (hu : ∀ i, Regular (u i))
    (ho : Orthonormal u σ) (Z : ℝ) :
    formEnergy Z (determinant u σ) / formMass (determinant u σ) =
      (∑ i, oneEnergy Z (u i)) + pairSum (interaction u σ) := by
  apply (div_eq_iff (show formMass (determinant u σ) ≠ 0 by
    rw [determinant_mass u hu ho]; positivity)).mpr
  exact determinant_energy u hu ho Z

inductive Shell
  | inner | outer | p (i : Fin 3)
  deriving DecidableEq

open Shell

/-- Fill both s shells, then the three spin-up and the three spin-down p orbitals. -/
def filling : ℕ → Shell × Fin 2
  | 0 => (inner,0)
  | 1 => (inner,1)
  | 2 => (outer,0)
  | 3 => (outer,1)
  | 4 => (p 0,0)
  | 5 => (p 1,0)
  | 6 => (p 2,0)
  | 7 => (p 0,1)
  | 8 => (p 1,1)
  | _ => (p 2,1)

private theorem distinct : Function.Injective (fun i : Fin 10 => filling i.val) := by
  unfold Function.Injective
  decide +kernel

def filled (u : Shell → Orbital) (i : Fin N) := u (filling i).1
def spins (N : ℕ) (i : Fin N) := (filling i).2

def SpatialON (u : Shell → Orbital) :=
  ∀ i j, (∫ x, (u i).f x * (u j).f x) = if i = j then (1 : ℝ) else 0

theorem filled_on (u : Shell → Orbital) (ho : SpatialON u) (hN : N ≤ 10) :
    Orthonormal (filled u) (spins N) := by
  intro i j hs
  unfold filled
  rw [ho]
  have he : (filling i).1 = (filling j).1 ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (congrArg (Fin.val (n := 10)) (distinct (a₁ := i.castLE hN) (a₂ := j.castLE hN)
        (Prod.ext h hs)))
    · rintro rfl
      rfl
  simp only [he]

def total (Z : ℕ) (h : Shell → ℝ) (J K : Shell → Shell → ℝ) :=
  ∑ j ∈ Finset.range Z, (h (filling j).1 + ∑ i ∈ Finset.range j,
    (J (filling i).1 (filling j).1 -
      if (filling i).2 = (filling j).2 then K (filling i).1 (filling j).1 else 0))

theorem filled_upper (u : Shell → Orbital) (hu : ∀ i, Regular (u i))
    (ho : SpatialON u) (hN : N ≤ 10) :
    E N N ≤ total N (fun i => oneEnergy N (u i))
      (fun i j => direct (u i) (u j)) (fun i j => exchange (u i) (u j)) := by
  refine (variational (filled u) (fun _ => hu _) (filled_on u ho hN) N).trans_eq ?_
  unfold total pairSum
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Finset.range j.val = (Finset.range N).filter (· < j.val) := by
    ext i
    simp
    omega
  rw [he, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  rfl

def core (a : ℚ) : List Primitive := [(1,0,a)]
def valence (a b : ℚ) : List Primitive := [(1,1,b),(-projection a b,0,a)]
def angular (d : ℚ) : List Primitive := [(1,1,d)]

-- For each additional down-spin p orbital the opposite-spin quadrupoles sum to
-- (4 - 2 - 2)/25. Each same-spin pair contributes (-2 - 3)/25.
set_option maxRecDepth 1200 in
set_option maxHeartbeats 1800000 in
private theorem count (Z : ℕ) (hZ : 5 ≤ Z) (hZ' : Z ≤ 10)
    (h : Shell → ℝ) (J K : Shell → Shell → ℝ)
    (hp j₁ j₂ k₁ k₂ f₀ f₂ : ℝ)
    (h₁ : ∀ i, h (p i) = hp)
    (h₂ : ∀ i, J inner (p i) = j₁) (h₃ : ∀ i, J outer (p i) = j₂)
    (h₄ : ∀ i, K inner (p i) = k₁/3) (h₅ : ∀ i, K outer (p i) = k₂/3)
    (h₆ : ∀ i j, J (p i) (p j) = f₀ + (if i = j then 4 else -2) / 25 * f₂)
    (h₇ : ∀ i j, i ≠ j → K (p i) (p j) = 3 / 25 * f₂) :
    total Z h J K =
      2*(h inner + h outer) + J inner inner + J outer outer + 4*J inner outer -
        2*K inner outer +
      (↑(Z-4 : ℕ) : ℝ)*(hp + 2*(j₁+j₂) - (k₁+k₂)/3) +
      ((Z-4).choose 2 : ℝ)*f₀ -
      (↑(((min (Z-4) 3).choose 2) + ((Z-4)-3).choose 2) : ℝ)/5*f₂ := by
  have h01 := h₇ 0 1 (by decide)
  have h02 := h₇ 0 2 (by decide)
  have h12 := h₇ 1 2 (by decide)
  interval_cases Z <;>
    simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, filling, h₁, h₂, h₃, h₄,
      h₅, h₆, h01, h02, h12] <;>
    norm_num [Nat.choose, Fin.ext_iff] <;> ring

structure Integrals (u : Shell → Orbital) (Z : ℕ) (a b d : ℚ) : Prop where
  regular : ∀ i, Regular (u i)
  orthogonal : SpatialON u
  h1 : oneEnergy Z (u inner) = ↑(oneBody Z 0 (core a))
  h2 : oneEnergy Z (u outer) = ↑(oneBody Z 0 (valence a b))
  hp : ∀ i, oneEnergy Z (u (p i)) = ↑(oneBody Z 1 (angular d))
  j11 : direct (u inner) (u inner) = ↑(repulsion (core a) (core a) 0 false)
  j22 : direct (u outer) (u outer) = ↑(repulsion (valence a b) (valence a b) 0 false)
  j12 : direct (u inner) (u outer) = ↑(repulsion (core a) (valence a b) 0 false)
  k12 : exchange (u inner) (u outer) = ↑(repulsion (core a) (valence a b) 0 true)
  j1p : ∀ i, direct (u inner) (u (p i)) = ↑(repulsion (core a) (angular d) 0 false)
  j2p : ∀ i, direct (u outer) (u (p i)) = ↑(repulsion (valence a b) (angular d) 0 false)
  k1p : ∀ i, exchange (u inner) (u (p i)) = (repulsion (core a) (angular d) 1 true : ℝ)/3
  k2p : ∀ i, exchange (u outer) (u (p i)) =
    (repulsion (valence a b) (angular d) 1 true : ℝ)/3
  jpp : ∀ i j, direct (u (p i)) (u (p j)) =
    (repulsion (angular d) (angular d) 0 false : ℝ) +
      (if i = j then 4 else -2) / 25 * ↑(repulsion (angular d) (angular d) 2 true)
  kpp : ∀ i j, i ≠ j → exchange (u (p i)) (u (p j)) =
    3 / 25 * (repulsion (angular d) (angular d) 2 true : ℝ)

theorem Integrals.upper {u : Shell → Orbital} {Z : ℕ} {a b d : ℚ} (h : Integrals u Z a b d)
    (hZ : 5 ≤ Z) (hZ' : Z ≤ 10) : E Z Z ≤ (slaterEnergy Z a b d : ℝ) := by
  refine (filled_upper u h.regular h.orthogonal hZ').trans_eq ?_
  rw [count Z hZ hZ' _ _ _ _ _ _ _ _ _ _ h.hp h.j1p h.j2p h.k1p h.k2p h.jpp h.kpp]
  rw [h.h1, h.h2, h.j11, h.j22, h.j12, h.k12]
  unfold slaterEnergy
  push_cast
  rfl

private def R (n : ℕ) (a : ℚ) (x : Space) := radialPrimitive n a ‖x‖
private def X (i : Fin 3) (f : Space → ℝ) (x : Space) := x i * f x
private def U (i : Fin 3) (f : Space → ℝ) (x : Space) := x i / ‖x‖ * f x

-- Polynomial weights can be absorbed into a slower exponential. This also controls
-- products of two densities at the Coulomb singularity.
private def Decays (f : Space → ℝ) : Prop :=
  Measurable f ∧ ∀ n : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C * Real.exp (-a*‖x‖)

private theorem decay_R (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (R n a) := by
  have h : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨by unfold R radialPrimitive; fun_prop, fun k => ?_⟩
  let b := (a : ℝ) / 2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, ((k+n).factorial : ℝ) / b^(k+n), hb, by positivity, fun x => ?_⟩
  have he := Real.pow_div_factorial_le_exp (b*‖x‖) (by positivity) (k+n)
  rw [mul_pow, div_le_iff₀ (by positivity)] at he
  unfold R radialPrimitive
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← pow_add,
    show -(a:ℝ)*‖x‖ = -(b*‖x‖) + -b*‖x‖ by unfold b; ring,
    Real.exp_add, Real.exp_neg, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_comm] using he

section
variable {f g : Space → ℝ}
private theorem Decays.add (hf : Decays f) (hg : Decays g) :
    Decays (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 n
  obtain ⟨b,B,hb,hB,h'⟩ := hg.2 n
  refine ⟨min a b,A+B,lt_min ha hb,add_nonneg hA hB,fun x => ?_⟩
  rw [add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ((h x).trans ?_) ((h' x).trans ?_)
  · gcongr; exact min_le_left _ _
  · gcongr; exact min_le_right _ _

private theorem Decays.scale (hf : Decays f) (c : ℝ) : Decays (fun x => c * f x) := by
  refine ⟨measurable_const.mul hf.1, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 n
  refine ⟨a,‖c‖*A,ha,by positivity,fun x => ?_⟩
  rw [norm_mul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

private theorem Decays.sub (hf : Decays f) (hg : Decays g) :
    Decays (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

private theorem Decays.coord (hf : Decays f) (i : Fin 3) : Decays (X i f) := by
  have hm := hf.1
  refine ⟨by unfold X; fun_prop, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 (n+1)
  refine ⟨a,A,ha,hA,fun x => ?_⟩
  rw [X, norm_mul, ← mul_assoc]
  refine le_trans ?_ (h x)
  rw [pow_succ]
  gcongr
  exact PiLp.norm_apply_le x i

private theorem unit_le (i : Fin 3) (x : Space) : ‖x i / ‖x‖‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [norm_div, norm_norm, div_le_one (norm_pos_iff.mpr hx)]
  exact PiLp.norm_apply_le x i

private theorem Decays.unit (hf : Decays f) (i : Fin 3) : Decays (U i f) := by
  have hm := hf.1
  refine ⟨by unfold U; fun_prop, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 n
  refine ⟨a,A,ha,hA,fun x => ?_⟩
  rw [U, norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (unit_le i x)) (by positivity)) (h x)

private theorem Decays.pair (hf : Decays f) (hg : Decays g) :
    Integrable (fun z : Space × Space => f z.1 * g z.2 / ‖z.1-z.2‖) := by
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 0
  obtain ⟨b,B,hb,hB,h'⟩ := hg.2 0
  have hm := hf.1
  have hm' := hg.1
  refine ((integrable_space_repulsion 0 0 ha hb).const_mul (A*B)).mono
    (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun z => ?_)
  simp only [pow_zero, one_mul] at h h'
  rw [norm_div, norm_mul, norm_norm]
  conv => rhs; rw [Real.norm_of_nonneg (by unfold radialPrimitive; positivity), ← mul_div_assoc]
  simp only [radialPrimitive, pow_zero, one_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h z.1) (h' z.2) (norm_nonneg _) (by positivity)

private theorem Cadd {h : Space → ℝ} (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    coulomb (fun x => f x + g x) h = coulomb f h + coulomb g h := by
  simp only [coulomb, add_mul, add_div]
  exact integral_add (hf.pair hh) (hg.pair hh)

private theorem Cscale (f g : Space → ℝ) (c : ℝ) :
    coulomb (fun x => c * f x) g = c * coulomb f g := by
  simp only [coulomb, mul_assoc, mul_div_assoc, integral_const_mul]

end

open scoped Topology InnerProductSpace

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem dnorm (x : Space) (hx : x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x + t • axis i‖) (x i / ‖x‖) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
  simpa [Real.sqrt_sq, norm_nonneg, mul_div_mul_left, axis, EuclideanSpace.inner_single_right]
    using h.norm_sq.sqrt (by simp [hx])

private theorem drad {F G : ℝ → ℝ} (h : ∀ r, HasDerivAt F (r * G r) r)
    (i : Fin 3) (x : Space) :
    HasLineDerivAt ℝ (fun x : Space => F ‖x‖) (x i * G ‖x‖) x (axis i) := by
  unfold HasLineDerivAt
  by_cases hx : x = 0
  · subst x
    have hz : HasDerivAt F 0 0 := by simpa using h 0
    have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.continuousAt (x := (0 : ℝ)) |>.tendsto
    rw [hasDerivAt_iff_tendsto]
    simpa [Function.comp_def, norm_smul, axis] using
      (hasDerivAt_iff_tendsto.mp hz).comp ht
  have hd := (h ‖x‖).comp_of_eq (0 : ℝ) (dnorm x hx i) (by simp)
  refine hd.congr_deriv ?_
  field_simp [norm_ne_zero_iff.mpr hx]

private theorem dcoord {F G : ℝ → ℝ} (h : ∀ r, HasDerivAt F (G r) r)
    (i j : Fin 3) (x : Space) :
    HasLineDerivAt ℝ (X j (fun x => F ‖x‖))
      ((if j = i then 1 else 0) * F ‖x‖ + x j * (x i / ‖x‖ * G ‖x‖)) x (axis i) := by
  unfold HasLineDerivAt X
  have he (t : ℝ) : (x + t • axis i) j = x j + t * (if j = i then 1 else 0) := by
    simp [axis]
  simp_rw [he]
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).continuousWithinAt
        (s := {0}ᶜ) |>.tendsto
    have hd := ((h 0).continuousAt.tendsto.comp ht).const_mul
      (if j = i then (1 : ℝ) else 0)
    simp only [PiLp.zero_apply, norm_zero, zero_mul, add_zero]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht' : t ≠ 0)
    simp [norm_smul, axis, ht']
  have hd := (h ‖x‖).comp_of_eq (0 : ℝ) (dnorm x hx i) (by simp)
  have hp := (((hasDerivAt_id' (0 : ℝ)).mul_const
    (if j = i then (1 : ℝ) else 0)).const_add (x j)).mul hd
  simpa [Function.comp_def, Pi.mul_def, mul_comm] using! hp

-- A simultaneous translation leaves the Coulomb kernel constant along each line,
-- including lines on the diagonal. Transfer a derivative between the two densities.
private theorem ibp {f g F G : Space → ℝ} (i : Fin 3)
    (hf : Decays f) (hg : Decays g) (hF : Decays F) (hG : Decays G)
    (df : ∀ x, HasLineDerivAt ℝ f (F x) x (axis i))
    (dg : ∀ y, HasLineDerivAt ℝ g (G y) y (axis i)) :
    coulomb F g = -coulomb f G := by
  let v := (axis i,axis i)
  let w (z : Space × Space) := ‖z.1-z.2‖
  have h (a b : Space → ℝ) (ha : Decays a) (hb : Decays b) :
      Integrable (fun z : Space × Space => a z.1 * (b z.2 / w z)) := by
    simpa only [← mul_div_assoc, w] using ha.pair hb
  have d (z : Space × Space) : HasLineDerivAt ℝ
      (fun p : Space × Space => g p.2 / w p) (G z.2 / w z) z v := by
    unfold HasLineDerivAt
    have hw (t : ℝ) : w (z + t • v) = w z := by
      simp [w, v]
    simp_rw [hw]
    exact (show HasDerivAt (fun t : ℝ => g (z.2 + t • axis i)) (G z.2) 0 from dg z.2).div_const (w z)
  let _ : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : Space × Space => f z.1) (f' := fun z => F z.1)
    (g := fun z => g z.2 / w z) (g' := fun z => G z.2 / w z) (v := v)
    (h F g hF hg) (h f G hf hG) (h f g hf hg) (fun z _ => df z.1) (fun z _ => d z)
  change (∫ z : Space × Space, f z.1 * (G z.2 / w z)) =
    -∫ z : Space × Space, F z.1 * (g z.2 / w z) at H
  simpa only [coulomb, w, ← mul_div_assoc, neg_neg] using congrArg Neg.neg H.symm

private theorem Csum {ι : Type} [Fintype ι] (f : ι → Space → ℝ) {g : Space → ℝ}
    (hf : ∀ i, Decays (f i)) (hg : Decays g) :
    (∑ i, coulomb g (f i)) = coulomb g (fun x => ∑ i, f i x) := by
  simp only [coulomb, Finset.mul_sum, Finset.sum_div]
  exact (integral_finsetSum _ (fun i _ => hg.pair (hf i))).symm

private theorem rotate (e : Space ≃ₗᵢ[ℝ] Space) (f g : Space → ℝ) :
    coulomb f g = coulomb (f ∘ e) (g ∘ e) := by
  let T := e.toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving (T.prodCongr T) := e.measurePreserving.prod e.measurePreserving
  unfold coulomb
  rw [← h.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change f (e z.1) * g (e z.2) / ‖e z.1 - e z.2‖ = _
  rw [← map_sub, e.norm_map]
  rfl

private def Iso (f : Space → ℝ) : Prop := ∀ (e : Space ≃ₗᵢ[ℝ] Space) x, f (e x) = f x
private theorem Iso.R (n : ℕ) (a : ℚ) : Iso (R n a) := by
  intro e x
  simp [Slater.R]

private theorem rotate_X {f g : Space → ℝ} (hf : Iso f) (hg : Iso g)
    (i j : Fin 3) :
    coulomb (X i f) (X i g) = coulomb (X j f) (X j g) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (x : Space) : e x i = x j := by
    change x ((Equiv.swap i j).symm i) = x j
    simp
  rw [rotate e]
  simp only [Function.comp_def, X, he, hf e, hg e]
  rfl

private theorem sq_norm (x : Space) : ∑ i, x i ^ 2 = ‖x‖^2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm

private theorem s_p {f g : Space → ℝ} (hf : Decays f) (hg : Decays g)
    (if' : Iso f) (ig : Iso g) (i : Fin 3) :
    coulomb f (X i (X i g)) = coulomb f (fun x => ‖x‖^2 * g x) / 3 := by
  have h (j : Fin 3) : coulomb f (X j (X j g)) = coulomb f (X i (X i g)) := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [rotate e]
    simp only [Function.comp_def, X, he, if' e, ig e]
    rfl
  have e := Csum (fun j => X j (X j g)) (fun j => (hg.coord j).coord j) hf
  have he (x : Space) : ∑ j, X j (X j g) x = ‖x‖^2 * g x := by
    simp only [X, ← mul_assoc, ← sq, ← Finset.sum_mul, sq_norm]
  simp_rw [h, he] at e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at e
  linarith only [e]

private theorem CaddR {f g h : Space → ℝ} (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    coulomb h (fun x => f x + g x) = coulomb h f + coulomb h g := by
  rw [coulomb_flip, Cadd hf hg hh, coulomb_flip f, coulomb_flip g]

private theorem CscaleR (f g : Space → ℝ) (c : ℝ) :
    coulomb f (fun x => c * g x) = c * coulomb f g := by
  rw [coulomb_flip, Cscale, coulomb_flip]

private theorem Cquad {f g : Space → ℝ} (hf : Decays f) (hg : Decays g) :
    coulomb (fun x => f x + g x) (fun x => f x + g x) +
      coulomb (fun x => f x - g x) (fun x => f x - g x) =
    2 * coulomb f f + 2 * coulomb g g := by
  have hm := hg.scale (-1)
  simp only [show (fun x => f x - g x) = fun x => f x + -1*g x by
    funext x; ring, Cadd hf hg (hf.add hg), Cadd hf hm (hf.add hm),
    CaddR hf hg hf, CaddR hf hg hg, CaddR hf hm hf, CaddR hf hm hm, Cscale, CscaleR]
  ring

-- Polarization along the two diagonals of a coordinate plane determines the
-- direct and exchange components of the fourth moment tensor.
private theorem diagonal_rotation {f : Space → ℝ} (hf : Iso f) (i j : Fin 3) (hij : i ≠ j)
    (s : ℝ) (hs : s^2 = 1) :
    let a := X i (X i f)
    let b := X j (X j f)
    let c := X i (X j f)
    let v := fun x => a x + b x + s*(2*c x)
    coulomb v v = 4 * coulomb a a := by
  let u := axis i + s • axis j
  have hn : ‖u‖^2 = 2 := by
    unfold u
    rw [norm_add_sq_real]
    simp [axis, norm_smul, hs, EuclideanSpace.inner_single_left, hij]
    norm_num
  let v := ‖u‖ • axis i
  let e := (ℝ ∙ (u - v))ᗮ.reflection
  have he : e u = v := Submodule.reflection_sub (by simp [v, axis, norm_smul])
  have hx (x : Space) : ‖u‖ * e x i = x i + s * x j := by
    have h := e.inner_map_map u x
    rw [he] at h
    simpa [v, u, axis, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left] using h
  let a := X i (X i f)
  have hv : (fun x => a x + X j (X j f) x + s*(2*X i (X j f) x)) =
      fun x => 2 * (a ∘ e) x := by
    funext x
    simp only [Function.comp_def, a, X, hf e]
    have h := congrArg (fun z : ℝ => z ^ 2) (hx x)
    dsimp only at h
    rw [mul_pow, hn, add_sq, mul_pow, hs] at h
    linear_combination -f x * h
  dsimp only
  rw [hv, Cscale, CscaleR, ← rotate]
  ring

private theorem diagonal_identity {f : Space → ℝ} (hf : Decays f) (hi : Iso f)
    {i j : Fin 3} (hij : i ≠ j) :
    coulomb (X i (X i f)) (X i (X i f)) =
    coulomb (X i (X i f)) (X j (X j f)) + 2 * coulomb (X i (X j f)) (X i (X j f)) := by
  let a := X i (X i f)
  let b := X j (X j f)
  let c := X i (X j f)
  have ha : Decays a := (hf.coord i).coord i
  have hb : Decays b := (hf.coord j).coord j
  have hc : Decays c := (hf.coord j).coord i
  have he : coulomb b b = coulomb a a := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [rotate e]
    simp only [Function.comp_def, b, a, X, he, hi e]
    rfl
  have he₁ := diagonal_rotation hi i j hij 1 (by norm_num)
  have he₂ := diagonal_rotation hi i j hij (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he₁ he₂
  have h := Cquad (ha.add hb) (hc.scale 2)
  rw [he₁, he₂, Cadd ha hb (ha.add hb), CaddR ha hb ha, CaddR ha hb hb, he,
    coulomb_flip b a, Cscale, CscaleR] at h
  change coulomb a a = coulomb a b + 2 * coulomb c c
  linarith only [h]

-- For n = 0, 1 this is a decaying primitive of r^(n+1) exp(-a r).
private def H (n : ℕ) (a : ℚ) (r : ℝ) : ℝ :=
  -(a:ℝ)⁻¹ * radialPrimitive (n+1) a r +
    (if n = 0 then -((a:ℝ)⁻¹^2) * radialPrimitive 0 a r
     else -(2*(a:ℝ)⁻¹^2) * radialPrimitive 1 a r +
          -(2*(a:ℝ)⁻¹^3) * radialPrimitive 0 a r)

private def anti (n : ℕ) (a : ℚ) (x : Space) := H n a ‖x‖

private theorem anti_decay (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (anti n a) := by
  unfold anti H
  by_cases he : n = 0 <;> simp only [he, ↓reduceIte]
  · exact ((decay_R _ ha).scale _).add ((decay_R _ ha).scale _)
  exact ((decay_R _ ha).scale _).add (((decay_R _ ha).scale _).add ((decay_R _ ha).scale _))

private theorem anti_iso (n : ℕ) (a : ℚ) : Iso (anti n a) := by
  intro e x
  simp [anti]

private theorem H_deriv (n : ℕ) (hn : n ≤ 1) {a : ℚ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (H n a) (r * radialPrimitive n a r) r := by
  have h : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd := fun k (c : ℝ) => (radialPrimitive_deriv k a r).const_mul c
  interval_cases n
  · convert (hd 1 (-(a:ℝ)⁻¹)).add (hd 0 (-((a:ℝ)⁻¹^2))) using 1
    · rfl
    simp [radialSlope, radialPrimitive]
    field_simp
    ring
  · convert (hd 2 (-(a:ℝ)⁻¹)).add
      ((hd 1 (-(2*(a:ℝ)⁻¹^2))).add (hd 0 (-(2*(a:ℝ)⁻¹^3)))) using 1
    · rfl
    norm_num [radialSlope, radialPrimitive]
    field_simp
    ring

private theorem direction_sum (x : Space) : ∑ i, x i * (x i / ‖x‖) = ‖x‖ := by
  simp only [← mul_div_assoc, ← sq, ← Finset.sum_div, sq_norm]
  by_cases h : x = 0
  · simp [h]
  field_simp [norm_ne_zero_iff.mpr h]

private def slope (n : ℕ) (a : ℚ) (x : Space) := radialSlope n a ‖x‖

private theorem slope_decay (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (slope n a) :=
  ((decay_R _ ha).scale _).sub ((decay_R _ ha).scale _)

private def dX (n : ℕ) (a : ℚ) (i j : Fin 3) (x : Space) :=
  (if j = i then 1 else 0) * R n a x + X j (U i (slope n a)) x

private theorem decay_dX (n : ℕ) {a : ℚ} (ha : 0 < a) (i j : Fin 3) :
    Decays (dX n a i j) :=
  ((decay_R _ ha).scale _).add (((slope_decay n ha).unit i).coord j)

private theorem div_X (n : ℕ) (a : ℚ) (x : Space) :
    ∑ i, dX n a i i x = ((n:ℝ) + 3) * R n a x + -(a:ℝ) * R (n+1) a x := by
  simp only [dX, X, U, ite_true, one_mul, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul, direction_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, slope, radialSlope, R, radialPrimitive]
  cases n <;> simp only [Nat.succ_sub_one, Nat.cast_zero, pow_succ] <;> ring

-- Contract one derivative with the corresponding Cartesian coordinate.
private theorem dipole (n m : ℕ) (hn : n ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin 3) :
    3 * coulomb (X i (R n a)) (X i (R m b)) =
      -(((m:ℝ)+3) * coulomb (anti n a) (R m b) +
        -(b:ℝ) * coulomb (anti n a) (R (m+1) b)) := by
  have h (j : Fin 3) := ibp j (anti_decay n ha) ((decay_R m hb).coord j)
    ((decay_R n ha).coord j) (decay_dX m hb j j) (drad (H_deriv n hn ha) j)
    (dcoord (radialPrimitive_deriv m b) j j)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  simp_rw [fun j => rotate_X (Iso.R n a) (Iso.R m b) j i] at e
  rw [Finset.sum_neg_distrib, Csum _ (fun j => decay_dX m hb j j) (anti_decay n ha)] at e
  simp_rw [div_X] at e
  rw [CaddR ((decay_R m hb).scale _) ((decay_R (m+1) hb).scale _) (anti_decay n ha),
    CscaleR, CscaleR] at e
  simpa using e

private theorem times_coord {f : Space → ℝ} (i j : Fin 3) {x : Space} {v : ℝ}
    (h : HasLineDerivAt ℝ f v x (axis i)) :
    HasLineDerivAt ℝ (X j f) ((if j = i then 1 else 0)*f x + x j * v) x (axis i) := by
  unfold HasLineDerivAt X
  have he (t : ℝ) : (x + t • axis i) j = x j + t * (if j = i then 1 else 0) := by
    simp [axis]
  simp_rw [he]
  unfold HasLineDerivAt at h
  convert (((hasDerivAt_id' (0 : ℝ)).mul_const
    (if j = i then (1 : ℝ) else 0)).const_add (x j)).mul h using 1
  simp

-- The second contraction gives the quadrupole trace in terms of dipoles.
private theorem quadrupole_trace {a : ℚ} (ha : 0 < a) (j : Fin 3) :
    let f := R 0 a
    let g := anti 0 a
    (∑ i, coulomb (X i (X j f)) (X i (X j f))) =
      -coulomb g (X j (X j f)) -
      coulomb (X j g) (fun x => 4 * X j f x + -(a:ℝ) * X j (R 1 a) x) := by
  intro f g
  let D (i : Fin 3) (x : Space) := X j f x + X i (dX 0 a i j) x
  have hf : Decays f := decay_R _ ha
  have hg : Decays g := anti_decay _ ha
  have hd (i : Fin 3) : Decays (D i) :=
    (hf.coord j).add ((decay_dX 0 ha i j).coord i)
  have h (i : Fin 3) : (if j = i then (1 : ℝ) else 0) * coulomb g (X i (X j f)) +
      coulomb (X i (X j f)) (X i (X j f)) = -coulomb (X j g) (D i) := by
    let t : ℝ := if j = i then 1 else 0
    have he (x : Space) : HasLineDerivAt ℝ (X j g) (t*g x + X i (X j f) x) x (axis i) := by
      have hh := times_coord i j (drad (H_deriv 0 (by decide) ha) i x)
      convert hh using 1
      · rfl
      change t * g x + x i * (x j * f x) = t * g x + x j * (x i * f x)
      ring
    have he' (x : Space) : HasLineDerivAt ℝ (X i (X j f)) (D i x) x (axis i) := by
      have hh := times_coord i i (dcoord (radialPrimitive_deriv 0 a) i j x)
      simpa only [ite_true, one_mul] using! hh
    rw [← Cscale, ← Cadd (hg.scale t) ((hf.coord j).coord i) ((hf.coord j).coord i)]
    exact ibp i (hg.coord j) ((hf.coord j).coord i) ((hg.scale t).add ((hf.coord j).coord i))
      (hd i) he he'
  have he (x : Space) : ∑ i, D i x = 4 * X j f x + -(a:ℝ) * X j (R 1 a) x := by
    have hx (i : Fin 3) : D i x = X j f x + (if j = i then X j f x else 0) +
        x i * (x i / ‖x‖) * (x j * slope 0 a x) := by
      unfold D dX X U f
      split
      next hji => rw [hji]; ring
      ring
    simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, direction_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp [X, f, slope, radialSlope, R, radialPrimitive]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Csum D hd (hg.coord j)] at hs
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he] at hs
  linarith only [hs]

private theorem quadrupole {a : ℚ} (ha : 0 < a) (i j : Fin 3) (hne : i ≠ j) :
    let f := R 0 a
    let A := coulomb (X j (X j f)) (X j (X j f))
    let B := coulomb (X i (X j f)) (X i (X j f))
    let D := coulomb (X i (X i f)) (X j (X j f))
    let T := ∑ k, coulomb (X k (X j f)) (X k (X j f))
    A = D + 2 * B ∧ T = A + 2 * B ∧
      A + 2 * D = coulomb (R 2 a) (R 2 a) / 3 := by
  intro f A B D T
  have hf : Decays f := decay_R _ ha
  have hi : Iso f := Iso.R _ _
  have hd (k : Fin 3) (h : k ≠ j) :
      coulomb (X k (X k f)) (X j (X j f)) = D ∧
      coulomb (X k (X j f)) (X k (X j f)) = B := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k i)
    have he (x : Space) : e x k = x i := by
      change x ((Equiv.swap k i).symm k) = x i
      simp
    have he' (x : Space) : e x j = x j := by
      change x ((Equiv.swap k i).symm j) = x j
      simp [Equiv.swap_apply_of_ne_of_ne h.symm hne.symm]
    constructor <;> rw [rotate e] <;>
      simp only [D, B, Function.comp_def, X, he, he', hi e] <;> rfl
  have sum (F : Fin 3 → ℝ) (c : ℝ) (h : ∀ k, k ≠ j → F k = c) :
      ∑ k, F k = F j + 2*c := by
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ j),
      Finset.sum_congr rfl (fun k hk => h k (Finset.mem_erase.mp hk).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨?_, sum _ B (fun k h => (hd k h).2), ?_⟩
  · have h := diagonal_identity hf hi hne.symm
    have hc : X j (X i f) = X i (X j f) := by funext x; unfold X; ring
    rw [hc, coulomb_flip (X j (X j f)) (X i (X i f))] at h
    exact h
  · have hr (x : Space) : ‖x‖^2 * f x = R 2 a x := by simp [R,f,radialPrimitive]
    have he := s_p (decay_R 2 ha) hf (Iso.R _ _) hi j
    simp_rw [hr] at he
    rw [← he, coulomb_flip, ← sum (fun k => coulomb (X k (X k f)) (X j (X j f)))
      D (fun k h => (hd k h).1)]
    simp_rw [fun k => coulomb_flip (X k (X k f)) (X j (X j f))]
    rw [Csum _ (fun k => (hf.coord k).coord k) ((hf.coord j).coord j)]
    simp only [X, ← mul_assoc, ← sq, ← Finset.sum_mul, sq_norm, hr]

private def area : ℝ := 4 * Real.pi

private def shell (i j : ℕ) (a b : ℚ) : ℚ :=
  triangular (i+1) (j+2) a b + triangular (j+1) (i+2) b a

private def dip (i j : ℕ) (a b : ℚ) : ℚ :=
  triangular (i+1) (j+4) a b + triangular (j+1) (i+4) b a

private def quad (a : ℚ) : ℚ := 2 * triangular 1 6 a a

private theorem Crad (n m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (R n a) (R m b) = area^2 * ↑(shell n m a b) := by
  exact (integral_prod _ ((decay_R n ha).pair (decay_R m hb))).trans (space_repulsion n m ha hb)

private theorem Canti0 (m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (anti 0 a) (R m b) = area^2 *
      ↑(-a⁻¹ * shell 1 m a b + -(a⁻¹^2) * shell 0 m a b) := by
  have he : anti 0 a = fun x => -(a:ℝ)⁻¹ * R 1 a x + -((a:ℝ)⁻¹^2) * R 0 a x := rfl
  rw [he, Cadd ((decay_R 1 ha).scale _) ((decay_R 0 ha).scale _) (decay_R _ hb),
    Cscale, Cscale, Crad _ _ ha hb, Crad _ _ ha hb]
  push_cast
  ring

private theorem Canti1 (m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (anti 1 a) (R m b) = area^2 *
      ↑((-a⁻¹ * shell 2 m a b +
        (-(2*a⁻¹^2) * shell 1 m a b + -(2*a⁻¹^3) * shell 0 m a b)) : ℚ) := by
  have he : anti 1 a = fun x => -(a:ℝ)⁻¹ * R 2 a x +
      (-(2*(a:ℝ)⁻¹^2) * R 1 a x + -(2*(a:ℝ)⁻¹^3) * R 0 a x) := rfl
  rw [he, Cadd ((decay_R 2 ha).scale _) (((decay_R 1 ha).scale _).add
    ((decay_R 0 ha).scale _)) (decay_R _ hb),
    Cadd ((decay_R 1 ha).scale _) ((decay_R 0 ha).scale _) (decay_R _ hb)]
  simp only [Cscale, Crad _ _ ha hb]
  push_cast
  ring

private theorem dip_algebra0 (m : ℕ) (hm : m ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    -(((m:ℚ)+3) * (-a⁻¹ * shell 1 m a b + -(a⁻¹^2) * shell 0 m a b) +
        -b * (-a⁻¹ * shell 1 (m+1) a b + -(a⁻¹^2) * shell 0 (m+1) a b)) =
      dip 0 m a b / 3 := by
  interval_cases m <;>
    norm_num [shell, dip, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
      add_comm b a] <;> field_simp <;> ring

set_option maxHeartbeats 5000000 in
private theorem dip_algebra1 (m : ℕ) (hm : m ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    let v (k : ℕ) := -a⁻¹ * shell 2 k a b +
      (-(2*a⁻¹^2) * shell 1 k a b + -(2*a⁻¹^3) * shell 0 k a b);
    -(((m:ℚ)+3) * v m + -b * v (m+1)) = dip 1 m a b / 3 := by
  interval_cases m <;>
    norm_num [shell, dip, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
      add_comm b a] <;> field_simp <;> ring

private theorem Cdip (n m : ℕ) (hn : n ≤ 1) (hm : m ≤ 1) {a b : ℚ}
    (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    coulomb (X i (R n a)) (X i (R m b)) = area^2 * ↑(dip n m a b) / 9 := by
  have h := dipole n m hn ha hb i
  interval_cases n
  · rw [Canti0 _ ha hb, Canti0 _ ha hb] at h
    have e := congrArg (fun x : ℚ => (x : ℝ)) (dip_algebra0 m hm ha hb)
    push_cast at h e
    linear_combination h / 3 + area^2 / 3 * e
  · rw [Canti1 _ ha hb, Canti1 _ ha hb] at h
    have e := congrArg (fun x : ℚ => (x : ℝ)) (dip_algebra1 m hm ha hb)
    dsimp only at e
    push_cast at h e
    linear_combination h / 3 + area^2 / 3 * e

private theorem trace_algebra {a : ℚ} (ha : 0 < a) :
    -(-a⁻¹ * shell 1 2 a a + -(a⁻¹^2) * shell 0 2 a a)/3 -
      (4 * (-a⁻¹ * (dip 1 0 a a/9) + -(a⁻¹^2) * (dip 0 0 a a/9)) +
        -a * (-a⁻¹ * (dip 1 1 a a/9) + -(a⁻¹^2) * (dip 0 1 a a/9))) =
      shell 2 2 a a/9 + 2*quad a/45 := by
  norm_num [shell, dip, quad, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
    ← two_mul]
  field_simp
  ring

private theorem CantiDip (m : ℕ) (hm : m ≤ 1) {a : ℚ} (ha : 0 < a) (i : Fin 3) :
    coulomb (X i (anti 0 a)) (X i (R m a)) =
      area^2 * ↑((-a⁻¹ * (dip 1 m a a / 9) + -(a⁻¹^2) * (dip 0 m a a / 9)) : ℚ) := by
  have he : X i (anti 0 a) = fun x =>
      -(a:ℝ)⁻¹ * X i (R 1 a) x + -((a:ℝ)⁻¹^2) * X i (R 0 a) x := by
    funext x
    change x i * (-(a:ℝ)⁻¹ * R 1 a x + -((a:ℝ)⁻¹^2) * R 0 a x) = _
    unfold X
    ring
  rw [he, Cadd (((decay_R 1 ha).coord i).scale _) (((decay_R 0 ha).coord i).scale _)
    ((decay_R _ ha).coord i), Cscale, Cscale,
    Cdip 1 m (by decide) hm ha ha, Cdip 0 m (by decide) hm ha ha]
  push_cast
  ring

private theorem Ctrace {a : ℚ} (ha : 0 < a) (j : Fin 3) :
    (∑ i, coulomb (X i (X j (R 0 a))) (X i (X j (R 0 a)))) =
      area^2 * (↑(shell 2 2 a a)/9 + 2*↑(quad a)/45) := by
  have ht := quadrupole_trace ha j
  have hr : (fun x => ‖x‖^2 * R 0 a x) = R 2 a := by funext x; simp [R,radialPrimitive]
  dsimp only at ht
  rw [ht, s_p (anti_decay 0 ha) (decay_R 0 ha) (anti_iso _ _) (Iso.R _ _), hr,
    Canti0 _ ha ha,
    CaddR (((decay_R 0 ha).coord j).scale _) (((decay_R 1 ha).coord j).scale _)
      ((anti_decay 0 ha).coord j), CscaleR, CscaleR, CantiDip 0 (by decide) ha,
    CantiDip 1 (by decide) ha]
  have e := congrArg (fun x : ℚ => (x : ℝ)) (trace_algebra ha)
  push_cast at e ⊢
  linear_combination area^2 * e

-- Each unnormalized Cartesian p density has a 1/3 angular factor. The two
-- factors explain the 1/9 in the monopole and the 1/75 = (3/25)/9 in exchange.
private theorem Cpp_ne {a : ℚ} (ha : 0 < a) {i j : Fin 3} (h : i ≠ j) :
    let f := R 0 a
    coulomb (X i (X i f)) (X j (X j f)) =
      area^2 * (↑(shell 2 2 a a)/9 - 2*↑(quad a)/225) ∧
    coulomb (X i (X j f)) (X i (X j f)) = area^2 * ↑(quad a)/75 ∧
    coulomb (X j (X j f)) (X j (X j f)) =
      area^2 * (↑(shell 2 2 a a)/9 + 4*↑(quad a)/225) := by
  obtain ⟨h₁,h₂,h₃⟩ := quadrupole ha i j h
  rw [Ctrace ha j] at h₂
  rw [Crad _ _ ha ha] at h₃
  dsimp only
  constructor
  · linarith only [h₁,h₂,h₃]
  constructor <;> linarith only [h₁,h₂,h₃]

private def scaled (c : ℝ) (u : Orbital) : Orbital :=
  ⟨fun x => c * u.f x, fun d x => c * u.df d x⟩

private theorem Regular.scaled {u : Orbital} (hu : Regular u) (c : ℝ) :
    Regular (Slater.scaled c u) := by
  simp only [Slater.scaled, Regular, Complex.ofReal_mul]
  refine ⟨hu.1.const_mul _, fun d => (hu.2.1 d).const_mul _, ?_⟩
  intro d φ hφ hc
  simp only [mul_assoc, integral_const_mul, hu.2.2 d φ hφ hc, mul_neg]

private def difference (u v : Orbital) : Orbital :=
  ⟨fun x => u.f x - v.f x, fun d x => u.df d x - v.df d x⟩

private theorem Regular.diff {u v : Orbital} (hu : Regular u) (hv : Regular v) :
    Regular (difference u v) := by
  simp only [difference, Regular, Complex.ofReal_sub]
  refine ⟨hu.1.sub hv.1, fun d => (hu.2.1 d).sub (hv.2.1 d), ?_⟩
  intro d φ hφ hc
  simp only [sub_mul]
  have ht := test_deriv_memLp hφ hc (EuclideanSpace.single d 1)
  rw [integral_sub, integral_sub, hu.2.2 d φ hφ hc, hv.2.2 d φ hφ hc]
  · ring
  · exact (hu.2.1 d).integrable_mul (test_memLp hφ hc)
  · exact (hv.2.1 d).integrable_mul (test_memLp hφ hc)
  · exact hu.1.integrable_mul ht
  · exact hv.1.integrable_mul ht

private def radialOrb (n : ℕ) (a : ℚ) : Orbital :=
  ⟨R n a, fun d x => slope n a x * (x d / ‖x‖)⟩

private theorem regular_radial (n : ℕ) {a : ℚ} (ha : 0 < a) : Regular (radialOrb n a) :=
  have h : 0 < (a : ℝ) := by exact_mod_cast ha
  ⟨slater_memLp n h, slaterGradient_memLp n h, slater_weakDerivative n h⟩

private def cartesian (a : ℚ) (i : Fin 3) : Orbital :=
  ⟨X i (R 0 a), fun d => dX 0 a d i⟩

private theorem Decays.mem {f : Space → ℝ} (hf : Decays f) :
    MemLp (fun x => (f x : ℂ)) 2 := by
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 0
  refine ((slater_memLp 0 ha).const_mul (A:ℂ)).mono
    ((Complex.continuous_ofReal.measurable.comp hf.1).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simpa only [slaterOrbital, radialPrimitive, norm_mul, pow_zero, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (Real.exp_pos _).le] using h x

private theorem regular_p {a : ℚ} (ha : 0 < a) (i : Fin 3) : Regular (cartesian a i) := by
  have hf := ((decay_R 0 ha).coord i).mem
  have hd := fun d => (decay_dX 0 ha d i).mem
  refine ⟨hf, hd, ?_⟩
  intro d φ hφ hc
  let f := (cartesian a i).f
  let g := (cartesian a i).df d
  let v := axis d
  have h₁ : ∀ x, HasLineDerivAt ℝ (fun x => (f x : ℂ)) (g x : ℂ) x v :=
    fun x => HasDerivAt.ofReal_comp (show HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0
      from dcoord (radialPrimitive_deriv 0 a) d i x)
  have h₂ : ∀ x, HasLineDerivAt ℝ (fun x => (φ x : ℂ))
      (Complex.ofReal (lineDeriv ℝ φ x v)) x v := fun x =>
    HasDerivAt.ofReal_comp (show HasDerivAt (fun t : ℝ => φ (x + t • v))
      (lineDeriv ℝ φ x v) 0 from
        (((hφ.differentiable (by simp)) x).lineDifferentiableAt (v := v)).hasLineDerivAt)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun x => (f x : ℂ)) (f' := fun x => (g x : ℂ))
    (g := fun x => (φ x : ℂ)) (g' := fun x => Complex.ofReal (lineDeriv ℝ φ x v))
    ((hd d).integrable_mul (test_memLp hφ hc)) (hf.integrable_mul (test_deriv_memLp hφ hc v))
    (hf.integrable_mul (test_memLp hφ hc)) (fun x _ => h₁ x) (fun x _ => h₂ x)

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

private theorem prodR (i j : ℕ) (t u : ℚ) (x : Space) :
    R i t x * R j u x = R (i+j) (t+u) x := by
  simp only [R, radialPrimitive_mul, Rat.cast_add]

private theorem massR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (R i t) (area * (moment (i+2) t : ℝ)) := by
  have h := space_moment i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold area moment
  push_cast
  rw [mul_div_assoc]

private theorem nuclearR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (fun x => R i t x / ‖x‖) (area * (moment (i+1) t : ℝ)) := by
  have h := space_moment_div_norm i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold area moment
  push_cast
  rw [mul_div_assoc]
private def projected (a b : ℚ) :=
  difference (radialOrb 1 b) (scaled (projection a b) (radialOrb 0 a))

private theorem reg_proj {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : Regular (projected a b) :=
  (regular_radial 1 hb).diff ((regular_radial 0 ha).scaled _)

private def mass (u : Orbital) := ∫ x, u.f x ^ 2

private theorem s_sq (a b : ℚ) (x : Space) :
    (projected a b).f x ^ 2 =
    (R 2 (b+b) x + (-2 * (projection a b : ℝ)) * R 1 (a+b) x) +
      (projection a b : ℝ)^2 * R 0 (a+a) x := by
  change (R 1 b x - (projection a b : ℝ) * R 0 a x)^2 = _
  rw [← prodR 1 1 b b, ← prodR 0 1 a b, ← prodR 0 0 a a]
  ring

private theorem mass_s {a : ℚ} (ha : 0 < a) :
    mass (radialOrb 0 a) = area * ↑(overlap (core a) (core a) 2) := by
  simp only [mass, radialOrb, sq, prodR]
  rw [(massR 0 (add_pos ha ha)).2]
  simp [overlap, core]

private theorem nuc_s {a : ℚ} (ha : 0 < a) :
    nuclear (radialOrb 0 a) = area * ↑(overlap (core a) (core a) 1) := by
  simp only [nuclear, radialOrb, sq, prodR]
  rw [(nuclearR 0 (add_pos ha ha)).2]
  simp [overlap, core]

private theorem mass_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    mass (projected a b) = area * ↑(overlap (valence a b) (valence a b) 2) := by
  let c : ℝ := projection a b
  have e := ((massR 2 (add_pos hb hb)).add ((massR 1 (add_pos ha hb)).scale (-2*c))).add
    ((massR 0 (add_pos ha ha)).scale (c^2))
  exact (e.eq (g := fun x => (projected a b).f x ^ 2) (fun x => (s_sq a b x).symm)
    (t := area * ↑(overlap (valence a b) (valence a b) 2)) (by
      norm_num [overlap, valence, c, add_comm b a]; ring)).2

private theorem nuc_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    nuclear (projected a b) = area * ↑(overlap (valence a b) (valence a b) 1) := by
  let c : ℝ := projection a b
  have e := ((nuclearR 2 (add_pos hb hb)).add ((nuclearR 1 (add_pos ha hb)).scale (-2*c))).add
    ((nuclearR 0 (add_pos ha ha)).scale (c^2))
  exact (e.eq (g := fun x => (projected a b).f x ^ 2 / ‖x‖)
    (fun x => by rw [s_sq]; unfold c; ring)
    (t := area * ↑(overlap (valence a b) (valence a b) 1)) (by
      norm_num [overlap, valence, c, add_comm b a]; ring)).2

private theorem kinetic_rad {u : Orbital} (hu : Regular u)
    (v : Space → ℝ) (h : ∀ d x, u.df d x = v x * (x d / ‖x‖)) :
    kinetic u = ∫ x, v x ^ 2 := by
  have hg (d : Fin 3) : Integrable fun x => u.df d x ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (hu.2.1 d).norm.integrable_sq
  rw [kinetic, ← integral_finsetSum _ (fun d _ => hg d)]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  simp only [h, mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div, sq_norm,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), mul_one]

private def kin (l : List Primitive) (k : ℕ) :=
  overlap (derivative l) (derivative l) 0 + ((k:ℚ) * (k+1)) * overlap l l 0

private theorem kin_s {a : ℚ} (ha : 0 < a) :
    kinetic (radialOrb 0 a) = area * ↑(kin (core a) 0) := by
  rw [kinetic_rad (regular_radial 0 ha) (slope 0 a) (fun _ _ => rfl)]
  have he (x : Space) : slope 0 a x ^ 2 = (a:ℝ)^2 * R 0 (a+a) x := by
    rw [← prodR 0 0 a a]
    simp [slope, radialSlope, R]
    ring
  simp_rw [he, integral_const_mul, (massR 0 (add_pos ha ha)).2]
  have hk : kin (core a) 0 = a^2 * moment 2 (a+a) := by
    norm_num [kin,core,derivative,overlap,moment,Nat.factorial]
    field_simp
    ring
  rw [hk]
  push_cast
  ring

private theorem kin_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    kinetic (projected a b) = area * ↑(kin (valence a b) 0) := by
  let c : ℝ := projection a b
  let v (x : Space) := R 0 b x - (b : ℝ) * R 1 b x + c * (a : ℝ) * R 0 a x
  rw [kinetic_rad (reg_proj ha hb) v (by
    intro d x
    simp [projected, difference, radialOrb, scaled, slope, v, c, radialSlope, R]
    ring)]
  have h₀ := massR 0 (add_pos hb hb)
  have h₁ := (massR 1 (add_pos hb hb)).scale (-2 * (b : ℝ))
  have h₂ := (massR 2 (add_pos hb hb)).scale ((b : ℝ)^2)
  have h₃ := (massR 0 (add_pos ha hb)).scale (2 * c * (a : ℝ))
  have h₄ := (massR 1 (add_pos ha hb)).scale (-2 * b * c * (a : ℝ))
  have h₅ := (massR 0 (add_pos ha ha)).scale ((c * (a : ℝ))^2)
  have ht : kin (valence a b) 0 = moment 2 (b+b) - 2*b*moment 3 (b+b) + b^2*moment 4 (b+b) +
      2*projection a b*a*moment 2 (a+b) - 2*b*projection a b*a*moment 3 (a+b) +
      (projection a b*a)^2*moment 2 (a+a) := by
    norm_num [kin, valence, derivative, overlap, add_comm b a, moment, Nat.factorial]
    field_simp
    ring
  rw [ht]
  have e := ((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅
  refine Eq.trans ?_ (e.2.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [v]
    rw [← prodR 0 0 b b, ← prodR 0 1 b b, ← prodR 1 1 b b,
      ← prodR 0 0 a b, ← prodR 0 1 a b, ← prodR 0 0 a a]
    ring
  · unfold c
    push_cast
    ring

private theorem coord_avg (g : Space → ℝ) (hg : Iso g)
    (hi : ∀ i : Fin 3, Integrable fun x : Space => (x i)^2 * g x) (i : Fin 3) :
    (∫ x : Space, (x i)^2 * g x) = (∫ x : Space, ‖x‖^2 * g x) / 3 := by
  have h (j : Fin 3) : (∫ x : Space, (x j)^2 * g x) = ∫ x : Space, (x i)^2 * g x := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
    simp_rw [he, hg e]
  have he := integral_finsetSum Finset.univ (fun j _ => hi j)
  simp only [← Finset.sum_mul, sq_norm, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
  linarith only [he]

private theorem coord_integral (g : Space → ℝ) (hg : Iso g)
    (hn : ∀ x, 0 ≤ g x) (hm : Measurable g) {z : ℝ}
    (hi : Eval (fun x => ‖x‖^2 * g x) z) (i : Fin 3) :
    Eval (fun x : Space => (x i)^2 * g x) (z/3) := by
  have h (j : Fin 3) : Integrable fun x : Space => (x j)^2 * g x := by
    refine hi.1.mono_nonneg (by apply Measurable.aestronglyMeasurable; fun_prop)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hn _))
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right ?_ (hn _))
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le x j))
  exact ⟨h i,(coord_avg g hg h i).trans (by rw [hi.2])⟩

private theorem coord_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    Eval (fun x : Space => x i ^ 2 * R 0 (d+d) x)
      (area * ↑(moment 4 (d+d)) / 3) := by
  refine coord_integral _ (Iso.R _ _) (by intro x; unfold R radialPrimitive; positivity)
    (decay_R _ (add_pos hd hd)).1 ?_ i
  exact (massR 2 (add_pos hd hd)).eq (fun x => by simp [R,radialPrimitive]) rfl

private theorem coord_p_div {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    Eval (fun x : Space => x i ^ 2 * (R 0 (d+d) x / ‖x‖))
      (area * ↑(moment 3 (d+d)) / 3) := by
  refine coord_integral (fun x => R 0 (d+d) x / ‖x‖)
    (by intro e x; simp [R]) (by intro x; unfold R radialPrimitive; positivity)
    (by unfold R radialPrimitive; fun_prop) ?_ i
  exact (nuclearR 2 (add_pos hd hd)).eq (fun x => by simp [R,radialPrimitive,mul_div_assoc]) rfl

private theorem mass_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    mass (cartesian d i) = area/3 * ↑(overlap (angular d) (angular d) 2) := by
  unfold mass
  refine Eq.trans ?_ ((coord_p hd i).2.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [cartesian, X, ← prodR 0 0 d d]
      ring
  norm_num [overlap,angular]
  ring

private theorem nuc_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    nuclear (cartesian d i) = area/3 * ↑(overlap (angular d) (angular d) 1) := by
  unfold nuclear
  refine Eq.trans ?_ ((coord_p_div hd i).2.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [cartesian, X, ← prodR 0 0 d d]
      ring
  norm_num [overlap,angular]
  ring

private theorem kin_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    kinetic (cartesian d i) = area/3 * ↑(kin (angular d) 1) := by
  have hi (j : Fin 3) : Integrable fun x => (cartesian d i).df j x ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      ((regular_p hd i).2.1 j).norm.integrable_sq
  rw [kinetic, ← integral_finsetSum _ (fun j _ => hi j)]
  have he := ((massR 0 (add_pos hd hd)).add
    ((coord_p_div hd i).scale (-2 * (d:ℝ)))).add ((coord_p hd i).scale ((d:ℝ)^2))
  refine Eq.trans ?_ (he.2.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have h (j : Fin 3) : (cartesian d i).df j x ^ 2 =
        (if i = j then R 0 (d+d) x else 0) +
        (if i = j then -2 * (d:ℝ) * (x i^2 * (R 0 (d+d) x / ‖x‖)) else 0) +
        (d:ℝ)^2 * (x i^2 * R 0 (d+d) x) * (x j^2 / ‖x‖^2) := by
      rw [← prodR 0 0 d d]
      by_cases hji : i = j
      · subst j
        simp [cartesian,dX,slope,radialSlope,X,U,R]
        ring
      simp [cartesian,dX,slope,radialSlope,X,U,R,hji]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.mul_sum, ← Finset.sum_div, sq_norm,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), mul_one]
  · norm_num [kin,angular,derivative,overlap,moment,Nat.factorial]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
    ring

private def normalized (u : Orbital) := scaled (Real.sqrt (mass u))⁻¹ u

private theorem mass_pos {u : Orbital} (hu : Regular u)
    (hc : Continuous u.f) {x : Space} (hx : u.f x ≠ 0) : 0 < mass u := by
  apply integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) _
    (fun y => sq_nonneg (u.f y)) (pow_ne_zero 2 hx)
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using! hu.1.norm.integrable_sq

private theorem ms_pos {a : ℚ} (ha : 0 < a) : 0 < mass (radialOrb 0 a) := by
  apply mass_pos (regular_radial 0 ha) _ (x := 0)
  · simp [radialOrb, R, radialPrimitive]
  · unfold radialOrb R radialPrimitive
    fun_prop

private theorem mv_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < mass (projected a b) := by
  have hp : (projection a b : ℝ) ≠ 0 := by
    exact_mod_cast (show (projection a b : ℚ) ≠ 0 by unfold projection; positivity)
  apply mass_pos (reg_proj ha hb) _ (x := 0)
  · simp [projected, difference, scaled, radialOrb, R, radialPrimitive, hp]
  · simp only [projected, difference, scaled, radialOrb, R, radialPrimitive]
    fun_prop

private theorem mp_pos {d : ℚ} (hd : 0 < d) (i : Fin 3) : 0 < mass (cartesian d i) := by
  rw [mass_p hd]
  norm_num [overlap, angular, area, moment, Nat.factorial]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  positivity

private theorem energy_normalized {u : Orbital} (hu : 0 < mass u)
    (l : List Primitive) (ell Z : ℕ) (A : ℝ)
    (hm : mass u = A * ↑(overlap l l 2))
    (hn : nuclear u = A * ↑(overlap l l 1))
    (hk : kinetic u = A * ↑(kin l ell)) :
    oneEnergy Z (normalized u) = ↑(oneBody Z ell l) := by
  have e : oneEnergy Z (normalized u) =
      (kinetic u / 2 - Z * nuclear u) / mass u := by
    simp only [oneEnergy, normalized, scaled, kinetic, nuclear, mul_pow, inv_pow,
      Real.sq_sqrt hu.le, mul_div_assoc, integral_const_mul, ← Finset.mul_sum]
    ring
  rw [e, hk, hn, hm]
  have ha : A ≠ 0 := left_ne_zero_of_mul (hm.symm.trans_ne hu.ne')
  unfold kin oneBody
  push_cast
  ring_nf
  field_simp

private theorem direct_normalized {u v : Orbital} (hu : 0 < mass u) (hv : 0 < mass v) :
    direct (normalized u) (normalized v) = direct u v / (mass u * mass v) := by
  unfold normalized direct scaled
  dsimp only
  have h (w : Orbital) (hw : 0 < mass w) (x : Space) :
      (Real.sqrt (mass w))⁻¹ * w.f x * ((Real.sqrt (mass w))⁻¹ * w.f x) =
        (mass w)⁻¹ * (w.f x * w.f x) := by
    rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt hw.le]
  simp_rw [h u hu, h v hv]
  rw [Cscale, CscaleR]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

private theorem exchange_normalized {u v : Orbital} (hu : 0 < mass u) (hv : 0 < mass v) :
    exchange (normalized u) (normalized v) = exchange u v / (mass u * mass v) := by
  let c (w : Orbital) := (Real.sqrt (mass w))⁻¹
  change coulomb (fun x => c u * u.f x * (c v * v.f x))
    (fun x => c v * v.f x * (c u * u.f x)) = _
  simp_rw [mul_mul_mul_comm (c u) (u.f _) (c v), mul_mul_mul_comm (c v) (v.f _) (c u)]
  rw [Cscale, CscaleR, ← mul_assoc, mul_comm (c v) (c u), ← sq, mul_pow]
  simp only [c, inv_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  simp [exchange, div_eq_mul_inv, mul_assoc, mul_comm]

private def raw (l r : List Primitive) (k : ℕ) (ex : Bool) : ℚ :=
  let L := if ex then product l r else product l l
  let R := if ex then product l r else product r r
  (L.flatMap fun (c,i,a) => R.map fun (e,j,b) =>
    c*e*(triangular (i-k-1) (j+k) a b + triangular (j-k-1) (i+k) b a)).sum

private theorem fraction {a b x : ℝ} {c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℚ)
    (h : x = a*b*↑q) :
    x / (a*↑c * (b*↑d)) = ↑(q/(c*d)) := by
  rw [h, mul_mul_mul_comm a (c:ℝ), mul_div_mul_left _ _ (mul_ne_zero ha hb)]
  push_cast
  rfl

private theorem area_ne : area ≠ 0 := by unfold area; positivity
private theorem third_ne : area/3 ≠ 0 := div_ne_zero area_ne (by norm_num)

private theorem core_density (a : ℚ) :
    (fun x => (radialOrb 0 a).f x * (radialOrb 0 a).f x) = R 0 (a+a) := by
  funext x
  exact prodR 0 0 a a x

private def valD (a b : ℚ) (x : Space) :=
  R 2 (b+b) x + (-2 * (projection a b : ℝ)) * R 1 (a+b) x +
      (projection a b : ℝ)^2 * R 0 (a+a) x

private theorem val_density (a b : ℚ) :
    (fun x => (projected a b).f x * (projected a b).f x) = valD a b := by
  funext x
  rw [← sq]
  exact s_sq a b x

private theorem val_decay {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : Decays (valD a b) :=
  ((decay_R 2 (add_pos hb hb)).add ((decay_R 1 (add_pos ha hb)).scale _)).add
    ((decay_R 0 (add_pos ha ha)).scale _)

private theorem val_iso (a b : ℚ) : Iso (valD a b) := by
  intro e x
  simp [valD,R]

private theorem val_C {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {g : Space → ℝ} (hg : Decays g) :
    coulomb (valD a b) g =
      coulomb (R 2 (b+b)) g + (-2 * (projection a b : ℝ)) * coulomb (R 1 (a+b)) g +
      (projection a b : ℝ)^2 * coulomb (R 0 (a+a)) g := by
  unfold valD
  rw [Cadd ((decay_R 2 (add_pos hb hb)).add ((decay_R 1 (add_pos ha hb)).scale _))
    ((decay_R 0 (add_pos ha ha)).scale _) hg,
    Cadd (decay_R 2 (add_pos hb hb)) ((decay_R 1 (add_pos ha hb)).scale _) hg,
    Cscale, Cscale]

private theorem C_val {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {g : Space → ℝ} (hg : Decays g) :
    coulomb g (valD a b) =
      coulomb g (R 2 (b+b)) + (-2 * (projection a b : ℝ)) * coulomb g (R 1 (a+b)) +
      (projection a b : ℝ)^2 * coulomb g (R 0 (a+a)) := by
  rw [coulomb_flip, val_C ha hb hg, coulomb_flip _ g, coulomb_flip (R 1 _) g,
    coulomb_flip (R 0 _) g]

private theorem j11_eval {a : ℚ} (ha : 0 < a) :
    direct (normalized (radialOrb 0 a)) (normalized (radialOrb 0 a)) =
      ↑(repulsion (core a) (core a) 0 false) := by
  rw [direct_normalized (ms_pos ha) (ms_pos ha), mass_s ha]
  refine fraction area_ne area_ne (raw (core a) (core a) 0 false) ?_
  rw [direct,core_density,Crad _ _ (add_pos ha ha) (add_pos ha ha)]
  norm_num [raw,core,product,shell,sq]

private theorem j12_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    direct (normalized (radialOrb 0 a)) (normalized (projected a b)) =
      ↑(repulsion (core a) (valence a b) 0 false) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  have bb := add_pos hb hb
  rw [direct_normalized (ms_pos ha) (mv_pos ha hb), mass_s ha, mass_v ha hb]
  refine fraction area_ne area_ne (raw (core a) (valence a b) 0 false) ?_
  rw [direct,core_density,val_density,C_val ha hb (decay_R _ aa)]
  simp only [Crad _ _ aa bb, Crad _ _ aa ab, Crad _ _ aa aa]
  norm_num [raw,core,valence,product,shell,add_comm b a]
  ring

private theorem j22_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    direct (normalized (projected a b)) (normalized (projected a b)) =
      ↑(repulsion (valence a b) (valence a b) 0 false) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  have bb := add_pos hb hb
  rw [direct_normalized (mv_pos ha hb) (mv_pos ha hb), mass_v ha hb]
  refine fraction area_ne area_ne (raw (valence a b) (valence a b) 0 false) ?_
  rw [direct,val_density,val_C ha hb (val_decay ha hb),
    C_val ha hb (decay_R _ bb),C_val ha hb (decay_R _ ab),C_val ha hb (decay_R _ aa)]
  simp only [Crad _ _ aa bb, Crad _ _ aa ab, Crad _ _ aa aa, Crad _ _ ab aa, Crad _ _ ab ab,
    Crad _ _ ab bb, Crad _ _ bb aa, Crad _ _ bb ab, Crad _ _ bb bb]
  norm_num [raw,valence,product,shell,add_comm b a]
  ring

private theorem mixed_sq {f g : Space → ℝ} (hf : Decays f) (hg : Decays g)
    (c : ℝ) : coulomb (fun x => f x + c * g x) (fun x => f x + c * g x) =
      coulomb f f + c * coulomb f g + c * (coulomb g f + c * coulomb g g) := by
  rw [Cadd hf (hg.scale _) (hf.add (hg.scale _)), Cscale,
    CaddR hf (hg.scale _) hf, CaddR hf (hg.scale _) hg, CscaleR, CscaleR]

private theorem exchange_as_sq (u v : Orbital) :
    exchange u v = coulomb (fun x => u.f x * v.f x) (fun x => u.f x * v.f x) := by
  unfold exchange
  simp_rw [mul_comm (v.f _) (u.f _)]

private theorem k12_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    exchange (normalized (radialOrb 0 a)) (normalized (projected a b)) =
      ↑(repulsion (core a) (valence a b) 0 true) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  rw [exchange_normalized (ms_pos ha) (mv_pos ha hb), mass_s ha, mass_v ha hb]
  refine fraction area_ne area_ne (raw (core a) (valence a b) 0 true) ?_
  have he : (fun x => (radialOrb 0 a).f x * (projected a b).f x) =
      fun x => R 1 (a+b) x + -(projection a b : ℝ) * R 0 (a+a) x := by
    funext x
    rw [← prodR 0 1 a b, ← prodR 0 0 a a]
    simp only [radialOrb, projected, difference, scaled]
    ring
  rw [exchange_as_sq, he, mixed_sq (decay_R _ ab) (decay_R _ aa)]
  simp only [Crad _ _ ab ab, Crad _ _ ab aa, Crad _ _ aa ab, Crad _ _ aa aa]
  norm_num [raw, core, valence, product, shell]
  ring

private theorem j_p {u : Orbital} {d : ℚ} (hd : 0 < d) (i : Fin 3)
    (h : Decays (fun x => u.f x * u.f x)) (hi : Iso (fun x => u.f x * u.f x)) :
    direct u (cartesian d i) = coulomb (fun x => u.f x * u.f x) (R 2 (d+d)) / 3 := by
  have he : (fun x => (cartesian d i).f x * (cartesian d i).f x) =
      X i (X i (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  have hr : (fun x => ‖x‖ ^ 2 * R 0 (d+d) x) = R 2 (d+d) := by
    funext x
    simp [R,radialPrimitive]
  rw [direct, he, s_p h (decay_R _ (add_pos hd hd)) hi (Iso.R _ _) i, hr]

private theorem j1p_eval {a d : ℚ} (ha : 0 < a) (hd : 0 < d) (i : Fin 3) :
    direct (normalized (radialOrb 0 a)) (normalized (cartesian d i)) =
      ↑(repulsion (core a) (angular d) 0 false) := by
  rw [direct_normalized (ms_pos ha) (mp_pos hd i), mass_s ha, mass_p hd]
  refine fraction area_ne third_ne (raw (core a) (angular d) 0 false) ?_
  rw [j_p (u := radialOrb 0 a) hd i (by rw [core_density]; exact decay_R _ (add_pos ha ha))
    (by rw [core_density]; exact Iso.R _ _), core_density,
    Crad _ _ (add_pos ha ha) (add_pos hd hd)]
  norm_num [raw,core,angular,product,shell]
  ring

private theorem j2p_eval {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (i : Fin 3) :
    direct (normalized (projected a b)) (normalized (cartesian d i)) =
      ↑(repulsion (valence a b) (angular d) 0 false) := by
  have dd := add_pos hd hd
  rw [direct_normalized (mv_pos ha hb) (mp_pos hd i), mass_v ha hb, mass_p hd]
  refine fraction area_ne third_ne (raw (valence a b) (angular d) 0 false) ?_
  rw [j_p (u := projected a b) hd i (by rw [val_density]; exact val_decay ha hb)
    (by rw [val_density]; exact val_iso a b), val_density,
    val_C ha hb (decay_R _ dd), Crad _ _ (add_pos hb hb) dd,
    Crad _ _ (add_pos ha hb) dd, Crad _ _ (add_pos ha ha) dd]
  norm_num [raw,valence,angular,product,shell,add_comm b a]
  ring

private theorem k1p_eval {a d : ℚ} (ha : 0 < a) (hd : 0 < d) (i : Fin 3) :
    exchange (normalized (radialOrb 0 a)) (normalized (cartesian d i)) =
      (repulsion (core a) (angular d) 1 true : ℝ) / 3 := by
  have ad := add_pos ha hd
  rw [exchange_normalized (ms_pos ha) (mp_pos hd i), mass_s ha, mass_p hd,
    show (3:ℝ) = ↑(3:ℚ) by norm_num, ← Rat.cast_div]
  refine (fraction (c := overlap (core a) (core a) 2) (d := overlap (angular d) (angular d) 2)
    area_ne third_ne (raw (core a) (angular d) 1 true/3) ?_).trans ?_
  · have he : (fun x => (radialOrb 0 a).f x * (cartesian d i).f x) = X i (R 0 (a+d)) := by
      funext x
      simp only [X, cartesian, radialOrb, ← prodR 0 0 a d]
      ring
    rw [exchange_as_sq, he, Cdip 0 0 (by decide) (by decide) ad ad]
    norm_num [raw,core,angular,product,dip]
    ring
  · unfold repulsion raw
    congr 1
    ring

private theorem k2p_eval {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (i : Fin 3) :
    exchange (normalized (projected a b)) (normalized (cartesian d i)) =
      (repulsion (valence a b) (angular d) 1 true : ℝ) / 3 := by
  have ad := add_pos ha hd
  have bd := add_pos hb hd
  rw [exchange_normalized (mv_pos ha hb) (mp_pos hd i), mass_v ha hb, mass_p hd,
    show (3:ℝ) = ↑(3:ℚ) by norm_num, ← Rat.cast_div]
  refine (fraction (c := overlap (valence a b) (valence a b) 2) (d := overlap (angular d) (angular d) 2)
    area_ne third_ne (raw (valence a b) (angular d) 1 true/3) ?_).trans ?_
  · have he : (fun x => (projected a b).f x * (cartesian d i).f x) =
        fun x => X i (R 1 (b+d)) x + -(projection a b : ℝ) * X i (R 0 (a+d)) x := by
      funext x
      simp only [X, cartesian, projected, difference, scaled, radialOrb,
        ← prodR 0 0 a d, ← prodR 1 0 b d]
      ring
    rw [exchange_as_sq, he, mixed_sq ((decay_R 1 bd).coord i) ((decay_R 0 ad).coord i),
      Cdip 1 1 (by decide) (by decide) bd bd, Cdip 1 0 (by decide) (by decide) bd ad,
      Cdip 0 1 (by decide) (by decide) ad bd, Cdip 0 0 (by decide) (by decide) ad ad]
    norm_num [raw,valence,angular,product,dip]
    ring
  · unfold repulsion raw
    congr 1
    ring

private theorem cpp {d : ℚ} (hd : 0 < d) (i j : Fin 3) :
    direct (cartesian d i) (cartesian d j) = area^2 *
      (↑(shell 2 2 (d+d) (d+d))/9 + (if i = j then 4 else -2)*↑(quad (d+d))/225) := by
  have h (k : Fin 3) :
      (fun x => (cartesian d k).f x * (cartesian d k).f x) = X k (X k (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  rw [direct, h, h]
  by_cases he : i = j
  · subst i
    obtain ⟨k,hk⟩ := exists_ne j
    rw [ite_eq_left rfl]
    exact (Cpp_ne (add_pos hd hd) hk).2.2
  rw [ite_eq_right he, (Cpp_ne (add_pos hd hd) he).1]
  ring

private theorem ckk {d : ℚ} (hd : 0 < d) {i j : Fin 3} (h : i ≠ j) :
    exchange (cartesian d i) (cartesian d j) = area^2 * ↑(quad (d+d)) / 75 := by
  have he : (fun x => (cartesian d i).f x * (cartesian d j).f x) =
      X i (X j (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  rw [exchange_as_sq, he]
  exact (Cpp_ne (add_pos hd hd) h).2.1

private theorem jpp_eval {d : ℚ} (hd : 0 < d) (i j : Fin 3) :
    direct (normalized (cartesian d i)) (normalized (cartesian d j)) =
      (repulsion (angular d) (angular d) 0 false : ℝ) +
        (if i = j then 4 else -2) / 25 * ↑(repulsion (angular d) (angular d) 2 true) := by
  rw [direct_normalized (mp_pos hd i) (mp_pos hd j), mass_p hd, mass_p hd, cpp hd]
  have h := area_ne
  have hm := mp_pos hd i
  rw [mass_p hd] at hm
  have h' := right_ne_zero_of_mul hm.ne'
  norm_num [repulsion, angular, product, shell, quad, overlap] at h' ⊢
  field_simp
  split_ifs <;> ring

private theorem kpp_eval {d : ℚ} (hd : 0 < d) {i j : Fin 3} (h : i ≠ j) :
    exchange (normalized (cartesian d i)) (normalized (cartesian d j)) =
      3 / 25 * (repulsion (angular d) (angular d) 2 true : ℝ) := by
  rw [exchange_normalized (mp_pos hd i) (mp_pos hd j), mass_p hd, mass_p hd, ckk hd h]
  have hA := area_ne
  have hm := mp_pos hd i
  rw [mass_p hd] at hm
  have h' := right_ne_zero_of_mul hm.ne'
  norm_num [repulsion, angular, product, quad, overlap] at h' ⊢
  field_simp
  ring

private theorem odd_zero (f : Space → ℝ) (hf : Iso f) (i : Fin 3) :
    (∫ x, X i f x) = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := Space)
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (X i f)
  have hx (x : Space) : X i f (e x) = -X i f x := by
    rw [X, hf e, X]
    change (-x) i * f x = _
    simp
  simp_rw [hx, integral_neg] at he
  linarith only [he]

private theorem orth_p (f : Space → ℝ) (hf : Iso f) (d : ℚ) (i : Fin 3) :
    (∫ x, f x * (cartesian d i).f x) = 0 := by
  convert odd_zero (fun x => f x * R 0 d x) (by intro e x; simp [hf e,R]) i using 1
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [X,cartesian,mul_left_comm])

private theorem orth_pp (d : ℚ) (i j : Fin 3) (h : i ≠ j) :
    (∫ x, (cartesian d i).f x * (cartesian d j).f x) = 0 := by
  let e := (ℝ ∙ axis i)ᗮ.reflection
  have hx (x : Space) : e x i = -x i ∧ e x j = x j := by
    simp [e, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      axis, EuclideanSpace.inner_single_left, h.symm]
    ring
  let g (x : Space) := (cartesian d i).f x * (cartesian d j).f x
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g
  have hd (x : Space) : g (e x) = -g x := by
    simp [g,cartesian,X,R,(hx x).1,(hx x).2]
  simp_rw [hd, integral_neg] at he
  change (∫ x, g x) = 0
  linarith only [he]

private theorem orth_s {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, (radialOrb 0 a).f x * (projected a b).f x) = 0 := by
  let f (r : ℝ) := Real.exp (-((a:ℝ)*r)) *
    (r * Real.exp (-((b:ℝ)*r)) - (projection a b:ℝ) * Real.exp (-((a:ℝ)*r)))
  have he (x : Space) : (radialOrb 0 a).f x * (projected a b).f x = f ‖x‖ := by
    simp [projected, difference, scaled, radialOrb, R, radialPrimitive, f, neg_mul]
  simp_rw [he]
  have h : (∫ r in Set.Ioi (0 : ℝ), f r * r ^ 2) = 0 := by
    refine Eq.trans ?_ (orthogonality_1s_2s a b ha hb)
    exact integral_congr_ae (Eventually.of_forall fun r => by unfold f; ring)
  rw [integral_radial f, h, mul_zero]

private def basis (a b d : ℚ) : Shell → Orbital
  | Shell.inner => radialOrb 0 a
  | outer => projected a b
  | p i => cartesian d i

def orbitals (a b d : ℚ) (k : Shell) : Orbital := normalized (basis a b d k)

private theorem basis_pos {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∀ i, 0 < mass (basis a b d i)
  | Shell.inner => ms_pos ha
  | outer => mv_pos ha hb
  | p i => mp_pos hd i

private theorem basis_orth {a b d : ℚ} (ha : 0 < a) (hb : 0 < b)
    {i j : Shell} (h : i ≠ j) :
    (∫ x, (basis a b d i).f x * (basis a b d j).f x) = 0 := by
  have hs (k : Fin 3) := orth_p (radialOrb 0 a).f (Iso.R _ _) d k
  have hv (k : Fin 3) := orth_p (projected a b).f
    (by intro e x; simp [projected,difference,scaled,radialOrb,R]) d k
  cases i <;> cases j
  · exact (h rfl).elim
  · exact orth_s ha hb
  · exact hs _
  · simp_rw [mul_comm ((basis a b d outer).f _)]
    exact orth_s ha hb
  · exact (h rfl).elim
  · exact hv _
  · simp_rw [mul_comm ((basis a b d (p _)).f _)]
    exact hs _
  · simp_rw [mul_comm ((basis a b d (p _)).f _)]
    exact hv _
  · exact orth_pp _ _ _ (fun e => h (congrArg p e))

private theorem orthonormal {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    SpatialON (orbitals a b d) := by
  intro i j
  let u := basis a b d
  let c (k : Shell) := (Real.sqrt (mass (u k)))⁻¹
  have e (x : Space) : (orbitals a b d i).f x * (orbitals a b d j).f x =
      (c i * c j) * ((u i).f x * (u j).f x) := mul_mul_mul_comm _ _ _ _
  simp_rw [e, integral_const_mul]
  split
  next hij =>
    subst j
    have hm : 0 < mass (u i) := basis_pos ha hb hd i
    rw [← sq, show c i ^ 2 = (mass (u i))⁻¹ by
      unfold c; rw [inv_pow,Real.sq_sqrt hm.le]]
    simp_rw [← sq]
    exact inv_mul_cancel₀ hm.ne'
  next hij =>
    rw [basis_orth (d := d) ha hb hij, mul_zero]

theorem orbital_integrals (Z : ℕ) {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Integrals (orbitals a b d) Z a b d where
  regular := by
    intro i
    apply Regular.scaled
    cases i with
    | inner => exact regular_radial 0 ha
    | outer => exact reg_proj ha hb
    | p i => exact regular_p hd i
  orthogonal := orthonormal ha hb hd
  h1 := energy_normalized (ms_pos ha) (core a) 0 Z area (mass_s ha) (nuc_s ha) (kin_s ha)
  h2 := energy_normalized (mv_pos ha hb) (valence a b) 0 Z area (mass_v ha hb)
    (nuc_v ha hb) (kin_v ha hb)
  hp i := energy_normalized (mp_pos hd i) (angular d) 1 Z (area/3) (mass_p hd i)
    (nuc_p hd i) (kin_p hd i)
  j11 := j11_eval ha
  j22 := j22_eval ha hb
  j12 := j12_eval ha hb
  k12 := k12_eval ha hb
  j1p := j1p_eval ha hd
  j2p := j2p_eval ha hb hd
  k1p := k1p_eval ha hd
  k2p := k2p_eval ha hb hd
  jpp := jpp_eval hd
  kpp _ _ h := kpp_eval hd h

end Slater

/-- Variational upper bound for positive rational Slater exponents from B through Ne. -/
theorem real_secondPeriod_trial_exact (Z : ℕ) (trial : SecondPeriod.SlaterTrials.Trial)
    (hZ : 5 ≤ Z) (hZ' : Z ≤ 10) (ha : 0 < trial.s1) (hb : 0 < trial.s2) (hd : 0 < trial.p) :
    W4Ionization.RealHamiltonian.E Z Z ≤ (trial.energy Z : ℝ) :=
  (Slater.orbital_integrals Z ha hb hd).upper hZ hZ'

theorem real_boron_trial_upper :
    W4Ionization.RealHamiltonian.E 5 5 ≤ (W4Ionization.SecondPeriod.boronUpper : ℝ) :=
  (real_secondPeriod_trial_exact 5 boronTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast boron_trial_upper)

theorem real_carbon_trial_upper :
    W4Ionization.RealHamiltonian.E 6 6 ≤ (W4Ionization.SecondPeriod.carbonUpper : ℝ) :=
  (real_secondPeriod_trial_exact 6 carbonTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast carbon_trial_upper)

theorem real_nitrogen_trial_upper :
    W4Ionization.RealHamiltonian.E 7 7 ≤ (W4Ionization.SecondPeriod.nitrogenUpper : ℝ) :=
  (real_secondPeriod_trial_exact 7 nitrogenTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast nitrogen_trial_upper)

theorem real_oxygen_trial_upper :
    W4Ionization.RealHamiltonian.E 8 8 ≤ (W4Ionization.SecondPeriod.oxygenUpper : ℝ) :=
  (real_secondPeriod_trial_exact 8 oxygenTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast oxygen_trial_upper)

theorem real_fluorine_trial_upper :
    W4Ionization.RealHamiltonian.E 9 9 ≤ (W4Ionization.SecondPeriod.fluorineUpper : ℝ) :=
  (real_secondPeriod_trial_exact 9 fluorineTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast fluorine_trial_upper)

theorem real_neon_trial_upper :
    W4Ionization.RealHamiltonian.E 10 10 ≤ (W4Ionization.SecondPeriod.neonUpper : ℝ) :=
  (real_secondPeriod_trial_exact 10 neonTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast neon_trial_upper)

end
end W4Ionization.Unconditional
