module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiTrial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

-- Expose the existing rational bounds at the SecondPeriod namespace.
namespace AtomicIonization.SecondPeriod
export SlaterTrials (boronUpper carbonUpper nitrogenUpper oxygenUpper fluorineUpper neonUpper)
end AtomicIonization.SecondPeriod

namespace AtomicIonization.Unconditional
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

theorem one (u : Fin N → Orbital) {σ : Spins N} (ho : Orthonormal u σ)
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
private theorem count (Z : ℕ) (hZ : 4 ≤ Z) (hZ' : Z ≤ 10)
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
    (hZ : 4 ≤ Z) (hZ' : Z ≤ 10) : E Z Z ≤ (slaterEnergy Z a b d : ℝ) := by
  refine (filled_upper u h.regular h.orthogonal hZ').trans_eq ?_
  rw [count Z hZ hZ' _ _ _ _ _ _ _ _ _ _ h.hp h.j1p h.j2p h.k1p h.k2p h.jpp h.kpp]
  rw [h.h1, h.h2, h.j11, h.j22, h.j12, h.k12]
  unfold slaterEnergy
  push_cast
  rfl

def R (n : ℕ) (a : ℚ) (x : Space) := radialPrimitive n a ‖x‖
def X (i : Fin 3) (f : Space → ℝ) (x : Space) := x i * f x
def U (i : Fin 3) (f : Space → ℝ) (x : Space) := x i / ‖x‖ * f x

-- Polynomial weights can be absorbed into a slower exponential. This also controls
-- products of two densities at the Coulomb singularity.
def Decays (f : Space → ℝ) : Prop :=
  Measurable f ∧ ∀ n : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C * Real.exp (-a*‖x‖)

theorem decay_R (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (R n a) := by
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
theorem Decays.add (hf : Decays f) (hg : Decays g) :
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

theorem Decays.scale (hf : Decays f) (c : ℝ) : Decays (fun x => c * f x) := by
  refine ⟨measurable_const.mul hf.1, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 n
  refine ⟨a,‖c‖*A,ha,by positivity,fun x => ?_⟩
  rw [norm_mul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

theorem Decays.sub (hf : Decays f) (hg : Decays g) :
    Decays (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Decays.coord (hf : Decays f) (i : Fin 3) : Decays (X i f) := by
  have hm := hf.1
  refine ⟨by unfold X; fun_prop, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 (n+1)
  refine ⟨a,A,ha,hA,fun x => ?_⟩
  rw [X, norm_mul, ← mul_assoc]
  refine le_trans ?_ (h x)
  rw [pow_succ]
  gcongr
  exact PiLp.norm_apply_le x i

theorem unit_le (i : Fin 3) (x : Space) : ‖x i / ‖x‖‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [norm_div, norm_norm, div_le_one (norm_pos_iff.mpr hx)]
  exact PiLp.norm_apply_le x i

end
end Slater
end
end AtomicIonization.Unconditional
