import PerdewSunSchurPSD6.S6ChebyshevLobatto
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Polynomial PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m : ℕ} {a b x r M : ℝ} {v : Fin (m+1) → ℝ}

/-- The interpolation remainder for an arbitrary number of distinct nodes.
The polynomial need not be given in Lagrange form. -/
theorem rolle (hab : a < b) (hi : Function.Injective v)
    (hv : ∀ i, v i ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m+1) f (Set.Icc a b))
    {P : ℝ[X]} (hp : P.natDegree ≤ m) (he : ∀ i, P.eval (v i) = f (v i))
    (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b, f x - P.eval x = iteratedDeriv (m+1) f ξ /
      ((m+1).factorial:ℝ) * ∏ i, (x - v i) := by
  let W := Lagrange.nodal Finset.univ v
  have hw : W.eval x = ∏ i, (x - v i) := Lagrange.eval_nodal
  by_cases h : ∃ j, x = v j
  · obtain ⟨j,rfl⟩ := h
    refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [he,sub_self,Finset.prod_eq_zero (Finset.mem_univ j) (by simp),mul_zero]
  have hn : ∀ i, x ≠ v i := not_exists.mp h
  have hne : W.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => hn i)
  let c := (f x - P.eval x) / W.eval x
  have hcx : f x - P.eval x = c * W.eval x := (div_mul_cancel₀ _ hne).symm
  let R := P + Polynomial.C c * W
  let φ := fun y : ℝ => f y - R.eval y
  let s := insert x (Finset.univ.image v)
  have hmem : x ∉ Finset.univ.image v := by
    intro h'
    obtain ⟨i,_,h'⟩ := Finset.mem_image.mp h'
    exact hn i h'.symm
  have hcard : s.card = m+2 := by
    unfold s
    rw [Finset.card_insert_of_notMem hmem,Finset.card_image_of_injective _ hi]
    simp
  let xs : Fin (m+2) → ℝ := s.orderEmbOfFin hcard
  have hmono : StrictMono xs := (s.orderEmbOfFin hcard).strictMono
  have hs (i : Fin (m+2)) : xs i ∈ Set.Icc a b ∧ φ (xs i) = 0 := by
    have hm : xs i ∈ s := Finset.orderEmbOfFin_mem s hcard i
    unfold φ R
    rw [eval_add,eval_mul,eval_C]
    rcases Finset.mem_insert.mp hm with hi'|hi'
    · rw [hi']
      exact ⟨hx,by linarith only [hcx]⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi'
    rw [← hj,he,show W.eval (v j) = 0 from Lagrange.eval_nodal_at_node (Finset.mem_univ _)]
    exact ⟨hv j,by ring⟩
  have hφ : ContDiffOn ℝ (m+1) φ (Set.Icc a b) :=
    hf.sub (contDiff_poly_eval R (m+1)).contDiffOn
  obtain ⟨ξ,hξ,h0⟩ := exists_iteratedDeriv_eq_zero_Ioo (m := m) hmono
    (hφ.mono (Set.Icc_subset_Icc (hs 0).1.1 (hs _).1.2)) (fun i => (hs i).2)
  have hξ' : ξ ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (hs 0).1.1 hξ.1,
    lt_of_lt_of_le hξ.2 (hs _).1.2⟩
  have hd : W.natDegree = m+1 := by simp [W]
  have hR : R.natDegree ≤ m+1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by omega) ((natDegree_C_mul_le _ _).trans hd.le))
  have hw' : W.coeff (m+1) = 1 := hd ▸ (show W.coeff W.natDegree = 1 from
    (show W.Monic from Lagrange.nodal_monic).coeff_natDegree)
  have hR' : R.coeff (m+1) = c := by
    rw [show R = P + Polynomial.C c * W from rfl,coeff_add,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m+1),hw',zero_add,mul_one]
  have hfa : ContDiffAt ℝ (m+1) f ξ := hf.contDiffAt (Icc_mem_nhds hξ'.1 hξ'.2)
  have hdφ : iteratedDeriv (m+1) φ ξ = iteratedDeriv (m+1) f ξ -
      iteratedDeriv (m+1) (fun y => R.eval y) ξ :=
    iteratedDeriv_sub (by simpa using hfa) (contDiff_poly_eval R (↑(m+1:ℕ))).contDiffAt
  have hc : c = iteratedDeriv (m+1) f ξ / ((m+1).factorial:ℝ) := by
    rw [hdφ,iteratedDeriv_poly_eval_succ m hR,hR'] at h0
    rw [eq_div_iff (by positivity)]
    linarith only [h0]
  exact ⟨ξ,hξ',hcx.trans (by rw [hc,hw])⟩

def AnalyticBound (f : ℝ → ℝ) (a b r M : ℝ) :=
  ∃ g : ℂ → ℂ, (∀ y ∈ Set.Icc a b, f y = (g (y:ℂ)).re) ∧
    (∀ ξ ∈ Set.Icc a b, DiffContOnCl ℂ g (Metric.ball (ξ:ℂ) r)) ∧
    ∀ ξ ∈ Set.Icc a b, ∀ z ∈ Metric.sphere (ξ:ℂ) r, ‖g z‖ ≤ M

theorem exact_error (hab : a < b) (hr : 0 < r) (_hM : 0 ≤ M)
    (hi : Function.Injective v) (hv : ∀ i, v i ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : AnalyticBound f a b r M)
    {P : ℝ[X]} (hp : P.natDegree ≤ m) (he : ∀ i, P.eval (v i) = f (v i))
    (hx : x ∈ Set.Icc a b) :
    |f x - P.eval x| ≤ M / r^(m+1) * |∏ i, (x-v i)| := by
  obtain ⟨g,hfg,hhol,hbd⟩ := hf
  let gr := fun t : ℝ => (g (t:ℂ)).re
  have han : ∀ ξ ∈ Set.Icc a b, AnalyticAt ℂ g (ξ:ℂ) := fun ξ hξ =>
    (hhol ξ hξ).differentiableOn.analyticAt (Metric.ball_mem_nhds _ hr)
  have hcont : ContDiffOn ℝ (m+1) gr (Set.Icc a b) := contDiffOn_re_of_analytic han (m+1)
  obtain ⟨ξ,hξ,heq⟩ := rolle hab hi hv hcont hp (fun i => (he i).trans (hfg _ (hv i))) hx
  have hmem : ξ ∈ Set.Icc a b := ⟨hξ.1.le,hξ.2.le⟩
  have hid : iteratedDeriv (m+1) gr ξ = (iteratedDeriv (m+1) g (ξ:ℂ)).re :=
    iteratedDeriv_re_of_analytic (m+1) hr (fun z hz =>
      (hhol ξ hmem).differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz))
  have hderiv := (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m+1) hr (hhol ξ hmem) (hbd ξ hmem))
  have hfac : (0:ℝ) < (m+1).factorial := by positivity
  rw [show f x = gr x from hfg _ hx,heq,abs_mul,abs_div,abs_of_pos hfac,hid]
  refine mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hderiv hfac.le).trans_eq ?_)
    (abs_nonneg _)
  field_simp

end Stage7C.Sign80.Lobatto
