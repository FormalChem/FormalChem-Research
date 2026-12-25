module

public import FormalChemResearch.EnzymeCRNT.Baire

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Filter Set Topology Matrix Chemlib.Dynamics.LaSalle

variable {n : ℕ}

def pairing (P : Square n) (v w : Vec n) :=
  w ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ (P *ᵥ w)

theorem dot_deriv {u v : ℝ → Vec n} {z w : Vec n} {t : ℝ}
    (hu : HasDerivAt u z t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => u s ⬝ᵥ v s) (z ⬝ᵥ v t + u t ⬝ᵥ w) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv i)

theorem quadratic_deriv (P : Square n) {u : ℝ → Vec n} {z : Vec n} {t : ℝ}
    (hu : HasDerivAt u z t) :
    HasDerivAt (fun s => quadratic P (u s)) (pairing P (u t) z) t := by
  have hv : HasDerivAt (fun s => P *ᵥ u s) (P *ᵥ z) t := by
    apply hasDerivAt_pi.mpr
    intro i
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.mp hu j).const_mul (P i j)
  exact dot_deriv hu hv

theorem pairing_deriv (P : Square n) (v : Vec n) {u : ℝ → Vec n} {z : Vec n} {t : ℝ}
    (hu : HasDerivAt u z t) :
    HasDerivAt (fun s => pairing P v (u s)) (pairing P v z) t := by
  have a := dot_deriv hu (hasDerivAt_const t (P *ᵥ v))
  have b := dot_deriv (hasDerivAt_const t (v ᵥ* P)) hu
  simpa [pairing,dotProduct_mulVec] using a.fun_add b

theorem positive_near {F : Vec n → Vec n} {b : Vec n} {P J : Square n}
    (hw : Witness J P) (hd : Continuous (fderiv ℝ F))
    (hj : ∀ v, fderiv ℝ F b v = J *ᵥ v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.closedBall b δ, ∀ v, 0 ≤ pairing P v (fderiv ℝ F x v) := by
  let f := fun z : Vec n × Vec n => pairing P z.2 (fderiv ℝ F z.1 z.2)
  have cf : Continuous f := by
    unfold f pairing
    simp only [dotProduct,Matrix.mulVec]
    fun_prop
  obtain ⟨_,⟨a,ha,h⟩,_⟩ := hw
  have hi : {b} ×ˢ Metric.sphere (0 : Vec n) 1 ⊆ f ⁻¹' Ioi 0 := by
    rintro ⟨x,v⟩ ⟨rfl : x = b,hv⟩
    have ne : v ≠ 0 := by rintro rfl; simp at hv
    have hp : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr ne
    change 0 < pairing P v (fderiv ℝ F x v)
    rw [hj,pairing]
    have e := (mul_pos ha hp).trans_le (h v)
    rwa [Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      dotProduct_mulVec v Jᵀ,vecMul_transpose] at e
  obtain ⟨U,V,ho,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_Ioi.preimage cf) hi
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hu (mem_singleton b)))
  refine ⟨δ,hδ,fun x hx v => ?_⟩
  by_cases hn : v = 0
  · simp [hn,pairing]
  have hh : 0 < pairing P (‖v‖⁻¹ • v) (fderiv ℝ F x (‖v‖⁻¹ • v)) :=
    he (show (x,‖v‖⁻¹ • v) ∈ U ×ˢ V from ⟨hsub hx,hv (by simp [norm_smul,hn])⟩)
  simp only [pairing,map_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,← mul_add] at hh
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right hh (by positivity)) (by positivity)).le

theorem pairing_difference {F : Vec n → Vec n} {P : Square n} {K : Set (Vec n)}
    (hf : Differentiable ℝ F) (hc : Convex ℝ K)
    (h : ∀ x ∈ K, ∀ v, 0 ≤ pairing P v (fderiv ℝ F x v))
    {x y : Vec n} (hx : x ∈ K) (hy : y ∈ K) :
    0 ≤ pairing P (y-x) (F y - F x) := by
  let z := fun t : ℝ => x + t • (y-x)
  let g := fun t => pairing P (y-x) (F (z t))
  let d := fun t => pairing P (y-x) (fderiv ℝ F (z t) (y-x))
  have hd (t) : HasDerivAt g (d t) t := by
    have hz : HasDerivAt z (y-x) t := by
      simpa [z] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact pairing_deriv P _ ((hf (z t)).hasFDerivAt.comp_hasDerivAt t hz)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hz : z t ∈ K := by
    have hz' := hc hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [sub_smul,one_smul] at hz'
    simpa [z,smul_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz'
  have hp : 0 ≤ d t := h (z t) hz _
  rw [he] at hp
  simp [g,z,pairing] at hp
  simp only [pairing,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub] at hp ⊢
  linarith

theorem exists_nonconvergent_of_lyapunov_flow {F : Vec n → Vec n}
    (model : ModelAssumptions F) (hf : ContDiff ℝ 1 F)
    {b : Vec n} {P J : Square n} (hw : Witness J P)
    (hj : ∀ v, fderiv ℝ F b v = J *ᵥ v)
    {U : Set (Vec n)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, ¬ Tendsto (fun t => model.flow t x) atTop (𝓝 b) := by
  obtain ⟨δ,hδ,h⟩ := positive_near hw (hf.continuous_fderiv one_ne_zero) hj
  apply flow_nonconvergence _ P ho hu hw.2.2 hδ
  intro x y hx hy
  have hd (t : ℝ) := quadratic_deriv P ((model.solves y t).sub (model.solves x t))
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  · intro t ht
    have h₀ : 0 ≤ t := interior_subset ht
    exact (hd t).deriv.symm ▸ pairing_difference (hf.differentiable one_ne_zero)
      (convex_closedBall _ _) h (hx t h₀) (hy t h₀)
