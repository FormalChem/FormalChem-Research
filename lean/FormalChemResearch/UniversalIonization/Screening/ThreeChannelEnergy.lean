module

public import FormalChemResearch.UniversalIonization.Screening.ThreeChannelSOS

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory

/-- The first three normalized Coulomb multipoles, with u half the absolute
    difference of the logarithmic radii and t the angular dot product. -/
noncomputable def threeChannelKernel (s u t : ℝ) : ℝ :=
  Real.cosh (s*u) * (Real.exp (-u) + Real.exp (-3*u)*t +
    Real.exp (-5*u)*((3*t^2-1)/2))

private theorem factored_residual (s κ : ℚ) (ds : List DampedTerm) (u t : ℝ) :
    scaledResidual s κ ds u t = Real.exp (-((s:ℝ)-1)*u)*
      (threeChannelKernel s u t - (κ:ℝ)*Real.cosh (((s:ℝ)-1)*u) -
        (ds.map (fun d => d.value u t)).sum) := by
  let G := Real.exp (-((s:ℝ)-1)*u)
  have shift (d : DampedTerm) :
      ({d with rate := d.rate+(s-1), coefficient := -d.coefficient} : DampedTerm).value u t =
        -G*d.value u t := by
    dsimp [DampedTerm.value,G]
    push_cast
    rw [show -((d.rate:ℝ)+((s:ℝ)-1))*u = -((s:ℝ)-1)*u+(-(d.rate:ℝ)*u) by ring,
      Real.exp_add]
    ring
  have shifted : ((ds.map (fun d => {d with rate := d.rate+(s-1), coefficient := -d.coefficient})).map
      (fun d => d.value u t)).sum = -G*(ds.map (fun d => d.value u t)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih => simp only [List.map_cons,List.sum_cons,shift,ih,mul_add]
  simp only [scaledResidual,residualTerms,List.map_append,List.sum_append,shifted,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  simp only [DampedTerm.value,Channel.value,threeChannelKernel,Real.cosh_eq,G]
  push_cast
  simp only [zero_mul,Real.cos_zero,mul_one]
  have combine (a b c : ℝ) (h : a+b = c) : Real.exp a*Real.exp b = Real.exp c := by
    rw [← Real.exp_add,h]
  have H (n : ℝ) : Real.exp (-((s:ℝ)-1)*u) * (Real.exp ((s:ℝ)*u)*Real.exp (-n*u)) =
      Real.exp (-(n-1)*u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have J (n : ℝ) : Real.exp (-((s:ℝ)-1)*u) * (Real.exp (-((s:ℝ)*u))*Real.exp (-n*u)) =
      Real.exp (-(2*(s:ℝ)+n-1)*u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have P := combine (-((s:ℝ)-1)*u) (((s:ℝ)-1)*u) 0 (by ring)
  have Q := combine (-((s:ℝ)-1)*u) (-(((s:ℝ)-1)*u)) (-2*((s:ℝ)-1)*u) (by ring)
  simp only [Real.exp_zero] at P
  linear_combination (norm := skip) (H 1 + J 1 + t*(H 3 + J 3) + ((3*t^2-1)/2)*(H 5+J 5)
    - (κ:ℝ)*(P+Q))/(-2)
  norm_num [neg_mul, show 2*(s:ℝ)+3-1 = 2*(s:ℝ)+2 by ring,
    show 2*(s:ℝ)+5-1 = 2*(s:ℝ)+4 by ring]
  ring

private theorem damped_cosine_psd {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (r f : ℝ) (hr : 0 ≤ r) :
    FinitePSD (fun i j => Real.exp (-r*|u i-u j|) * Real.cos (f*(u i-u j))) := by
  intro w
  simp_rw [mul_sub,Real.cos_sub,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (scale_psd (laplace_psd u r hr) (fun i => Real.cos (f*u i)) w)
    (scale_psd (laplace_psd u r hr) (fun i => Real.sin (f*u i)) w)

theorem dictionary_psd {ι : Type*} [Fintype ι] (ds : List DampedTerm) (u : ι → ℝ)
    (x : ι → Direction) (hx : ∀ i, directionDot (x i) (x i) = 1)
    (hd : ∀ d ∈ ds, 0 ≤ d.rate ∧ 0 ≤ d.coefficient) :
    FinitePSD (fun i j => (ds.map (fun d => d.value |u i-u j| (directionDot (x i) (x j)))).sum) := by
  induction ds with
  | nil => intro w; simp
  | cons d ds ih =>
    intro w
    have h := hd d (by simp)
    let K (i j : ι) := Real.exp (-(d.rate:ℝ)*|u i-u j|)*Real.cos ((d.frequency:ℝ)*(u i-u j))
    have hp : FinitePSD K := damped_cosine_psd u _ _ (by exact_mod_cast h.1)
    have hall := legendre_channels_psd hp x hx
    have hchan : FinitePSD (fun i j => K i j*d.channel.value (directionDot (x i) (x j))) := by
      cases d.channel <;> simp only [Channel.value,mul_one]
      · exact hp
      · exact hall.2.1
      · exact hall.2.2
    have hcos (a b : ℝ) : Real.cos (a*|b|) = Real.cos (a*b) := by
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb,mul_neg,Real.cos_neg]
    have hv (i j : ι) :
        w i*w j*d.value |u i-u j| (directionDot (x i) (x j)) =
          (d.coefficient:ℝ)*(w i*w j*(K i j*d.channel.value (directionDot (x i) (x j)))) := by
      dsimp [DampedTerm.value,K]
      rw [hcos]
      ring
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,hv,← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h.2) (hchan w))
      (ih (fun e he => hd e (List.mem_cons_of_mem _ he)) w)

theorem discrete_three_channel_of_residual {ι : Type*} [Fintype ι] (s κ : ℚ) (dict : List DampedTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledResidual s κ dict u t) (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) :
    ∑ i, ∑ j, w i*w j*((κ:ℝ)*Real.cosh (((s:ℝ)-1)*|u i-u j|)) ≤
      ∑ i, ∑ j, w i*w j*threeChannelKernel s |u i-u j| (directionDot (x i) (x j)) := by
  have hdot (i j) : |directionDot (x i) (x j)| ≤ 1 := by
    have h₁ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun a _ => sq_nonneg (x i a - x j a))
    have h₂ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun a _ => sq_nonneg (x i a + x j a))
    have hi := hx i
    have hj := hx j
    simp only [directionDot, Fin.sum_univ_three] at *
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hi,hj]
  have hk (i j) := hres _ _ (abs_nonneg (u i-u j)) (hdot i j)
  have hlow (i j) := nonneg_of_mul_nonneg_right
    (factored_residual _ _ _ _ _ ▸ hk i j) (Real.exp_pos _)
  have hi (i j) := mul_nonneg (mul_nonneg (hw i) (hw j)) (hlow i j)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => hi i j))
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linarith only [h,dictionary_psd dict u x hx hds w]

theorem discrete_three_channel_bound {ι : Type*} [Fintype ι] (c : ThreeChannelCert)
    (hc : check3ChCert c = true) (hds : ∀ d ∈ c.dictionary, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) :
    ∑ i, ∑ j, w i*w j*((c.kappa:ℝ)*Real.cosh (((c.exponent:ℝ)-1)*|u i-u j|)) ≤
      ∑ i, ∑ j, w i*w j*threeChannelKernel c.exponent |u i-u j| (directionDot (x i) (x j)) :=
  discrete_three_channel_of_residual _ _ _ (check3ChCert_sound hc) hds u w hw x hx

/-- Integrating the finite inequality on independent samples separates diagonal and
    off-diagonal terms. The diagonal contribution is of order 1/n. -/
theorem pair_integral_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : α × α → ℝ)
    (hk : Integrable K (μ.prod μ)) (hd : Integrable (fun x => K (x,x)) μ)
    (hfinite : ∀ n : ℕ, ∀ x : Fin n → α, 0 ≤ ∑ i, ∑ j, K (x i,x j)) :
    0 ≤ ∫ p, K p ∂(μ.prod μ) := by
  classical
  let e := ∫ p, K p ∂(μ.prod μ)
  let d := ∫ x, K (x,x) ∂μ
  have bound (n : ℕ) : 0 ≤ d+(n:ℝ)*e := by
    let m := fun _ : Fin (n+1) => μ
    let ν := Measure.pi m
    have hp (i : Fin (n+1)) := measurePreserving_eval m i
    have hind : ProbabilityTheory.iIndepFun (fun (i : Fin (n+1)) (ω : Fin (n+1) → α) => ω i) ν :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (μ := m) (fun _ => measurable_id.aemeasurable)
    have hp₂ (i j : Fin (n+1)) (hij : i ≠ j) :
        MeasurePreserving (fun x : Fin (n+1) → α => (x i,x j)) ν (μ.prod μ) := by
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
      exact ((hind.indepFun hij).map_prod_eq_prod_map_map (hp i).measurable.aemeasurable
        (hp j).measurable.aemeasurable).trans (by rw [(hp i).map_eq,(hp j).map_eq])
    let g (i j : Fin (n+1)) (x : Fin (n+1) → α) := K (x i,x j)
    have hg (i j : Fin (n+1)) : Integrable (g i j) ν := by
      by_cases h : i = j
      · subst j; exact (hp i).integrable_comp_of_integrable hd
      · exact (hp₂ i j h).integrable_comp_of_integrable hk
    have gv (i j : Fin (n+1)) : ∫ x, g i j x ∂ν = e + (if i = j then d-e else 0) := by
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl,add_sub_cancel]
        have hlaw : ProbabilityTheory.HasLaw (Function.eval i) μ ν :=
          ⟨(hp i).measurable.aemeasurable, (hp i).map_eq⟩
        exact hlaw.integral_comp hd.aestronglyMeasurable
      · rw [ite_eq_right h,add_zero]
        change (∫ x, K ((fun y : Fin (n+1) → α => (y i,y j)) x) ∂ν) = _
        rw [← integral_map (hp₂ i j h).measurable.aemeasurable]
        · rw [(hp₂ i j h).map_eq]
        · rw [(hp₂ i j h).map_eq]; exact hk.aestronglyMeasurable
    have H : 0 ≤ ∫ x, ∑ i, ∑ j, g i j x ∂ν := integral_nonneg (hfinite _)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))] at H
    simp only [integral_finsetSum _ (fun j _ => hg _ j),gv,Finset.sum_add_distrib] at H
    simp at H
    apply nonneg_of_mul_nonneg_right (a := (n:ℝ)+1) _ (by positivity)
    linarith only [H]
  by_contra! h
  change e < 0 at h
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(-e))
  rw [div_lt_iff₀ (neg_pos.mpr h)] at hn
  linarith only [bound n,hn]

noncomputable def truncatedDifference {α : Type*} (s κ : ℚ) (u w : α → ℝ)
    (x : α → Direction) (p : α × α) : ℝ :=
  w p.1*w p.2*(threeChannelKernel s |u p.1-u p.2| (directionDot (x p.1) (x p.2)) -
    (κ:ℝ)*Real.cosh (((s:ℝ)-1)*|u p.1-u p.2|))

theorem measure_three_channel_of_residual {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s κ : ℚ) (dict : List DampedTerm) (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledResidual s κ dict u t)
    (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (x : α → Direction)
    (hx : ∀ a, directionDot (x a) (x a) = 1)
    (hk : Integrable (truncatedDifference s κ u w x) (μ.prod μ))
    (hd : Integrable (fun a => truncatedDifference s κ u w x (a,a)) μ) :
    0 ≤ ∫ p, truncatedDifference s κ u w x p ∂(μ.prod μ) := by
  apply pair_integral_nonneg μ _ hk hd
  intro n a
  simpa only [truncatedDifference, mul_sub, Finset.sum_sub_distrib, sub_nonneg] using
    discrete_three_channel_of_residual s κ dict hres hds (fun i => u (a i)) (fun i => w (a i))
      (fun i => hw (a i)) (fun i => x (a i)) (fun i => hx (a i))

theorem measure_three_channel_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ThreeChannelCert) (hc : check3ChCert c = true)
    (hds : ∀ d ∈ c.dictionary, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (x : α → Direction)
    (hx : ∀ a, directionDot (x a) (x a) = 1)
    (hk : Integrable (truncatedDifference c.exponent c.kappa u w x) (μ.prod μ))
    (hd : Integrable (fun a => truncatedDifference c.exponent c.kappa u w x (a,a)) μ) :
    0 ≤ ∫ p, truncatedDifference c.exponent c.kappa u w x p ∂(μ.prod μ) :=
  measure_three_channel_of_residual μ _ _ _ (check3ChCert_sound hc) hds u w hw x hx hk hd

theorem offdiagonal_three_channel_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ThreeChannelCert) (hc : check3ChCert c = true)
    (hds : ∀ d ∈ c.dictionary, 0 ≤ d.rate ∧ 0 ≤ d.coefficient)
    (u w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) :
    -(3-(c.kappa:ℝ))*(∑ i, w i^2) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, truncatedDifference c.exponent c.kappa u w x (i,j) := by
  let Δ (i j : ι) := truncatedDifference c.exponent c.kappa u w x (i,j)
  have h : 0 ≤ ∑ i, ∑ j, Δ i j := by
    simpa only [Δ,truncatedDifference,mul_sub,Finset.sum_sub_distrib,sub_nonneg] using
      discrete_three_channel_bound c hc hds u w hw x hx
  have hd (i : ι) : Δ i i = (3-(c.kappa:ℝ))*w i^2 := by
    simp [Δ,truncatedDifference,threeChannelKernel,hx]
    ring
  have split (i : ι) := Finset.sum_erase_add Finset.univ (Δ i) (Finset.mem_univ i)
  have heq : (∑ i, ∑ j ∈ Finset.univ.erase i, Δ i j) + (3-(c.kappa:ℝ))*(∑ i, w i^2) =
      ∑ i, ∑ j, Δ i j := by
    simp_rw [Finset.mul_sum, ← hd, ← Finset.sum_add_distrib,split]
  change _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, Δ i j
  linarith only [h,heq]

/-- The physical two-particle quotient excluding self-interaction. Its diagonal
    convention differs from the quadratic form of the truncated kernel. -/
theorem antipodal_pair_quotient (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    ((‖x‖^s+‖-x‖^s)/dist x (-x))/(‖x‖^(s-1)+‖-x‖^(s-1)) = 1/2 := by
  have hd : dist x (-x) = 2 := by
    rw [dist_eq_norm,sub_neg_eq_add, ← two_smul ℝ x,norm_smul,hx]
    norm_num
  norm_num [hd,hx]

/-- Polar angular average for two concentric shells, including equal radii. -/
theorem shell_polar_average {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (1/2:ℝ)*(∫ v in (-1:ℝ)..1, (r^2+t^2-2*r*t*v)^(-(1:ℝ)/2)) = 1/max r t := by
  have h := intervalIntegral.integral_comp_sub_mul (a := (-1:ℝ)) (b := 1)
    (fun z : ℝ => z^(-(1:ℝ)/2)) (show 2*r*t ≠ 0 by positivity) (r^2+t^2)
  rw [h,integral_rpow (Or.inl (by norm_num : -1 < -(1:ℝ)/2)),
    show -(1:ℝ)/2+1 = 1/2 by norm_num,
    show r^2+t^2-2*r*t*(-1) = (r+t)^2 by ring,
    show r^2+t^2-2*r*t*1 = (r-t)^2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (add_pos hr ht).le,Real.sqrt_sq_eq_abs]
  simp only [smul_eq_mul]
  rcases le_total r t with hrt | hrt
  · rw [max_eq_right hrt,abs_of_nonpos (sub_nonpos.mpr hrt)]
    field_simp
    ring
  · rw [max_eq_left hrt,abs_of_nonneg (sub_nonneg.mpr hrt)]
    field_simp
    ring

/-- Each omitted radial multipole is a positive combination of two Laplace kernels. -/
theorem higher_multipole_radial_psd {ι : Type*} [Fintype ι] (u : ι → ℝ)
    {s : ℝ} {l : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 5) (hl : 3 ≤ l) :
    FinitePSD (fun i j => Real.exp (-(2*(l:ℝ)+1)*|u i-u j|)*Real.cosh (s*|u i-u j|)) := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have H (t : ℝ) : Real.exp (-(2*(l:ℝ)+1)*t)*Real.cosh (s*t) =
      (Real.exp (-(2*(l:ℝ)+1-s)*t) + Real.exp (-(2*(l:ℝ)+1+s)*t))/2 := by
    rw [Real.cosh_eq,mul_div_assoc',mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> congr 1 <;> ring
  intro w
  simp_rw [H, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  exact div_nonneg (add_nonneg (laplace_psd u _ (by linarith) w)
    (laplace_psd u _ (by linarith) w)) (by norm_num)

/-- The Abel-damped Coulomb factor is dominated uniformly as the damping tends to one. -/
theorem abel_coulomb_domination {q t z : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1) (hd : 0 < 1-2*q*t+q^2) :
    1/Real.sqrt (1-2*(z*q)*t+(z*q)^2) ≤
      1/(Real.sqrt z * Real.sqrt (1-2*q*t+q^2)) := by
  have hq2 : q^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ 1+q by linarith)]
  have hrem := mul_nonneg (sub_nonneg.mpr hz')
    (sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg q) hz').trans hq2))
  have h : z*(1-2*q*t+q^2) ≤ 1-2*(z*q)*t+(z*q)^2 := by linarith only [hrem]
  have hroot := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hz.le] at hroot
  exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.2 hz) (Real.sqrt_pos.2 hd)) hroot

/-- Undo the half-log radial coordinate in the denominator of the Coulomb quotient. -/
theorem weighted_cosh_moment (p a b : ℝ) :
    Real.exp (p*a)*Real.exp (p*b)*Real.cosh (p*|a-b|) =
      (Real.exp (2*p*a)+Real.exp (2*p*b))/2 := by
  have he : Real.cosh (p*|a-b|) = Real.cosh (p*(a-b)) := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),mul_neg,Real.cosh_neg]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  rw [he,Real.cosh_eq,mul_div_assoc',mul_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 2 <;> congr 1 <;> ring

/-- For positive ordered radii exp(2a) ≤ exp(2b), the normalized first three
    modes recover the monopole shell energy multiplied by 1+qt+q²P₂(t). -/
theorem weighted_three_channel_kernel (s a b t : ℝ) (hab : a ≤ b) :
    Real.exp ((s-1)*a)*Real.exp ((s-1)*b)*threeChannelKernel s |a-b| t =
    (Real.exp (2*s*a)+Real.exp (2*s*b))/(2*Real.exp (2*b)) *
      (1+Real.exp (2*(a-b))*t+Real.exp (4*(a-b))*((3*t^2-1)/2)) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,threeChannelKernel]
  have hg : Real.exp (-3*(b-a)) = Real.exp (-(b-a))*Real.exp (2*(a-b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hq : Real.exp (-5*(b-a)) = Real.exp (-(b-a))*Real.exp (4*(a-b)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hg,hq]
  have hbase : Real.exp ((s-1)*a)*Real.exp ((s-1)*b)*Real.cosh (s*(b-a))*Real.exp (-(b-a)) =
      (Real.exp (2*s*a)+Real.exp (2*s*b))/(2*Real.exp (2*b)) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [Real.cosh_eq]
    have h₁ : Real.exp ((s-1)*a)*Real.exp ((s-1)*b)*Real.exp (s*(b-a))*
        Real.exp (-(b-a))*Real.exp (2*b) = Real.exp (2*s*b) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp ((s-1)*a)*Real.exp ((s-1)*b)*Real.exp (-(s*(b-a)))*
        Real.exp (-(b-a))*Real.exp (2*b) = Real.exp (2*s*a) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    linarith only [h₁,h₂]
  rw [← hbase]
  ring

end AtomicIonization.Universal
