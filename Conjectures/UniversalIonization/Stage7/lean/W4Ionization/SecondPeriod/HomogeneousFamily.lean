import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.Bernstein

namespace W4Ionization.SecondPeriod.HomogeneousFamily

open W4Ionization.SecondPeriod.Bernstein
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def radiusSum {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i, ‖x i‖

def weightedRepulsion {N : ℕ} (beta : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if (i : ℕ) < (j : ℕ) then
    (‖x i‖^2 + ‖x j‖^2 + beta) / ‖x i - x j‖ else 0

def P₂ (t : ℝ) := (3*t^2-1)/2
def P₃ (t : ℝ) := (5*t^3-3*t)/2
private def P₄ (t : ℝ) := (35*t^4-30*t^2+3)/8

def minorant (v w : ℝ) :=
  let t := 2*w-1
  791/1000 + 425/1000*v*t + 40/1000*v*P₃ t +
    121/2000*v^2*P₂ t + 221/2000*v^4*P₂ t

private def gridPoly : List (List ℚ) :=
  [[1497276],
   [-1057480,-5913516,7593600,-5062400],
   [-247744,4302144,-5420424,8150400,-9209600,7680000,-2560000],
   [225060,-746336,-1451184,6102344,-9936000,11948800,-7680000,2560000],
   [-713885,4146096,-2904152,-4739328,7207244,-5808000,2323200],
   [411060,-2928195,6210324,-9228088,9553848,-3716124],
   [-53482,230724,1074944,-6730776,12200968,-10608000,4243200],
   [0,53482,-641784,2567136,-3850704,1925352],
   [-48841,586092,-2344368,3516552,-1758276],
   [0,48841,-586092,2344368,-3516552,1758276]]

private theorem grid_eval (v w : ℝ) : evalPoly2D gridPoly v w =
    4000000*((1-v/2)^2-(1-v*w)*(minorant v w)^2) := by
  norm_num [evalPoly2D, evalPolyReal, horner, gridPoly, minorant, P₂, P₃]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf0 : checkBernstein2D gridPoly (0) (1/2) (0) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf100 : checkBernstein2D gridPoly (1/2) (3/4) (0) (1/2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1010 : checkBernstein2D gridPoly (3/4) (1) (0) (1/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1011 : checkBernstein2D gridPoly (3/4) (1) (1/4) (1/2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1100 : checkBernstein2D gridPoly (1/2) (3/4) (1/2) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11010 : checkBernstein2D gridPoly (1/2) (5/8) (3/4) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11011 : checkBernstein2D gridPoly (5/8) (3/4) (3/4) (1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf11100 : checkBernstein2D gridPoly (3/4) (7/8) (1/2) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf111010 : checkBernstein2D gridPoly (7/8) (1) (1/2) (5/8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf111011 : checkBernstein2D gridPoly (7/8) (1) (5/8) (3/4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf1111 : checkBernstein2D gridPoly (3/4) (1) (3/4) (1) = true := by decide +kernel

theorem minorant_square_nonneg (v w : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : 0 ≤ (1-v/2)^2-(1-v*w)*(minorant v w)^2 := by
  have gv : 0 ≤ evalPoly2D gridPoly v w := by
    obtain ⟨hv₀,hv₁⟩ := hv
    obtain ⟨hw₀,hw₁⟩ := hw
    by_cases h0 : v ≤ 1/2
    · apply checkBernstein2D_sound _ _ _ _ _ leaf0
      all_goals constructor <;> push_cast <;> linarith
    · by_cases h1 : w ≤ 1/2
      · by_cases h2 : v ≤ 3/4
        · apply checkBernstein2D_sound _ _ _ _ _ leaf100
          all_goals constructor <;> push_cast <;> linarith
        · by_cases h3 : w ≤ 1/4
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1010
            all_goals constructor <;> push_cast <;> linarith
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1011
            all_goals constructor <;> push_cast <;> linarith
      · by_cases h2 : v ≤ 3/4
        · by_cases h3 : w ≤ 3/4
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1100
            all_goals constructor <;> push_cast <;> linarith
          · by_cases h4 : v ≤ 5/8
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11010
              all_goals constructor <;> push_cast <;> linarith
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11011
              all_goals constructor <;> push_cast <;> linarith
        · by_cases h3 : w ≤ 3/4
          · by_cases h4 : v ≤ 7/8
            · apply checkBernstein2D_sound _ _ _ _ _ leaf11100
              all_goals constructor <;> push_cast <;> linarith
            · by_cases h5 : w ≤ 5/8
              · apply checkBernstein2D_sound _ _ _ _ _ leaf111010
                all_goals constructor <;> push_cast <;> linarith
              · apply checkBernstein2D_sound _ _ _ _ _ leaf111011
                all_goals constructor <;> push_cast <;> linarith
          · apply checkBernstein2D_sound _ _ _ _ _ leaf1111
            all_goals constructor <;> push_cast <;> linarith
  rw [grid_eval] at gv
  linarith

open MeasureTheory Set

private theorem laplace (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, t^m * Real.exp (-(a*t)) = m.factorial / a^(m+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (m : ℝ)+1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast] at h
  simpa [div_pow, div_eq_mul_inv, mul_comm] using h

/-- Finite Laplace Gram form for positive radii and arbitrary real weights. -/
private theorem laplace_psd {N : ℕ} (m : ℕ) (r u : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    0 ≤ ∑ i, ∑ j, u i*u j/(r i+r j)^(m+1) := by
  let F (i j : Fin N) (t : ℝ) := (u i*u j)*(t^m*Real.exp (-((r i+r j)*t)))
  have hI (i j : Fin N) : IntegrableOn (F i j) (Ioi 0) := by
    have hm := laplace m _ (add_pos (hr i) (hr j))
    have hp : 0 < (m.factorial : ℝ)/(r i+r j)^(m+1) := by positivity [hr i, hr j]
    exact (Integrable.of_integral_ne_zero (hm.trans_ne hp.ne')).const_mul _
  have he (i j : Fin N) : ∫ t in Ioi 0, F i j t =
      (m.factorial : ℝ)*(u i*u j/(r i+r j)^(m+1)) := by
    rw [show (fun t => F i j t) = _ by rfl, integral_const_mul, laplace m _ (add_pos (hr i) (hr j))]
    ring
  have h := setIntegral_nonneg (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi (f := fun t : ℝ => ∑ i, ∑ j, F i j t)
    (by
      intro t ht
      have hs : (∑ i, ∑ j, F i j t) = t^m*(∑ i, u i*Real.exp (-(r i*t)))^2 := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [F, add_mul, neg_add_rev, Real.exp_add]
        ring
      exact hs ▸ mul_nonneg (pow_nonneg ht.le _) (sq_nonneg _))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), he, ← Finset.mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

def direction (x : Space) : Space :=
  if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x

private theorem norm_direction (x : Space) : ‖direction x‖ = 1 := by
  by_cases h : x = 0
  · simp [direction,h]
  · simp [direction,h,norm_smul]

private theorem radius_direction (x : Space) : ‖x‖ • direction x = x := by
  by_cases h : x = 0
  · simp [h]
  · simp [direction,h,smul_smul]

inductive LegendreDegree where
  | one | two | three | four

def legendre : LegendreDegree → ℝ → ℝ
  | .one => id
  | .two => P₂
  | .three => P₃
  | .four => P₄

private abbrev Feature := ℝ × (Space → ℝ)

-- Real spherical harmonics on the unit sphere, with their squared
-- normalization constants kept outside the coordinate functions.
private def features : LegendreDegree → List Feature
  | .one => [(1,fun x => x 0),(1,fun x => x 1),(1,fun x => x 2)]
  | .two =>
    [(1,fun x => (3*x 2^2-1)/2), (3,fun x => x 0*x 2), (3,fun x => x 1*x 2),
     (3/4,fun x => x 0^2-x 1^2), (3,fun x => x 0*x 1)]
  | .three =>
    [(1,fun x => x 2*(5*x 2^2-3)/2),
     (3/8,fun x => x 0*(5*x 2^2-1)), (3/8,fun x => x 1*(5*x 2^2-1)),
     (15/4,fun x => x 2*(x 0^2-x 1^2)), (15,fun x => x 0*x 1*x 2),
     (5/8,fun x => x 0*(x 0^2-3*x 1^2)), (5/8,fun x => x 1*(3*x 0^2-x 1^2))]

  | .four =>
    [(1,fun x => P₄ (x 2)),
     (5/8,fun x => x 0*x 2*(7*x 2^2-3)), (5/8,fun x => x 1*x 2*(7*x 2^2-3)),
     (5/16,fun x => (x 0^2-x 1^2)*(7*x 2^2-1)),
     (5/16,fun x => 2*x 0*x 1*(7*x 2^2-1)),
     (35/8,fun x => x 2*(x 0^3-3*x 0*x 1^2)),
     (35/8,fun x => x 2*(3*x 0^2*x 1-x 1^3)),
     (35/64,fun x => x 0^4-6*x 0^2*x 1^2+x 1^4),
     (35/64,fun x => 4*x 0*x 1*(x 0^2-x 1^2))]

private def featureSum (fs : List Feature) (x y : Space) : ℝ :=
  (fs.map (fun (c,f) => c*f x*f y)).sum

private theorem features_pos (l : LegendreDegree) : ∀ a ∈ features l, 0 ≤ a.1 := by
  cases l <;> norm_num [features]

private theorem features_eq (l : LegendreDegree) (x y : Space) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    featureSum (features l) x y = legendre l ⟪x,y⟫ := by
  have unit (z : Space) (h : ‖z‖=1) : z 0^2+z 1^2+z 2^2-1 = 0 := by
    have e := real_inner_self_eq_norm_sq z
    rw [PiLp.inner_apply] at e
    simp [Fin.sum_univ_succ, h] at e
    nlinarith
  have ux := unit x hx
  have uy := unit y hy
  cases l <;>
    simp [featureSum, features, legendre, P₂, P₃, P₄, PiLp.inner_apply, Fin.sum_univ_succ] <;> grobner


private theorem feature_psd {N : ℕ} (m : ℕ) (r u : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (n : Fin N → Space) (fs : List Feature) (hp : ∀ a ∈ fs, 0 ≤ a.1) :
    0 ≤ ∑ i, ∑ j, u i*u j/(r i+r j)^(m+1) * featureSum fs (n i) (n j) := by
  induction fs with
  | nil => simp [featureSum]
  | cons a fs ih =>
    have ha := hp a (by simp)
    have hb := ih (fun b hb => hp b (by simp [hb]))
    have hc := laplace_psd m r (fun i => u i * a.2 (n i)) hr
    have step (i j : Fin N) :
        u i*u j/(r i+r j)^(m+1) * featureSum (a::fs) (n i) (n j) =
        a.1*((u i*a.2 (n i))*(u j*a.2 (n j))/(r i+r j)^(m+1)) +
          u i*u j/(r i+r j)^(m+1) * featureSum fs (n i) (n j) := by
      simp [featureSum]; ring
    simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg ha hc) hb

def pairSum {N : ℕ} (f : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

private theorem double_eq {N : ℕ} (f : Fin N → Fin N → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2*pairSum f + ∑ i, f i i := by
  have eqn (i j : Fin N) : f i j = (if i < j then f i j else 0) +
      (if j < i then f j i else 0) + (if j=i then f i i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.asymm,h.ne']
    · simp [h]
    · simp [h,h.asymm,h.ne,hs i j]
  calc
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) +
        (if j < i then f j i else 0) + (if j=i then f i i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => eqn i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pairSum]
      rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
      ring

def radialV (r s : ℝ) := 4*r*s/(r+s)^2

def angularRadialKernel (k : ℕ) (l : LegendreDegree) (x y : Space) :=
  (‖x‖+‖y‖)*(radialV ‖x‖ ‖y‖)^k * legendre l ⟪direction x,direction y⟫

theorem weighted_laplace_legendre_pair_bound {N : ℕ} (x : Fin N → Space) (u : Fin N → ℝ)
    (k : ℕ) (l : LegendreDegree) (hk : 0 < k) :
    -(∑ i, (u i)^2*‖x i‖) ≤
      pairSum (fun i j => u i*u j*angularRadialKernel k l (x i) (x j)) := by
  let r (i : Fin N) := ‖x i‖
  let t (i : Fin N) := if r i = 0 then 1 else r i
  let m := 2*k-2
  have hm : 2*k=m+2 := by dsimp [m]; omega
  have hp (i : Fin N) : 0 < t i := by
    dsimp [t]
    split
    · norm_num
    · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm ‹r i ≠ 0›)
  have key (i j : Fin N) : u i*u j*angularRadialKernel k l (x i) (x j) =
      4^k*((u i*(r i)^k)*(u j*(r j)^k)/(t i+t j)^(m+1) *
        featureSum (features l) (direction (x i)) (direction (x j))) := by
    rw [features_eq _ _ _ (norm_direction _) (norm_direction _)]
    change u i*u j*((r i+r j)*(radialV (r i) (r j))^k * _) = _
    by_cases hi : r i = 0
    · simp [hi,radialV,zero_pow hk.ne']
    by_cases hj : r j = 0
    · simp [hj,radialV,zero_pow hk.ne']
    have hsum : 0 < r i+r j := by
      have := lt_of_le_of_ne (show 0 ≤ r i from norm_nonneg _) (Ne.symm hi)
      exact add_pos_of_pos_of_nonneg this (norm_nonneg _)
    simp only [radialV, t, ite_false, hi, hj, div_pow, mul_pow, ← pow_mul, hm,
      show m+2=m+1+1 by omega, pow_succ (r i+r j) (m+1)]
    field_simp [hsum.ne']
  have h := feature_psd m t (fun i => u i*(r i)^k) hp (fun i => direction (x i))
    (features l) (features_pos _)
  have hfull : 0 ≤ ∑ i, ∑ j, u i*u j*angularRadialKernel k l (x i) (x j) := by
    simp_rw [key, ← Finset.mul_sum]
    exact mul_nonneg (by positivity) h
  have hsym (i j : Fin N) : u i*u j*angularRadialKernel k l (x i) (x j) =
      u j*u i*angularRadialKernel k l (x j) (x i) := by
    unfold angularRadialKernel radialV
    rw [real_inner_comm (direction (x i)) (direction (x j))]
    ring
  have diag (i : Fin N) : angularRadialKernel k l (x i) (x i) = 2*‖x i‖ := by
    by_cases hz : ‖x i‖ = 0
    · simp [angularRadialKernel,hz]
    have hvdiag : radialV ‖x i‖ ‖x i‖ = 1 := by unfold radialV; field_simp; nlinarith
    cases l <;> norm_num [angularRadialKernel,hvdiag,norm_direction,legendre,P₂,P₃,P₄] <;> ring
  rw [double_eq _ hsym] at hfull
  have hd (i : Fin N) : u i*u i*angularRadialKernel k l (x i) (x i) = 2*((u i)^2*‖x i‖) := by
    rw [diag]; ring
  simp_rw [hd, ← Finset.mul_sum] at hfull
  linarith

theorem laplace_legendre_pair_bound {N : ℕ} (x : Fin N → Space) (k : ℕ) (l : LegendreDegree) (hk : 0 < k) :
    -radiusSum x ≤ pairSum (fun i j => angularRadialKernel k l (x i) (x j)) := by
  simpa [radiusSum] using weighted_laplace_legendre_pair_bound x (fun _ => 1) k l hk

private theorem pair_mono {N : ℕ} {f g : Fin N → Fin N → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : pairSum f ≤ pairSum g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    by_cases hij : i < j <;> simp [hij, h]

private theorem pair_add {N : ℕ} (f g : Fin N → Fin N → ℝ) :
    pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  simp only [pairSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem pair_mul {N : ℕ} (a : ℝ) (f : Fin N → Fin N → ℝ) :
    pairSum (fun i j => a*f i j) = a*pairSum f := by
  simp only [pairSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

private theorem pair_const (N : ℕ) (a : ℝ) :
    pairSum (fun _ _ : Fin N => a) = a*N*((N:ℝ)-1)/2 := by
  have h := double_eq (fun _ _ : Fin N => a) (by simp)
  simp at h
  linarith

private theorem pair_radius {N : ℕ} (x : Fin N → Space) :
    pairSum (fun i j => ‖x i‖+‖x j‖) = ((N:ℝ)-1)*radiusSum x := by
  have h := double_eq (fun i j => ‖x i‖+‖x j‖) (fun _ _ => add_comm ..)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, radiusSum] at *
  linarith

private theorem radius_pos {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) : 0 < radiusSum x := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij := hd i j (by simp [i,j,Fin.ext_iff])
  have bound (k : Fin N) : ‖x k‖ ≤ radiusSum x :=
    Finset.single_le_sum (fun a _ => norm_nonneg (x a)) (Finset.mem_univ k)
  by_cases h : x i = 0
  · exact (norm_pos_iff.mpr (fun hj => hij (h.trans hj.symm))).trans_le (bound j)
  · exact (norm_pos_iff.mpr h).trans_le (bound i)

/-- The reciprocal-distance estimate uses the tangent to 1/d at twice the
mean radius, together with the triangle inequality on each distinct pair. -/
theorem cauchy_pair_bound {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)^2*((N:ℝ)-1)/(4*radiusSum x) ≤ pairSum (fun i j => 1/‖x i-x j‖) := by
  let a := 2*radiusSum x/N
  have hnn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hR := radius_pos hN x hd
  have ht := pair_mono (f := fun i j => 2*a + (-1)*(‖x i‖+‖x j‖))
    (g := fun i j => a^2*(1/‖x i-x j‖)) (fun i j hij => by
      have hd' := norm_pos_iff.mpr (sub_ne_zero.mpr (hd i j hij.ne))
      have tri := norm_sub_le (x i) (x j)
      calc
        _ ≤ 2*a-‖x i-x j‖ := by linarith
        _ ≤ _ := by
          rw [mul_one_div, le_div_iff₀ hd']
          nlinarith [sq_nonneg (a-‖x i-x j‖)])
  rw [pair_add, pair_mul (-1), pair_mul (a^2), pair_radius, pair_const] at ht
  dsimp [a] at ht
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp [hnn.ne'] at ht
  nlinarith only [ht]

private theorem pair_minorant_of (F : ℝ → ℝ → ℝ)
    (hF : ∀ v w, v ∈ Icc (0:ℝ) 1 → w ∈ Icc (0:ℝ) 1 →
      0 ≤ (1-v/2)^2-(1-v*w)*(F v w)^2)
    (x y : Space) (hxy : x ≠ y) :
    let s := ‖x‖+‖y‖
    let v := radialV ‖x‖ ‖y‖
    let w := (1+⟪direction x,direction y⟫)/2
    s * F v w ≤ (‖x‖^2+‖y‖^2)/‖x-y‖ := by
  dsimp only
  let s := ‖x‖+‖y‖
  let v := radialV ‖x‖ ‖y‖
  let c := ⟪direction x,direction y⟫
  let w := (1+c)/2
  change s * F v w ≤ _
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hs : 0<s := hd.trans_le (norm_sub_le _ _)
  have hv : v ∈ Icc (0:ℝ) 1 := by
    constructor
    · dsimp [v,radialV]; positivity
    · apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      dsimp [s]; nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have hc : |c| ≤ 1 := by simpa [c,norm_direction] using abs_real_inner_le_norm (direction x) (direction y)
  have hw : w ∈ Icc (0:ℝ) 1 := by
    have hh := abs_le.mp hc
    dsimp [w]; constructor <;> linarith [hh.1,hh.2]
  have hi : ⟪x,y⟫ = ‖x‖*‖y‖*c := by
    calc
      _ = ⟪‖x‖ • direction x,‖y‖ • direction y⟫ := by rw [radius_direction,radius_direction]
      _ = _ := by simp [real_inner_smul_left, real_inner_smul_right,c]; ring
  have e₁ : 1-v/2 = (‖x‖^2+‖y‖^2)/s^2 := by
    dsimp [v,radialV]; change 1-(4*‖x‖*‖y‖/s^2)/2 = _
    field_simp [hs.ne']; dsimp [s]; ring
  have e₂ : 1-v*w = ‖x-y‖^2/s^2 := by
    dsimp [w,v,radialV]; change 1-(4*‖x‖*‖y‖/s^2)*((1+c)/2) = _
    rw [norm_sub_sq_real, hi]
    field_simp [hs.ne']; dsimp [s]; ring
  have hb := hF v w hv hw
  rw [e₁,e₂] at hb
  field_simp [hs.ne'] at hb
  apply (le_div_iff₀ hd).mpr
  have hn : 0 ≤ ‖x‖^2+‖y‖^2 := by positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by omega) hn
  nlinarith only [hb]

theorem homogeneous_bound {N : ℕ} (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    ((791*(N:ℝ)-1427)/1000)*radiusSum x ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) := by
  let K k l (i j : Fin N) := angularRadialKernel k l (x i) (x j)
  have hp := pair_mono (f := fun i j => 791/1000*(‖x i‖+‖x j‖) +
      425/1000*K 1 .one i j + 40/1000*K 1 .three i j + 121/2000*K 2 .two i j + 221/2000*K 4 .two i j)
    (g := fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) (fun i j hij => by
      apply le_trans (le_of_eq _) (pair_minorant_of minorant minorant_square_nonneg _ _ (hd i j hij.ne))
      simp [K,angularRadialKernel,minorant,legendre,P₂,P₃]; ring)
  rw [pair_add, pair_add, pair_add, pair_add, pair_mul, pair_mul, pair_mul, pair_mul,
    pair_mul, pair_radius] at hp
  have h₁ := laplace_legendre_pair_bound x 1 .one (by decide)
  have h₂ := laplace_legendre_pair_bound x 1 .three (by decide)
  have h₃ := laplace_legendre_pair_bound x 2 .two (by decide)
  have h₄ := laplace_legendre_pair_bound x 4 .two (by decide)
  dsimp only [K] at hp
  linarith


private def minorantTwelve (v w : ℝ) : ℝ :=
  let t := 2*w-1
  (820751 + 471219*v^2*t + 7327*v^2*P₄ t + 23964*v^3*t +
    247269*v^3*P₂ t + 89128*v^3*P₃ t + 12802*v^3*P₄ t + 3893*v^4*P₃ t)/1000000

private def twelveGrid : List (List ℚ) :=
[
  [1305471183996],
  [-4000000000000, 2694528816004],
  [4045918583136, -5225872635184, -4329822655440, 6735279686240, -3367639843120],
  [-965065289832, 1039385934384, 5475682975552, 4393644253200, -12619342095360, 3367639843120],
  [-835221681512, 3612013380232, -3405040536336, -8766560954448, 6631521249200, 8029838250560, -6914618855200, 4208898433600, -1052224608400],
  [545459058144, -2409652363464, 398077346544, 4014380621920, 6396133507760, -10109248214160, -6796965992320, 14308441095200, -7885868390400, 1052224608400],
  [-100858758212, 384288730624, 1030792511584, -2468792954864, -5282820333088, 5017379540240, 4804425024320, 4401405074080, -10606089838400, 3676969956800],
  [4577513976, 26551105140, -561077449792, 1555122828880, -192687893280, 267879622144, -2053426515520, -1948707340320, 249785076800, 3212267598400],
  [-60621796, -3122590872, 61940806688, -322597774016, 575300626032, -310798433600, 296047389440, -843335918400, 558187683200],
  [0, 60621796, -1454923104, 12366846384, -46072564960, 83658078480, -72746155200, 24248718400]
]

private def twelveBoxes : BoxTree :=
  (.bisectX .leaf (.bisectY (.bisectX .leaf (.bisectY (.bisectX .leaf (.bisectY .leaf (.bisectX .leaf (.bisectY .leaf (.bisectX .leaf .leaf))))) (.bisectX .leaf .leaf))) (.bisectX (.bisectY .leaf (.bisectX .leaf (.bisectY .leaf (.bisectX .leaf (.bisectY .leaf (.bisectX .leaf (.bisectY .leaf (.bisectX (.bisectY .leaf (.bisectX .leaf .leaf)) .leaf)))))))) (.bisectY (.bisectX .leaf (.bisectY .leaf (.bisectX .leaf (.bisectY (.bisectX (.bisectY .leaf .leaf) (.bisectY .leaf .leaf)) (.bisectX .leaf .leaf))))) (.bisectX (.bisectY .leaf .leaf) .leaf)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twelve_checked : checkBoxTree twelveGrid 0 1 0 1 twelveBoxes = true := by
  simp only [twelveBoxes, checkBoxTree, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem minorantTwelve_square_nonneg (v w : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ (1-v/2)^2-(1-v*w)*(minorantTwelve v w)^2 := by
  have h := checkBoxTree_sound twelveGrid twelveBoxes 0 1 0 1 twelve_checked v w
    (by simpa using hv) (by simpa using hw)
  have he : evalPoly2D twelveGrid v w =
      4000000000000*((1-v/2)^2-(1-v*w)*(minorantTwelve v w)^2) := by
    norm_num [evalPoly2D, evalPolyReal, horner, twelveGrid, minorantTwelve, P₂, P₃, P₄]
    ring
  rw [he] at h
  linarith

private def crossGrid : List (List ℚ) :=
[
  [2, -8, 12],
  [4, -4, -8, 16],
  [3, 0, -4],
  [2],
  [1]
]

private def crossBoxes : BoxTree :=
  (.bisectX (.bisectY .leaf .leaf) .leaf)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cross_checked : checkBoxTree crossGrid 0 1 0 1 crossBoxes = true := by
  simp only [crossBoxes, checkBoxTree, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem cross_square_nonneg (v w : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) :
    0 ≤ (1+v)^2*(1+v^2)^2 - (1+2*v*w)^2*(1+v+v^2+v*(1-4*w)) := by
  have h := checkBoxTree_sound crossGrid crossBoxes 0 1 0 1 cross_checked v w
    (by simpa using hv) (by simpa using hw)
  calc
    0 ≤ v^2 * evalPoly2D crossGrid v w := mul_nonneg (sq_nonneg _) h
    _ = _ := by norm_num [evalPoly2D, evalPolyReal, horner, crossGrid]; ring

private theorem homogeneous_twelve_coefficient {N : ℕ} (x : Fin N → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    ((820751*(N:ℝ)-1676353)/1000000)*radiusSum x ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) := by
  let K k l (i j : Fin N) := angularRadialKernel k l (x i) (x j)
  have hp := pair_mono (f := fun i j => 820751/1000000*(‖x i‖+‖x j‖) +
      471219/1000000*K 2 .one i j + 7327/1000000*K 2 .four i j +
      23964/1000000*K 3 .one i j + 247269/1000000*K 3 .two i j +
      89128/1000000*K 3 .three i j + 12802/1000000*K 3 .four i j +
      3893/1000000*K 4 .three i j)
    (g := fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) (fun i j hij => by
      apply le_trans (le_of_eq _) (pair_minorant_of minorantTwelve minorantTwelve_square_nonneg _ _ (hd i j hij.ne))
      simp [K, angularRadialKernel, minorantTwelve, legendre, P₂, P₃, P₄]
      ring)
  rw [pair_add, pair_add, pair_add, pair_add, pair_add, pair_add, pair_add,
    pair_mul, pair_radius] at hp
  simp only [pair_mul] at hp
  have h₁ := laplace_legendre_pair_bound x 2 .one (by decide)
  have h₂ := laplace_legendre_pair_bound x 2 .four (by decide)
  have h₃ := laplace_legendre_pair_bound x 3 .one (by decide)
  have h₄ := laplace_legendre_pair_bound x 3 .two (by decide)
  have h₅ := laplace_legendre_pair_bound x 3 .three (by decide)
  have h₆ := laplace_legendre_pair_bound x 3 .four (by decide)
  have h₇ := laplace_legendre_pair_bound x 4 .three (by decide)
  dsimp only [K] at hp
  linarith

private theorem weightedRepulsion_split {N : ℕ} (beta : ℝ) (x : Fin N → Space) :
    weightedRepulsion beta x =
    pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) +
      beta * pairSum (fun i j => 1/‖x i-x j‖) := by
  rw [← pair_mul, ← pair_add]
  unfold weightedRepulsion pairSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if i<j then _ else _) = (if i<j then _ else _)
  split <;> ring

private theorem amgm_of_square (R A B s : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hs : s^2 ≤ A*B) :
    2*s ≤ A*R+B/R := by
  have h : 0 ≤ B*(A*R^2-2*s*R+B) := by
    nlinarith only [sq_nonneg (s*R-B), mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg R)]
  have hh := nonneg_of_mul_nonneg_right h hB
  have hdiv : 2*s-A*R ≤ B/R := (le_div_iff₀ hR).mpr (by nlinarith only [hh])
  linarith

private theorem constant_screen_of {N N₀ : ℕ} (hN0 : 2 ≤ N₀) (hN : N₀ ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j)
    (Z beta g slope intercept : ℝ) (hb : 0 < beta) (hslope : 0 ≤ slope)
    (hg : g^2 ≤ (slope*N₀-intercept-Z)*beta*((N₀:ℝ)-1))
    (hHomogeneous : (slope*N-intercept)*radiusSum x ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖)) :
    (N:ℝ)*g ≤ weightedRepulsion beta x-Z*radiusSum x := by
  let R := radiusSum x
  let A := slope*N₀-intercept-Z
  let B := beta*(N:ℝ)^2*((N₀:ℝ)-1)/4
  have hR := radius_pos (by omega) x hd
  have hNN : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hN0' : (2:ℝ) ≤ N₀ := by exact_mod_cast hN0
  have hNr : (0:ℝ) < N := by linarith
  have hB : 0 < B := by
    have h := show 0 < (N₀:ℝ)-1 by linarith
    dsimp [B]
    positivity
  have hS : ((N:ℝ)*g/2)^2 ≤ A*B := by
    dsimp [A, B]
    nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (N:ℝ))]
  have hAM := amgm_of_square R A B ((N:ℝ)*g/2) hR hB hS
  have hRecip := cauchy_pair_bound (by omega) x hd
  have hRecip' : B/R ≤ beta*pairSum (fun i j => 1/‖x i-x j‖) := by
    calc
      _ ≤ beta*((N:ℝ)^2*((N:ℝ)-1)/(4*R)) := by
        dsimp [B]
        calc
          _ = beta*((N:ℝ)^2*((N₀:ℝ)-1)/(4*R)) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hRecip hb.le
  have hGeo : A*R ≤ pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖)-Z*R := by
    dsimp [A]
    nlinarith only [hHomogeneous, mul_nonneg (mul_nonneg hslope (sub_nonneg.mpr hNN)) hR.le]
  rw [weightedRepulsion_split]
  linarith only [hAM, hRecip', hGeo]

private theorem constant_screen_baseline {N N₀ : ℕ} (hN0 : 2 ≤ N₀) (hN : N₀ ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j)
    (Z beta g : ℝ) (hb : 0 < beta)
    (hg : g^2 ≤ ((791/1000 : ℝ)*N₀-1427/1000-Z)*beta*((N₀:ℝ)-1)) :
    (N:ℝ)*g ≤ weightedRepulsion beta x-Z*radiusSum x := by
  refine constant_screen_of hN0 hN x hd Z beta g (791/1000) (1427/1000)
    hb (by norm_num) hg ?_
  have h := homogeneous_bound x hd
  linarith only [h]

theorem boron_constant_screen (N : ℕ) (hN : 9 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(83/50) ≤ weightedRepulsion (1/2) x-5*radiusSum x :=
  constant_screen_baseline (by decide) hN x hd _ _ _ (by norm_num) (by norm_num)

theorem carbon_constant_screen (N : ℕ) (hN : 10 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(123/100) ≤ weightedRepulsion (7/20) x-6*radiusSum x :=
  constant_screen_baseline (by decide) hN x hd _ _ _ (by norm_num) (by norm_num)

theorem nitrogen_constant_screen (N : ℕ) (hN : 11 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(41/50) ≤ weightedRepulsion (1/4) x-7*radiusSum x :=
  constant_screen_baseline (by decide) hN x hd _ _ _ (by norm_num) (by norm_num)

theorem oxygen_constant_screen (N : ℕ) (hN : 12 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(53/100) ≤ weightedRepulsion (3/20) x-8*radiusSum x := by
  refine constant_screen_of (by decide) hN x hd 8 (3/20) (53/100)
    (820751/1000000) (1676353/1000000) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have h := homogeneous_twelve_coefficient x hd
  linarith only [h]

theorem fluorine_constant_screen (N : ℕ) (hN : 14 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(29/25) ≤ weightedRepulsion (4/25) x-9*radiusSum x :=
  constant_screen_baseline (by decide) hN x hd _ _ _ (by norm_num) (by norm_num)

theorem neon_constant_screen (N : ℕ) (hN : 15 ≤ N)
    (x : Fin N → Space) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    (N:ℝ)*(17/20) ≤ weightedRepulsion (3/25) x-10*radiusSum x :=
  constant_screen_baseline (by decide) hN x hd _ _ _ (by norm_num) (by norm_num)

private theorem pairSum_succ {N : ℕ} (f : Fin (N+1) → Fin (N+1) → ℝ) :
    pairSum f = (∑ j : Fin N, f 0 j.succ) + pairSum (fun i j : Fin N => f i.succ j.succ) := by
  unfold pairSum
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

private theorem cross_pair_lower (x y : Space) (hxy : x ≠ y) (hOrder : ‖x‖ ≤ ‖y‖) :
    ‖y‖ + 1/4 * angularRadialKernel 1 .one x y ≤ (‖x‖^2+‖y‖^2)/‖x-y‖ := by
  let a := ‖x‖
  let r := ‖y‖
  let D := ‖x-y‖
  let t := ⟪direction x,direction y⟫
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha : 0 ≤ a := norm_nonneg _
  have hr : 0 < r := by
    have h := norm_sub_le x y
    change D ≤ a+r at h
    change a ≤ r at hOrder
    linarith
  have hs : 0 < a+r := by positivity
  have ht : |t| ≤ 1 := by
    simpa [t,norm_direction] using abs_real_inner_le_norm (direction x) (direction y)
  have hi : ⟪x,y⟫ = a*r*t := by
    calc
      _ = ⟪a • direction x,r • direction y⟫ := by rw [radius_direction,radius_direction]
      _ = _ := by simp [real_inner_smul_left, real_inner_smul_right,t]; ring
  have hDist : D^2 = a^2+r^2-2*a*r*t := by
    dsimp [D,a,r]; rw [norm_sub_sq_real, hi]
    ring
  let v := a/r
  let w := (1+t)/2
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha hr.le, (div_le_one hr).mpr hOrder⟩
  have hw : w ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp ht
    exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have h1 : (1+v)^2*(1+v^2)^2 = (a+r)^2*(a^2+r^2)^2/r^6 := by
    dsimp [v]
    field_simp [hr.ne']
    ring
  have h2 : 1+2*v*w = (a+r+a*t)/r := by
    dsimp [v,w]
    field_simp [hr.ne']
    ring
  have h3 : 1+v+v^2+v*(1-4*w) = D^2/r^2 := by
    dsimp [v,w]; rw [hDist]
    field_simp [hr.ne']
    ring
  have hsq := cross_square_nonneg v w hv hw
  rw [h1,h2,h3] at hsq
  have hn : 0 ≤ (a+r)*(a^2+r^2) := by positivity
  have hpoly : ((a+r+a*t)*r*D)^2 ≤ ((a+r)*(a^2+r^2))^2 := by
    have h := mul_nonneg (pow_nonneg hr.le 6) hsq
    field_simp [hr.ne'] at h
    nlinarith only [h]
  have hL := le_of_pow_le_pow_left₀ (n := 2) (by decide) hn hpoly
  have hK : 1/4 * angularRadialKernel 1 .one x y = (a*r)/(a+r)*t := by
    change 1/4*((a+r)*(4*a*r/(a+r)^2)^1*t) = _
    field_simp [hs.ne']
  change r + 1/4 * angularRadialKernel 1 .one x y ≤ (a^2+r^2)/D
  rw [hK]
  apply (le_div_iff₀ hD).mpr
  apply (le_of_mul_le_mul_left _ hs)
  convert hL using 1
  field_simp [hs.ne']

private theorem pinned_fluorine_homogeneous (x : Fin 13 → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) (hOrder : ∀ j, ‖x 0‖ ≤ ‖x j‖) :
    (188909/1250000:ℝ)*radiusSum x - (210086453/21250000:ℝ)*‖x 0‖ ≤
      pairSum (fun i j => (‖x i‖^2+‖x j‖^2)/‖x i-x j‖) - 9*radiusSum x := by
  let y (j : Fin 12) := x j.succ
  let F (i j : Fin 13) := (‖x i‖^2+‖x j‖^2)/‖x i-x j‖
  let K (k : ℕ) (l : LegendreDegree) (i j : Fin 13) := angularRadialKernel k l (x i) (x j)
  let R := radiusSum y
  let a := ‖x 0‖
  have hRad : radiusSum x = a+R := by unfold radiusSum; rw [Fin.sum_univ_succ]; rfl
  have hOpt : (8172659/1000000:ℝ)*R ≤ pairSum (fun i j : Fin 12 => F i.succ j.succ) := by
    have h := homogeneous_twelve_coefficient y
      (fun i j hij => hd i.succ j.succ (by simpa using hij))
    norm_num at h
    exact h
  have hBase := pair_mono (f := fun i j : Fin 12 =>
      791/1000*(‖y i‖+‖y j‖) + 425/1000*K 1 .one i.succ j.succ +
      40/1000*K 1 .three i.succ j.succ + 121/2000*K 2 .two i.succ j.succ +
      221/2000*K 4 .two i.succ j.succ)
    (g := fun i j : Fin 12 => F i.succ j.succ) (fun i j hij => by
      apply le_trans (le_of_eq _) (pair_minorant_of minorant minorant_square_nonneg _ _
        (hd i.succ j.succ (by simpa using hij.ne)))
      simp [y,K,angularRadialKernel,minorant,legendre,P₂,P₃]
      ring)
  rw [pair_add, pair_add, pair_add, pair_add, pair_mul, pair_radius] at hBase
  simp only [pair_mul] at hBase
  have h₁ : -R ≤ pairSum (fun i j : Fin 12 => K 1 .three i.succ j.succ) :=
    laplace_legendre_pair_bound y 1 .three (by decide)
  have h₂ : -R ≤ pairSum (fun i j : Fin 12 => K 2 .two i.succ j.succ) :=
    laplace_legendre_pair_bound y 2 .two (by decide)
  have h₃ : -R ≤ pairSum (fun i j : Fin 12 => K 4 .two i.succ j.succ) :=
    laplace_legendre_pair_bound y 4 .two (by decide)
  have hCross : R + (1/4:ℝ)*(∑ j : Fin 12, K 1 .one 0 j.succ) ≤ ∑ j : Fin 12, F 0 j.succ := by
    unfold R radiusSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => cross_pair_lower _ _ (hd 0 j.succ (Fin.succ_ne_zero j).symm) (hOrder _)
  let u : Fin 13 → ℝ := Fin.cases (50/17) (fun _ => 1)
  have hDip :
      -((50/17:ℝ)^2*a+R) ≤
      (50/17:ℝ)*(∑ j : Fin 12, K 1 .one 0 j.succ) +
        pairSum (fun i j : Fin 12 => K 1 .one i.succ j.succ) := by
    have h := weighted_laplace_legendre_pair_bound x u 1 .one (by decide)
    rw [pairSum_succ, Fin.sum_univ_succ] at h
    simp only [u, Fin.cases_zero, Fin.cases_succ, mul_one, one_mul, one_pow] at h
    rw [← Finset.mul_sum] at h
    exact h
  change _ ≤ pairSum F - 9*radiusSum x
  rw [pairSum_succ, hRad]
  norm_num at hBase
  rw [show radiusSum y = R from rfl] at hBase
  change (188909/1250000:ℝ)*(a+R)-(210086453/21250000:ℝ)*a ≤ _
  linarith only [hOpt, hBase, h₁, h₂, h₃, hCross, hDip]

/-- A rational lower endpoint of the exterior gap from the screened
    Dirichlet spectrum at b = 7/50, tangent 5, and scale 14/25. -/
def fluorineExteriorGap : ℚ := 1948169083/100000000

/-- Pointwise lower bound used in the empty-core first moment. The only
    distinguished particle is a minimizer of the radius. -/
theorem fluorine_empty_core_geometry (x : Fin 13 → Space)
    (hd : ∀ i j, i ≠ j → x i ≠ x j) (hOrder : ∀ j, ‖x 0‖ ≤ ‖x j‖) :
    (35745968/10000000:ℝ) ≤ weightedRepulsion (7/50) x - 9*radiusSum x +
      (7/4) * ((fluorineExteriorGap : ℝ) * (max 0 (‖x 0‖-7/50))^2 - 1/2) := by
  let R := radiusSum x
  let a := ‖x 0‖
  have hR := radius_pos (by decide) x hd
  have hAM := amgm_of_square R (188909/1250000) (3549/50) (32752112383/10000000000)
    hR (by norm_num) (by norm_num)
  have hInv := cauchy_pair_bound (by decide) x hd
  have hInv' : (3549/50:ℝ)/R ≤ (7/50:ℝ)*pairSum (fun i j => 1/‖x i-x j‖) := by
    have h0 : (507:ℝ)/R ≤ pairSum (fun i j => 1/‖x i-x j‖) := by
      change (507:ℝ)/radiusSum x ≤ _
      convert hInv using 1
      rw [← div_div]
      norm_num
    calc
      _ = (7/50:ℝ)*(507/R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hPinned := pinned_fluorine_homogeneous x hd hOrder
  change (188909/1250000:ℝ)*R - (210086453/21250000:ℝ)*a ≤ _ at hPinned
  rw [weightedRepulsion_split]
  change _ ≤ _ + (7/4)*((fluorineExteriorGap:ℝ)*(max 0 (a-7/50))^2-1/2)
  have hSquare : (35745968/10000000:ℝ) ≤
      2*(32752112383/10000000000) - (210086453/21250000)*a +
        (7/4)*((fluorineExteriorGap:ℝ)*(max 0 (a-7/50))^2-1/2) := by
    rw [show (fluorineExteriorGap : ℝ) = 1948169083/100000000 by norm_num [fluorineExteriorGap]]
    by_cases h : a ≤ 7/50
    · rw [max_eq_left (sub_nonpos.mpr h)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith only [sq_nonneg (a-7/50-(210086453/21250000)/
        (2*(7/4)*(1948169083/100000000)))]
  change _ ≤ _ - 9*R at hPinned
  linarith only [hAM, hInv', hPinned, hSquare]

end
end W4Ionization.SecondPeriod.HomogeneousFamily
