import Foundation
import ArakiLiebThirring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open Matrix Filter Set
open scoped BigOperators ComplexOrder MatrixOrder Topology

noncomputable section

private abbrev K (n : ℕ) (x y z : ℝ) := deltaKernel n 3 ![x,y,z]

def upperF (n : ℕ) (c s t : ℝ) : ℝ :=
  (K n c s t - Real.sqrt (K n c c t * K n s s t)) / (s*t)^((n : ℝ)/2)

private def lower (n : ℕ) (x y z : ℝ) : ℝ :=
  if x < z ∧ y < z then Real.sqrt (K n x x z * K n y y z) else 0

/-- Unnormalized matrix entry on the sample above a fixed center. -/
def upperEntry (n : ℕ) (c s t : ℝ) : ℝ :=
  K n c s t - Real.sqrt (K n c c (max s t) * K n (min s t) (min s t) (max s t))

private def upper (n : ℕ) (x y z : ℝ) : ℝ :=
  if x < y ∧ x < z then upperEntry n x y z else 0

def lowerKernel {d : ℕ} (n : ℕ) (a : Fin d → ℝ) (i j k : Fin d) := lower n (a i) (a j) (a k)
def upperKernel {d : ℕ} (n : ℕ) (a : Fin d → ℝ) (i j k : Fin d) := upper n (a i) (a j) (a k)

private theorem swap₁ (n : ℕ) (x y z : ℝ) : K n y x z = K n x y z := by
  have he : ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he] using deltaKernel_perm n 3 ![x,y,z] (Equiv.swap 0 1)

private theorem swap₂ (n : ℕ) (x y z : ℝ) : K n x z y = K n x y z := by
  have he : ![x,y,z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x,z,y] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he] using deltaKernel_perm n 3 ![x,y,z] (Equiv.swap 1 2)

private theorem K_nn (n : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ K n x y z :=
  deltaKernel_nonneg n 3 (by decide) _ (by intro i; fin_cases i <;> assumption)

private theorem K_diag (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : K n x x x = 0 := by
  have he : ![x,x,x] = fun _ : Fin 3 => x := by funext i; fin_cases i <;> rfl
  have hC : ((compositions n 3).card : ℝ) ≠ 0 := by
    rw [card_compositions n 3 (by decide)]; exact_mod_cast Nat.choose_ne_zero (by omega)
  simp only [K, he, deltaKernel, kappaKernel, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast_mul hx,
    Finset.sum_congr rfl (fun c (hc : c ∈ compositions n 3) =>
      congrArg (fun k : ℕ => x ^ k) (mem_compositions.mp hc))]
  norm_num
  simp [hC, show (3 : ℝ) * (n / 3) = n by ring]

set_option maxHeartbeats 1800000 in
private theorem cyclic (n : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (lower n x y z + upper n x y z) + (lower n y z x + upper n y z x) +
      (lower n z x y + upper n z x y) = K n x y z := by
  have hr (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Real.sqrt (K n u u v * K n u u v) = K n u u v :=
    Real.sqrt_mul_self (K_nn n hu hu hv)
  rcases lt_trichotomy x y with h|h|h <;> rcases lt_trichotomy y z with g|g|g <;>
    rcases lt_trichotomy x z with f|f|f <;> try linarith
  all_goals subst_vars
  all_goals simp (disch := grind) only [lower, upper, upperEntry, ite_eq_left, ite_eq_right, min_eq_left,
    min_eq_right, max_eq_left, max_eq_right, K_diag, hr, mul_zero, zero_mul, Real.sqrt_zero,
    add_zero, zero_add, sub_zero]
  all_goals (try simp only [swap₁, swap₂, mul_comm])
  all_goals ring

theorem extremeWalk_cyclic_eq {d : ℕ} (n : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i j k : Fin d) :
    (lowerKernel n a i j k + upperKernel n a i j k) +
    (lowerKernel n a j k i + upperKernel n a j k i) +
    (lowerKernel n a k i j + upperKernel n a k i j) = deltaKernel n 3 ![a i,a j,a k] :=
  cyclic n _ _ _ (ha i) (ha j) (ha k)

private def phi (n : ℕ) (x z : ℝ) := if x < z then Real.sqrt (K n x x z) else 0

private theorem lower_factor (n : ℕ) (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    lower n x y z = phi n x z * phi n y z := by
  by_cases h : x < z <;> by_cases g : y < z <;>
    simp [lower, phi, h, g, Real.sqrt_mul (K_nn n hx hx hz)]

private abbrev walk {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (i j k : Fin d) :=
  (B i j * B j k * B k i).re

private theorem rotateSum {d : ℕ} (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  congr 1
  funext j
  rw [Finset.sum_comm]

private theorem psd_sum {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.PosSemidef)
    (u : Fin d → ℂ) : 0 ≤ ∑ i, ∑ j, (star (u i) * B i j * u j).re := by
  simpa [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_assoc] using
    hB.re_dotProduct_nonneg u

theorem lowerKernel_sum_nonneg {d : ℕ} (n : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.PosSemidef) :
    0 ≤ ∑ i, ∑ j, ∑ k, (B i j * B j k * B k i).re * lowerKernel n a i j k := by
  rw [← rotateSum]
  apply Finset.sum_nonneg
  intro k _
  convert psd_sum hB (fun j => (phi n (a j) (a k) : ℂ) * B j k) using 1
  congr 1
  funext i
  congr 1
  funext j
  rw [lowerKernel, lower_factor _ _ _ _ (ha i) (ha k)]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, hB.isHermitian.apply]
  rw [show (↑(phi n (a i) (a k)) * B k i * B i j * (↑(phi n (a j) (a k)) * B j k)) =
    (B i j * B j k * B k i) * ↑(phi n (a i) (a k) * phi n (a j) (a k)) by push_cast; ring]
  simp

/-- Positivity on finite samples, allowing repeated values and arbitrary sample order. -/
def UpperPSD (n : ℕ) : Prop :=
  ∀ (c : ℝ), 0 ≤ c → ∀ (m : ℕ) (x : Fin m → ℝ), (∀ p, c < x p) →
    (of (fun p q => (upperEntry n c (x p) (x q) : ℂ))).PosSemidef


private theorem upper_sum {d : ℕ} (n : ℕ) (hU : UpperPSD n) (a : Fin d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.PosSemidef) :
    0 ≤ ∑ i, ∑ j, ∑ k, walk B i j k * upperKernel n a i j k := by
  apply Finset.sum_nonneg
  intro i _
  let x j := if a i < a j then a j else a i + 1
  have hx (j : Fin d) : a i < x j := by dsimp [x]; split <;> linarith
  let u j := if a i < a j then B j i else 0
  convert psd_sum (hB.hadamard (hU _ (ha i) d x hx)) u using 1
  congr 1
  funext j
  congr 1
  funext k
  by_cases hj : a i < a j <;> by_cases hk : a i < a k
  · simp only [u, x, ite_eq_left hj, ite_eq_left hk, upperKernel, upper, hj, hk, and_self, ite_true, hadamard_apply, of_apply,
      hB.isHermitian.apply]
    rw [show B i j * (B j k * (upperEntry n (a i) (a j) (a k) : ℂ)) * B k i =
      (B i j * B j k * B k i) * ↑(upperEntry n (a i) (a j) (a k)) by ring]
    simp [walk]
  all_goals simp [u, x, upperKernel, upper, *, hadamard_apply]

private theorem ew_sum_cons {R V : Type*} [AddCommMonoid R] [Fintype V]
    {k : ℕ} (f : (Fin (k+1) → V) → R) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem conjectureE_allDim_m3_of_upperPSD (n : ℕ) (_hn : 1 ≤ n) (hU : UpperPSD n) (d : ℕ) :
    ConjectureE d n 3 := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  apply sub_nonneg.mp
  rw [path_expansion_re n 3 (by decide) a ha B]
  have triples (f : (Fin 3 → Fin d) → ℝ) : ∑ p, f p = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
    simp [ew_sum_cons, show (default : Fin 0 → Fin d) = ![] from Subsingleton.elim _ _]
  rw [triples]
  have hp (i j k : Fin d) : (pathWeight B ![i,j,k]).re = walk B i j k := by
    simp only [pathWeight, Fin.prod_univ_three]; rfl
  have hd (i j k : Fin d) :
      deltaKernel n 3 (a ∘ ![i,j,k]) = K n (a i) (a j) (a k) := by
    congr 1; funext t; fin_cases t <;> rfl
  let f i j k := walk B i j k * (lowerKernel n a i j k + upperKernel n a i j k)
  have hc (i j k : Fin d) :
      walk B i j k * K n (a i) (a j) (a k) = f i j k + f j k i + f k i j := by
    rw [show K n (a i) (a j) (a k) = _ from (extremeWalk_cyclic_eq n a ha i j k).symm]
    have rot (p q r : Fin d) : walk B q r p = walk B p q r := by
      unfold walk; congr 1; ring
    simp only [f, rot j k i, rot i j k, mul_add]
  have hn : 0 ≤ ∑ i, ∑ j, ∑ k, f i j k := by
    simpa [f, mul_add, Finset.sum_add_distrib] using add_nonneg
      (lowerKernel_sum_nonneg n a ha B hB) (upper_sum n hU a ha B hB)
  simp only [hp, hd, hc, Finset.sum_add_distrib]
  rw [rotateSum f, rotateSum (fun i j k => f j k i), rotateSum f]
  linarith

/-- Rectangle differences on the closed ordered triangle above the center. -/
def RectNonneg (n : ℕ) : Prop :=
  ∀ c s₁ s₂ t₁ t₂ : ℝ, 0 ≤ c → c < s₁ → s₁ ≤ s₂ → s₂ ≤ t₁ → t₁ ≤ t₂ →
    0 ≤ upperF n c s₂ t₁ - upperF n c s₁ t₁ - upperF n c s₂ t₂ + upperF n c s₁ t₂

private theorem K_cont {X : Type*} [TopologicalSpace X] (n : ℕ)
    {a b c : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t => K n (a t) (b t) (c t)) := by
  simp only [K, deltaKernel, kappaKernel, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply Continuous.sub
  · refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((ha.pow _).mul (hb.pow _)).mul (hc.pow _)
  · exact (Real.continuous_rpow_const (show 0 ≤ (n : ℝ) / 3 by positivity)).comp
      ((ha.mul hb).mul hc)

private theorem upperF_continuousAt (n : ℕ) (c s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => upperF n c p.1 p.2) (s,t) := by
  unfold upperF
  apply ContinuousAt.div
  · exact ((K_cont n continuous_const continuous_fst continuous_snd).sub
      ((K_cont n continuous_const continuous_const continuous_snd).mul
        (K_cont n continuous_fst continuous_fst continuous_snd)).sqrt).continuousAt
  · exact ((Real.continuous_rpow_const (show 0 ≤ (n : ℝ)/2 by positivity)).comp
      (continuous_fst.mul continuous_snd)).continuousAt
  · exact (Real.rpow_pos_of_pos (mul_pos hs ht) _).ne'

/-- First derivatives in the open triangle and the nonpositive mixed derivative there. -/
def MixedDerivNonpos (n : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∃ D : ℝ → ℝ → ℝ, ∀ s t : ℝ, c < s → s < t →
    HasDerivAt (fun u => upperF n c u t) (D s t) s ∧
    ∃ v : ℝ, HasDerivAt (D s) v t ∧ v ≤ 0

theorem rect_nonneg_of_deriv_nonpos (n : ℕ) (h : MixedDerivNonpos n) : RectNonneg n := by
  intro c a b u v hc ha hab hbu huv
  obtain ⟨D,hD⟩ := h c hc
  have hmono : MonotoneOn (fun s => upperF n c s u - upperF n c s v) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => D s u - D s v) (convex_Icc ..)
    · intro s hs
      have cont (t : ℝ) (ht : u ≤ t) : ContinuousAt (fun z => upperF n c z t) s :=
        (upperF_continuousAt n c s t (by linarith [hs.1]) (by linarith)).comp (f := fun z : ℝ => (z,t))
          (continuousAt_id.prodMk continuousAt_const)
      exact ((cont u le_rfl).sub (cont v huv)).continuousWithinAt
    · rw [interior_Icc]
      intro s hs
      exact ((hD s u (by linarith [hs.1]) (by linarith [hs.2])).1.sub
        (hD s v (by linarith [hs.1]) (by linarith [hs.2])).1).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      have H (t : ℝ) (ht : t ∈ Icc u v) := (hD s t (by linarith [hs.1])
        (by linarith [hs.2, ht.1])).2
      have anti : AntitoneOn (D s) (Icc u v) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
        · intro t ht
          exact (H t ht).choose_spec.1.continuousAt.continuousWithinAt
        · intro t ht
          exact (H t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
        · intro t ht
          obtain ⟨w,hw,hw'⟩ := H t (interior_subset ht)
          simpa [hw.deriv] using hw'
      exact sub_nonneg.mpr (anti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv)
  linarith [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

private def masked {m : ℕ} (x : Fin m → ℝ) (S : Finset ℝ) (f : ℝ → ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  of fun i j => if x i ∈ S ∧ x j ∈ S then (f (x i) (x j) : ℂ) else 0

private theorem masked_empty {m : ℕ} (x : Fin m → ℝ) (f : ℝ → ℝ → ℝ) :
    (masked x ∅ f).PosSemidef := by
  convert (PosSemidef.zero : (0 : Matrix (Fin m) (Fin m) ℂ).PosSemidef) using 1
  ext; simp [masked]

private theorem masked_split {m : ℕ} (x : Fin m → ℝ) {a : ℝ} {S : Finset ℝ}
    {f g : ℝ → ℝ → ℝ}
    (h : ∀ u ∈ insert a S, ∀ v ∈ insert a S, u = a ∨ v = a → f u v = g u v) :
    masked x (insert a S) f = masked x (insert a S) g + masked x S (fun u v => f u v - g u v) := by
  ext i j : 1
  simp only [masked, of_apply, Matrix.add_apply]
  by_cases hi : x i ∈ S <;> by_cases hj : x j ∈ S
  · simp [hi, hj]
  all_goals split_ifs <;> simp_all

private theorem constant_psd {m : ℕ} (x : Fin m → ℝ) (S : Finset ℝ) (w : ℝ) (hw : 0 ≤ w) :
    (masked x S (fun _ _ => w)).PosSemidef := by
  let u (i : Fin m) : ℂ := if x i ∈ S then ↑(Real.sqrt w) else 0
  convert posSemidef_vecMulVec_self_star u using 1
  ext i j : 1
  by_cases hi : x i ∈ S <;> by_cases hj : x j ∈ S <;>
    simp [masked, vecMulVec, u, hi, hj, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]

/-- Successively remove the largest endpoint. Each step adds the indicator
of the remaining interval times its transpose, with a nonnegative weight. -/
private theorem max_psd {m : ℕ} (x : Fin m → ℝ) (S : Finset ℝ) (g : ℝ → ℝ)
    (hg : ∀ a ∈ S, 0 ≤ g a) (ha : AntitoneOn g (↑S)) :
    (masked x S (fun u v => g (max u v))).PosSemidef := by
  induction S using Finset.induction_on_max generalizing g with
  | empty => exact masked_empty .. 
  | insert b S hlt ih =>
    let T := insert b S
    have hb (v : ℝ) (hv : v ∈ T) : v ≤ b := by
      rcases Finset.mem_insert.mp hv with rfl|h
      · rfl
      · exact (hlt v h).le
    have eq := masked_split x (a := b) (S := S) (f := fun u v => g (max u v))
      (g := fun _ _ => g b) (by
        intro u hu v hv h
        rcases h with rfl|rfl
        · rw [max_eq_left (hb v hv)]
        · rw [max_eq_right (hb u hu)])
    rw [eq]
    apply (constant_psd x T _ (hg b (Finset.mem_insert_self ..))).add
    apply ih (fun u => g u - g b)
    · intro u hu
      exact sub_nonneg.mpr (ha (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self ..) (hlt u hu).le)
    · intro u hu v hv huv
      exact sub_le_sub_right (ha (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv) huv) _

/-- Remove the smallest left endpoint. The corresponding row difference
is a decreasing function of the right endpoint. -/
private theorem interval_psd {m : ℕ} (x : Fin m → ℝ) (S : Finset ℝ) (F : ℝ → ℝ → ℝ)
    (hr : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, a ≤ b → b ≤ u → u ≤ v →
      F b v - F a v ≤ F b u - F a u)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ S, a ≤ b → b ≤ t → F a t ≤ F b t)
    (h0 : ∀ a ∈ S, ∀ t ∈ S, a ≤ t → 0 ≤ F a t)
    (ht : ∀ a ∈ S, ∀ u ∈ S, ∀ v ∈ S, a ≤ u → u ≤ v → F a v ≤ F a u) :
    (masked x S (fun u v => F (min u v) (max u v))).PosSemidef := by
  induction S using Finset.induction_on_min generalizing F with
  | empty => exact masked_empty ..
  | insert a S hlt ih =>
    let T := insert a S
    have ha : a ∈ T := Finset.mem_insert_self ..
    have hsT {z : ℝ} (hz : z ∈ S) : z ∈ T := Finset.mem_insert_of_mem hz
    have low (v : ℝ) (hv : v ∈ T) : a ≤ v := by
      rcases Finset.mem_insert.mp hv with rfl|h
      · rfl
      · exact (hlt v h).le
    rw [masked_split x (g := fun u v => F a (max u v)) (by
      intro u hu v hv h
      rcases h with rfl|rfl
      · rw [min_eq_left (low v hv)]
      · rw [min_eq_right (low u hu)])]
    apply (max_psd x T (F a) (fun t h => h0 _ ha _ h (low _ h))
      (fun u hu v hv huv => ht a ha u hu v hv (low _ hu) huv)).add
    apply ih (fun s t => F s t - F a t)
    · intro p hp q hq u hu v hv hpq hqu huv
      linarith [hr p (hsT hp) q (hsT hq) u (hsT hu) v (hsT hv) hpq hqu huv]
    · intro p hp q hq t ht' hpq hqt
      exact sub_le_sub_right (hs _ (hsT hp) _ (hsT hq) _ (hsT ht') hpq hqt) _
    · intro p hp t ht' hpt
      exact sub_nonneg.mpr (hs a ha p (hsT hp) t (hsT ht') (hlt p hp).le hpt)
    · intro p hp u hu v hv hpu huv
      exact hr a ha p (hsT hp) u (hsT hu) v (hsT hv) (hlt p hp).le hpu huv

private abbrev mass (n : ℕ) : ℝ := ((compositions n 3).card : ℝ)⁻¹

private theorem mass_pos (n : ℕ) : 0 < mass n := by
  apply inv_pos.mpr
  rw [card_compositions n 3 (by decide)]
  exact_mod_cast Nat.choose_pos (by omega)

private def geom (n : ℕ) (x u : ℝ) := ∑ i ∈ Finset.range (n+1), (x*u)^i

private theorem triangle_poly (n : ℕ) (x y : ℝ) :
    kappaKernel n 3 ![x,y,1] = mass n *
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        if i+j ≤ n then x^i*y^j else 0 := by
  classical
  unfold kappaKernel
  congr 1
  rw [← Finset.sum_product']
  change _ = ∑ p ∈ (Finset.range (n+1)) ×ˢ (Finset.range (n+1)),
    if p.1+p.2 ≤ n then x^p.1*y^p.2 else 0
  rw [← Finset.sum_filter]
  have total {e : Fin 3 → ℕ} (he : e ∈ compositions n 3) : e 0 + e 1 + e 2 = n := by
    simpa [Fin.sum_univ_three] using mem_compositions.mp he
  apply Finset.sum_bij (fun e _ => (e 0, e 1))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have := total he
    omega
  · intro e he f hf h
    have := total he
    have := total hf
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    funext k; fin_cases k <;> dsimp <;> omega
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    refine ⟨![p.1,p.2,n-(p.1+p.2)], mem_compositions.mpr ?_, rfl⟩
    rw [Fin.sum_univ_three]
    change p.1+p.2+(n-(p.1+p.2)) = n
    omega
  · intro e _
    rw [Fin.prod_univ_three]
    change x ^ e 0 * y ^ e 1 * 1 ^ e 2 = _
    simp

private theorem geom_lim (n : ℕ) (x : ℝ) :
    Tendsto (geom n x) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (geom n x) := by unfold geom; fun_prop
  have he : geom n x 0 = 1 := by
    simp [geom, zero_pow_eq, Finset.sum_ite_eq']
  exact he ▸ hc.continuousAt.continuousWithinAt

private theorem pow_lim {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ => u^r) (𝓝[>] 0) (𝓝 0) := by
  simpa [ContinuousWithinAt, Real.zero_rpow hr.ne'] using
    (Real.continuous_rpow_const hr.le).continuousAt.continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := (0 : ℝ))

/-- The rectangular finite geometric sum factors exactly. The omitted corner
has total degree greater than n, and the central geometric mean has degree 2n/3. -/
private theorem kernel_error (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun u : ℝ => (K n (x*u) (y*u) 1 - mass n * geom n x u * geom n y u) /
      u^((n : ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
  let tail (i j : ℕ) (u : ℝ) :=
    if i+j ≤ n then 0 else x^i*y^j*u^((i:ℝ)+j-(n:ℝ)/2)
  have htail (i j : ℕ) : Tendsto (tail i j) (𝓝[>] 0) (𝓝 0) := by
    by_cases h : i+j ≤ n
    · simp [tail, h]
    · have h' : (n : ℝ) < (i : ℝ)+j := by exact_mod_cast Nat.lt_of_not_ge h
      simpa [tail,h] using (pow_lim (r := (i:ℝ)+j-(n:ℝ)/2) (by linarith)).const_mul (x^i*y^j)
  let R := Finset.range (n+1)
  have ht : Tendsto (fun u => ∑ i ∈ R, ∑ j ∈ R, tail i j u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum R (fun i _ => tendsto_finsetSum R (fun j _ => htail i j))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcenter := (pow_lim (r := (n:ℝ)/6) (by positivity)).const_mul ((x*y)^((n:ℝ)/3))
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from
    (by simpa using (ht.const_mul (-(mass n))).sub hcenter)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have up : 0 < u := hu
  let H := u^((n:ℝ)/2)
  have hH : H ≠ 0 := (Real.rpow_pos_of_pos up _).ne'
  have hterm (i j : ℕ) :
      ((if i+j ≤ n then (x*u)^i*(y*u)^j else 0) - (x*u)^i*(y*u)^j) =
      -tail i j u * H := by
    by_cases h : i+j ≤ n
    · simp [tail,h]
    · simp only [h, ite_false, zero_sub, tail, H, mul_pow]
      rw [neg_mul, mul_assoc (x^i*y^j), ← Real.rpow_add up]
      rw [show (i:ℝ)+j-(n:ℝ)/2+(n:ℝ)/2 = i+j by ring, Real.rpow_add up,
        Real.rpow_natCast, Real.rpow_natCast]
      ring
  have hsum : (∑ i ∈ R, ∑ j ∈ R, if i+j ≤ n then (x*u)^i*(y*u)^j else 0) -
      geom n x u * geom n y u = -(∑ i ∈ R, ∑ j ∈ R, tail i j u) * H := by
    unfold geom
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, R, ← Finset.sum_sub_distrib, hterm, neg_mul,
      ← Finset.sum_neg_distrib]
    simp only [Finset.sum_mul, neg_mul]
  have hgeom : ((x*u)*(y*u)*1)^((n:ℝ)/3) = (x*y)^((n:ℝ)/3) * u^((n:ℝ)/6)*H := by
    dsimp only [H]
    rw [show (x*u)*(y*u)*1 = (x*y)*(u*u) by ring, Real.mul_rpow (mul_nonneg hx hy)
      (mul_nonneg up.le up.le), Real.mul_rpow up.le up.le, mul_assoc ((x*y)^((n:ℝ)/3)),
      ← Real.rpow_add up, ← Real.rpow_add up]
    congr 2; ring
  simp only [K, deltaKernel, Fin.prod_univ_three, triangle_poly]
  change _ = (mass n * (∑ i ∈ R, ∑ j ∈ R, if i+j ≤ n then (x*u)^i*(y*u)^j else 0) -
    ((x*u)*(y*u)*1)^((n:ℝ)/3) - mass n*geom n x u*geom n y u) / H
  rw [hgeom, eq_div_iff hH]
  linear_combination -(mass n) * hsum

private theorem sqrt_error {X : Type*} {l : Filter X} {A g H : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hg : Tendsto g l (𝓝 r)) (hH : Tendsto H l (𝓝 0))
    (hpos : ∀ᶠ u in l, 0 < H u ∧ 0 ≤ A u)
    (hE : Tendsto (fun u => (A u - g u * g u) / H u) l (𝓝 0)) :
    Tendsto (fun u => Real.sqrt (A u)) l (𝓝 r) ∧
    Tendsto (fun u => (Real.sqrt (A u) - g u) / H u) l (𝓝 0) := by
  have hA : Tendsto A l (𝓝 (r*r)) := by
    apply (show Tendsto _ _ (𝓝 (r*r)) from by simpa using (hE.mul hH).add (hg.mul hg)).congr'
    filter_upwards [hpos] with u hu
    field_simp [hu.1.ne']
    ring
  have hroot : Tendsto (fun u => Real.sqrt (A u)) l (𝓝 r) := by
    simpa [Real.sqrt_mul_self hr.le] using hA.sqrt
  refine ⟨hroot, ?_⟩
  have hden := hroot.add hg
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using hE.div hden (by linarith)).congr'
  filter_upwards [hpos, hden.eventually_ne (show r+r ≠ 0 by linarith)] with u hu hne
  dsimp at hne ⊢
  field_simp [hu.1.ne', hne]
  nlinarith [Real.sq_sqrt hu.2]

private theorem norm_error (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun u : ℝ => (K n (x*u) (y*u) 1 -
      Real.sqrt (K n (x*u) (x*u) 1 * K n (y*u) (y*u) 1)) / u^((n:ℝ)/2))
      (𝓝[>] 0) (𝓝 0) := by
  let r := Real.sqrt (mass n)
  let g (z u : ℝ) := r * geom n z u
  let A (z w u : ℝ) := K n (z*u) (w*u) 1
  let H (u : ℝ) := u^((n:ℝ)/2)
  have hr : 0 < r := Real.sqrt_pos.mpr (mass_pos n)
  have gr (z : ℝ) : Tendsto (g z) (𝓝[>] 0) (𝓝 r) := by
    simpa [g] using (geom_lim n z).const_mul r
  have prod (z w u : ℝ) : g z u * g w u = mass n * geom n z u * geom n w u := by
    dsimp only [g,r]
    linear_combination geom n z u * geom n w u * Real.sq_sqrt (mass_pos n).le
  have err (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
      Tendsto (fun u => (A z w u - g z u*g w u)/H u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [prod, A, H] using kernel_error n hn z w hz hw
  have diag (z : ℝ) (hz : 0 ≤ z) := sqrt_error (A := A z z) (H := H) hr (gr z)
    (pow_lim (by exact div_pos (by exact_mod_cast (show 0<n by omega)) (by norm_num)))
    (by filter_upwards [self_mem_nhdsWithin] with u hu
        have h : 0 < u := hu
        exact ⟨Real.rpow_pos_of_pos h _, K_nn n (mul_nonneg hz h.le) (mul_nonneg hz h.le) zero_le_one⟩)
    (err z z hz hz)
  obtain ⟨_,ex⟩ := diag x hx
  obtain ⟨ry,ey⟩ := diag y hy
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by
    simpa using ((err x y hx hy).sub (ex.mul ry)).sub ((gr x).mul ey)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  rw [Real.sqrt_mul (K_nn n (mul_nonneg hx hp.le) (mul_nonneg hx hp.le) zero_le_one)]
  dsimp only [A,H]
  ring

private theorem K_scale (n : ℕ) {s x y z : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    K n (s*x) (s*y) (s*z) = s^n * K n x y z := by
  let v := ![x,y,z]
  have hv (i : Fin 3) : 0 ≤ v i := by fin_cases i <;> assumption
  have he : ![s*x,s*y,s*z] = fun i : Fin 3 => s * v i := by funext i; fin_cases i <;> rfl
  have hm (e : Fin 3 → ℕ) (h : e ∈ compositions n 3) :
      (∏ j, (s * v j) ^ e j) = s ^ n * ∏ j, v j ^ e j := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_compositions.mp h]
  unfold K deltaKernel kappaKernel
  rw [he, Finset.sum_congr rfl hm, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs _) (Finset.prod_nonneg (fun j _ => hv j)),
    ← Real.rpow_natCast_mul hs]
  norm_num
  ring_nf
  rw [Real.rpow_natCast]

private theorem upperF_scale (n : ℕ) {u c s t : ℝ} (hu : 0 < u)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    upperF n (u*c) (u*s) (u*t) = upperF n c s t := by
  simp only [upperF, K_scale n hu.le hc hs ht, K_scale n hu.le hc hc ht, K_scale n hu.le hs hs ht]
  rw [show u^n*K n c c t*(u^n*K n s s t) = (u^n*u^n)*(K n c c t*K n s s t) by ring,
    Real.sqrt_mul (mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hu.le _)),
    Real.sqrt_mul_self (pow_nonneg hu.le n)]
  rw [show u*s*(u*t) = (u*u)*(s*t) by ring,
    Real.mul_rpow (mul_nonneg hu.le hu.le) (mul_nonneg hs ht), Real.mul_rpow hu.le hu.le,
    ← Real.rpow_add hu, show (n:ℝ)/2+n/2 = n by ring, Real.rpow_natCast, ← mul_sub]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hu.ne')

theorem upperF_tendsto_atTop (n : ℕ) (hn : 1 ≤ n) (c s : ℝ) (hc : 0 ≤ c) (hs : c < s) :
    Tendsto (fun t => upperF n c s t) atTop (𝓝 0) := by
  have sp : 0 < s := hc.trans_lt hs
  have h := ((norm_error n hn c s hc sp.le).div_const (s^((n:ℝ)/2))).comp
    tendsto_inv_atTop_nhdsGT_zero
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← upperF_scale n (inv_pos.mpr ht) hc sp.le ht.le]
  simp only [upperF, inv_mul_cancel₀ ht.ne', mul_one, mul_comm t⁻¹,
    Real.mul_rpow sp.le (inv_nonneg.mpr ht.le)]
  dsimp only [Function.comp_apply]
  ring

theorem upperF_tendsto_left (n : ℕ) (hn : 1 ≤ n) (c t : ℝ) (hc : 0 ≤ c) (ht : c < t) :
    Tendsto (fun s => upperF n c s t) (𝓝[>] c) (𝓝 0) := by
  rcases hc.eq_or_lt with h|cp
  · subst c
    have hlim : Tendsto (fun s : ℝ => t*s⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    apply ((upperF_tendsto_atTop n hn 0 1 le_rfl zero_lt_one).comp hlim).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have sp : 0 < s := hs
    have eq := upperF_scale n sp (c := 0) (s := 1) (t := t*s⁻¹) le_rfl zero_le_one
      (mul_nonneg ht.le (inv_nonneg.mpr sp.le))
    simpa [show s*(t*s⁻¹) = t by field_simp] using eq.symm
  · have h := (upperF_continuousAt n c c t cp (cp.trans ht)).comp (f := fun s : ℝ => (s,t))
        (continuousAt_id.prodMk continuousAt_const)
    have h0 : upperF n c c t = 0 := by
      simp [upperF, Real.sqrt_mul_self (K_nn n hc hc (hc.trans ht.le))]
    exact h0 ▸ h.continuousWithinAt

theorem upperPSD_of_rect_nonneg (n : ℕ) (hn : 1 ≤ n) (h : RectNonneg n) : UpperPSD n := by
  intro c hc m x hx
  let F := upperF n c
  have left (a b t : ℝ) (ha : c < a) (hab : a ≤ b) (hbt : b ≤ t) : F a t ≤ F b t := by
    have hlim := (upperF_tendsto_atTop n hn c b hc (ha.trans_le hab)).sub
      (upperF_tendsto_atTop n hn c a hc ha)
    have := le_of_tendsto (f := fun v => F b v - F a v) hlim
      (b := F b t - F a t) (by
        filter_upwards [eventually_ge_atTop t] with v hv
        linarith [h c a b t v hc ha hab hbt hv])
    linarith
  have right (a u v : ℝ) (ha : c < a) (hau : a ≤ u) (huv : u ≤ v) : F a v ≤ F a u := by
    have hlim := (upperF_tendsto_left n hn c u hc (ha.trans_le hau)).sub
      (upperF_tendsto_left n hn c v hc ((ha.trans_le hau).trans_le huv))
    have := le_of_tendsto (f := fun z => F z u - F z v) hlim
      (b := F a u - F a v) (by
        filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ha).filter_mono
          (nhdsWithin_le_nhds : 𝓝[>] c ≤ 𝓝 c)] with z hz hza
        linarith [h c z a u v hc hz hza.le hau huv])
    linarith
  have nn (a t : ℝ) (ha : c < a) (hat : a ≤ t) : 0 ≤ F a t :=
    le_of_tendsto (upperF_tendsto_atTop n hn c a hc ha)
      ((eventually_ge_atTop t).mono fun _ hv => right a t _ ha hat hv)
  let S := Finset.univ.image x
  have above {z : ℝ} (hz : z ∈ S) : c < z := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact hx p
  have hxS (p : Fin m) : x p ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hs := interval_psd x S F
    (fun a ha b _ u _ v _ hab hbu huv => by linarith [h c a b u v hc (above ha) hab hbu huv])
    (fun a ha b _ t _ => left a b t (above ha))
    (fun a ha t _ => nn a t (above ha))
    (fun a ha u _ v _ => right a u v (above ha))
  let w (p : Fin m) : ℂ := ↑((x p)^((n:ℝ)/2))
  convert (posSemidef_vecMulVec_self_star w).hadamard hs using 1
  ext p q : 1
  have hp := hx p
  have hq := hx q
  have eq (s t : ℝ) (hs : c < s) (ht : c < t) :
      upperEntry n c s t = s^((n:ℝ)/2)*t^((n:ℝ)/2)*F (min s t) (max s t) := by
    have sp := hc.trans_lt hs
    have tp := hc.trans_lt ht
    rcases le_total s t with hst|hts
    · simp only [upperEntry, min_eq_left hst, max_eq_right hst,
        F, upperF, Real.mul_rpow sp.le tp.le]
      field_simp [(Real.rpow_pos_of_pos sp ((n:ℝ)/2)).ne', (Real.rpow_pos_of_pos tp ((n:ℝ)/2)).ne']
    · simp only [upperEntry, min_eq_right hts, max_eq_left hts,
        F, upperF, Real.mul_rpow tp.le sp.le]
      rw [swap₂ n c t s]
      field_simp [(Real.rpow_pos_of_pos sp ((n:ℝ)/2)).ne', (Real.rpow_pos_of_pos tp ((n:ℝ)/2)).ne']
  simp [masked, hxS, hadamard_apply, vecMulVec, w, eq _ _ hp hq]

theorem conjectureE_allDim_m3_of_rect_nonneg (n : ℕ) (hn : 1 ≤ n) (h : RectNonneg n) (d : ℕ) :
    ConjectureE d n 3 :=
  conjectureE_allDim_m3_of_upperPSD n hn (upperPSD_of_rect_nonneg n hn h) d

theorem conjectureL_allDim_m3_of_rect_nonneg (n : ℕ) (hn : 1 ≤ n) (h : RectNonneg n) (d : ℕ) :
    ConjectureL d n 3 :=
  conjectureE_implies_conjectureL (by decide) (conjectureE_allDim_m3_of_rect_nonneg n hn h d)

theorem conjectureL_allDim_3_n_of_rect_nonneg (n : ℕ) (hn : 1 ≤ n) (h : RectNonneg n) (d : ℕ) :
    ConjectureL d 3 n := conjectureL_symm (conjectureL_allDim_m3_of_rect_nonneg n hn h d)

theorem conjectureE_allDim_m3_of_mixedDeriv_nonpos (n : ℕ) (hn : 1 ≤ n) (h : MixedDerivNonpos n)
    (d : ℕ) : ConjectureE d n 3 :=
  conjectureE_allDim_m3_of_rect_nonneg n hn (rect_nonneg_of_deriv_nonpos n h) d

end
end RefinedBMV
