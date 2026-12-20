import Foundation

/-! All-dimension refined BMV inequalities via the rational Gram certificates in
`kernel_general/cubic_certificates.py` and `kernel_general/quartic_certificate.py`.
The rational kernels are used only on positive spectra. The polynomial path expansion
extends their trace inequalities to semidefinite spectra by continuity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open Matrix MeasureTheory Filter Set
open scoped BigOperators ComplexOrder MatrixOrder Topology

noncomputable section

private def quadratic {d : ℕ} (R : Fin d → Fin d → ℝ) (f : Fin d → ℝ) :=
  ∑ i, ∑ j, R i j * (f i * f j)

private structure admitsGram (K : ℝ → ℝ → ℝ) : Prop where
  eval : ∀ {d : ℕ} (a : Fin d → ℝ), (∀ i, 0 < a i) →
    ∀ R : Fin d → Fin d → ℝ, (∀ f, 0 ≤ quadratic R f) →
      0 ≤ ∑ i, ∑ j, R i j * K (a i) (a j)

private theorem gram_outer (φ : ℝ → ℝ) : admitsGram (fun s t => φ s * φ t) :=
  ⟨fun a _ _ h => h (φ ∘ a)⟩

private theorem gram_add {K L : ℝ → ℝ → ℝ} (hK : admitsGram K) (hL : admitsGram L) :
    admitsGram (fun s t => K s t + L s t) := by
  constructor
  intro d a ha R hR
  simpa only [mul_add, Finset.sum_add_distrib] using add_nonneg (hK.eval a ha R hR) (hL.eval a ha R hR)

private theorem gram_scale {K : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hK : admitsGram K) :
    admitsGram (fun s t => c * K s t) := by
  constructor
  intro d a ha R hR
  simpa only [mul_left_comm (R _ _) c, ← Finset.mul_sum] using mul_nonneg hc (hK.eval a ha R hR)

private theorem gram_congr {K : ℝ → ℝ → ℝ} (φ : ℝ → ℝ) (hK : admitsGram K) :
    admitsGram (fun s t => (φ s * φ t) * K s t) := by
  constructor
  intro d a ha R hR
  let S i j := R i j * (φ (a i) * φ (a j))
  have hS (f : Fin d → ℝ) : 0 ≤ quadratic S f := by
    have h := hR (fun i => φ (a i) * f i)
    simpa only [S, quadratic, mul_assoc, mul_left_comm, mul_comm] using h
  simpa only [S, mul_assoc] using hK.eval a ha S hS

/-- Laplace representation of the Cauchy multiplier on strictly positive nodes. -/
private theorem gram_cauchy {K : ℝ → ℝ → ℝ} (hK : admitsGram K) :
    admitsGram (fun s t => K s t / (s+t)) := by
  constructor
  intro d a ha R hR
  let g (i j : Fin d) (u : ℝ) := R i j * K (a i) (a j) * Real.exp (-(a i + a j) * u)
  have hint (i j) : IntegrableOn (g i j) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (ha i) (ha j))) 0).const_mul _
  have heval (i j) : ∫ u in Ioi (0 : ℝ), g i j u = R i j * (K (a i) (a j) / (a i + a j)) := by
    rw [show g i j = _ from rfl, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (ha i) (ha j)))]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]; ring
  have hpos (u : ℝ) : 0 ≤ ∑ i, ∑ j, g i j u := by
    have h := (gram_congr (fun s => Real.exp (-s*u)) hK).eval a ha R hR
    simpa only [g, neg_add, add_mul, mul_add, Real.exp_add, mul_comm, mul_left_comm, mul_assoc] using h
  have h := integral_nonneg (μ := volume.restrict (Ioi (0 : ℝ))) (show (0 : ℝ → ℝ) ≤ (fun u => ∑ i, ∑ j, g i j u) from hpos)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))] at h
  simpa only [integral_finsetSum _ (fun j _ => hint _ j), heval] using h

private theorem sum_heads {V : Type*} [Fintype V] {k : ℕ} (f : (Fin (k+1) → V) → ℝ) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_triples {V : Type*} [Fintype V] (f : (Fin 3 → V) → ℝ) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  simp [sum_heads, show (default : Fin 0 → V) = ![] from Subsingleton.elim _ _]

private theorem sum_quadruples {V : Type*} [Fintype V] (f : (Fin 4 → V) → ℝ) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, ∑ l, f ![i,j,k,l] := by
  simp [sum_heads, show (default : Fin 0 → V) = ![] from Subsingleton.elim _ _]

/-- Extend a path-sum inequality from positive diagonal entries by a common shift. -/
private theorem path_nonneg_of_pos {n m d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ a : Fin d → ℝ, (∀ i, 0 < a i) →
      0 ≤ ∑ p : Fin m → Fin d, (pathWeight B p).re * deltaKernel n m (a ∘ p))
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ p : Fin m → Fin d, (pathWeight B p).re * deltaKernel n m (a ∘ p) := by
  let F := fun t : ℝ => ∑ p : Fin m → Fin d,
    (pathWeight B p).re * deltaKernel n m ((fun i => a i + t) ∘ p)
  have hc : Continuous F := by
    unfold F deltaKernel kappaKernel
    simp only [Function.comp_apply]
    fun_prop (disch := positivity)
  have hh := ge_of_tendsto (f := F) (x := 𝓝[>] 0) hc.continuousWithinAt
    (eventually_nhdsWithin_of_forall (fun t ht => h _ (fun i => add_pos_of_nonneg_of_pos (ha i) ht)))
  simpa [F, Function.comp_def] using hh

private theorem triangle_quad {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.PosSemidef)
    (i : Fin d) (f : Fin d → ℝ) :
    0 ≤ quadratic (fun j k => (B i j * B j k * B k i).re) f := by
  let v j := (f j : ℂ) * B j i
  have h := hB.re_dotProduct_nonneg v
  change 0 ≤ (∑ j, star (v j) * ∑ k, B j k * v k).re at h
  simp only [Finset.mul_sum, Complex.re_sum] at h
  have he (j k) : (star (v j) * (B j k * v k)).re =
      (B i j * B j k * B k i).re * (f j * f k) := by
    simp only [v, star_mul', hB.1.apply, show ∀ x : ℝ, star (x : ℂ) = x from Complex.conj_ofReal]
    rw [show (f j : ℂ) * B i j * (B j k * ((f k : ℂ) * B k i)) =
      (B i j * B j k * B k i) * ((f j * f k : ℝ) : ℂ) by push_cast; ring]
    simp
  simpa only [quadratic, he] using h

private theorem opposite_quad {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.IsHermitian)
    (i k : Fin d) (f : Fin d → ℝ) :
    0 ≤ quadratic (fun j l => (B i j * B j k * B k l * B l i).re) f := by
  let v j := (f j : ℂ) * (B i j * B j k)
  have h := Complex.normSq_nonneg (∑ j, v j)
  have he : (∑ j, v j) * star (∑ j, v j) = ((Complex.normSq (∑ j, v j) : ℝ) : ℂ) :=
    Complex.mul_conj _
  have hh := congrArg Complex.re he
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Complex.ofReal_re] at hh
  have hv (j l) : (v j * star (v l)).re = (B i j * B j k * B k l * B l i).re * (f j * f l) := by
    simp only [v, star_mul', hB.apply, show ∀ x : ℝ, star (x : ℂ) = x from Complex.conj_ofReal]
    rw [show (f j : ℂ) * (B i j * B j k) * ((f l : ℂ) * (B l i * B k l)) =
      (B i j * B j k * B k l * B l i) * ((f j * f l : ℝ) : ℂ) by push_cast; ring]
    simp
  rw [Finset.sum_comm] at hh
  simpa only [quadratic, ← hv, hh] using h

private theorem cycle3 {V : Type*} [Fintype V] (f : V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]; congr 1; funext j; rw [Finset.sum_comm]

private theorem cycle4 {V : Type*} [Fintype V] (f : V → V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f j k l i) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  rw [Finset.sum_comm]; congr 1; funext j; rw [Finset.sum_comm]; congr 1; funext k
  rw [Finset.sum_comm]

private theorem cubic_bound {n : ℕ} {N : ℝ} (hN : 0 < N) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ c, 0 < c → admitsGram (K c))
    (hid : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      N * deltaKernel n 3 ![x,y,z] = K x y z + K y z x + K z x y)
    (d : ℕ) : ConjectureE d n 3 := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  apply sub_nonneg.mp
  rw [path_expansion_re n 3 (by decide) a ha B]
  apply path_nonneg_of_pos B _ a ha
  intro b hb
  rw [sum_triples]
  let T (i j k : Fin d) := (B i j * B j k * B k i).re * K (b i) (b j) (b k)
  have pos : 0 ≤ ∑ i, ∑ j, ∑ k, T i j k := Finset.sum_nonneg fun i _ =>
    (hK (b i) (hb i)).eval b hb _ (triangle_quad hB i)
  have he (i j k : Fin d) :
      N * ((pathWeight B ![i,j,k]).re * deltaKernel n 3 (b ∘ ![i,j,k])) =
        T i j k + T j k i + T k i j := by
    have hw : pathWeight B ![i,j,k] = B i j * B j k * B k i := by
      rw [pathWeight, Fin.prod_univ_three]; rfl
    have hv : b ∘ ![i,j,k] = ![b i,b j,b k] := by funext t; fin_cases t <;> rfl
    rw [hw, hv, mul_left_comm, hid _ _ _ (hb _) (hb _) (hb _)]
    have rot : B j k * B k i * B i j = B i j * B j k * B k i := by ring
    have rot' : B k i * B i j * B j k = B i j * B j k * B k i := by ring
    simp only [T, rot, rot', mul_add]
  have hs : N * (∑ i, ∑ j, ∑ k, (pathWeight B ![i,j,k]).re *
      deltaKernel n 3 (b ∘ ![i,j,k])) = 3 * ∑ i, ∑ j, ∑ k, T i j k := by
    simp only [Finset.mul_sum _ _ N, he, Finset.sum_add_distrib]
    rw [cycle3 T]
    have hh := cycle3 (fun i j k => T j k i)
    linarith [cycle3 T]
  exact nonneg_of_mul_nonneg_right (hs.ge.trans' (by positivity)) hN


private theorem sum_composition_list {n m : ℕ} (hm : 1 ≤ m)
    (cs : List (Fin m → ℕ)) (hd : cs.Nodup)
    (hs : ∀ c ∈ cs, ∑ i, c i = n)
    (hc : cs.length = Nat.choose (n + m - 1) (m - 1)) (f : (Fin m → ℕ) → ℝ) :
    ∑ c ∈ compositions n m, f c = (cs.map f).sum := by
  let s : Finset (Fin m → ℕ) := ⟨cs, hd⟩
  have he : s = compositions n m := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun c h => mem_compositions.mpr (hs c h)
    · rw [card_compositions n m hm, ← hc]
      exact le_rfl
  rw [← he]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def comps4_4 : List (Fin 4 → ℕ) := [
  ![0,0,0,4], ![0,0,1,3], ![0,0,2,2], ![0,0,3,1], ![0,0,4,0], ![0,1,0,3], ![0,1,1,2],
  ![0,1,2,1], ![0,1,3,0], ![0,2,0,2], ![0,2,1,1], ![0,2,2,0], ![0,3,0,1], ![0,3,1,0],
  ![0,4,0,0], ![1,0,0,3], ![1,0,1,2], ![1,0,2,1], ![1,0,3,0], ![1,1,0,2], ![1,1,1,1],
  ![1,1,2,0], ![1,2,0,1], ![1,2,1,0], ![1,3,0,0], ![2,0,0,2], ![2,0,1,1], ![2,0,2,0],
  ![2,1,0,1], ![2,1,1,0], ![2,2,0,0], ![3,0,0,1], ![3,0,1,0], ![3,1,0,0], ![4,0,0,0]]

private def defect4_4 (x y z w : ℝ) :=
  (((((w^4 + z*w^3) + (z^2*w^2 + z^3*w)) + ((z^4 + y*w^3) + (y*z*w^2 + y*z^2*w))) + (((y*z^3 +
    y^2*w^2) + (y^2*z*w + y^2*z^2)) + ((y^3*w + y^3*z) + (y^4 + (x*w^3 + x*z*w^2))))) + ((((x*z^2*w +
    x*z^3) + (x*y*w^2 + x*y*z*w)) + ((x*y*z^2 + x*y^2*w) + (x*y^2*z + (x*y^3 + x^2*w^2)))) +
    (((x^2*z*w + x^2*z^2) + (x^2*y*w + x^2*y*z)) + ((x^2*y^2 + x^3*w) + (x^3*z + (x^3*y + x^4)))))) - 35*(x*y*z*w)^1

private theorem delta4_4 (x y z w : ℝ) :
    35 * deltaKernel 4 4 ![x,y,z,w] = defect4_4 x y z w := by
  rw [deltaKernel, kappaKernel, sum_composition_list (cs := comps4_4) (by decide)
    (by decide) (by decide) (by decide), card_compositions _ _ (by decide)]
  rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [comps4_4, defect4_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_four, Matrix.cons_val, Nat.reduceAdd, Nat.reduceSub,
    show Nat.choose 7 3 = 35 by decide, Nat.cast_ofNat]
  ring

private def comps6_3 : List (Fin 3 → ℕ) := [
  ![0,0,6], ![0,1,5], ![0,2,4], ![0,3,3], ![0,4,2], ![0,5,1], ![0,6,0],
  ![1,0,5], ![1,1,4], ![1,2,3], ![1,3,2], ![1,4,1], ![1,5,0], ![2,0,4],
  ![2,1,3], ![2,2,2], ![2,3,1], ![2,4,0], ![3,0,3], ![3,1,2], ![3,2,1],
  ![3,3,0], ![4,0,2], ![4,1,1], ![4,2,0], ![5,0,1], ![5,1,0], ![6,0,0]]

private def defect6_3 (x y z : ℝ) :=
  ((((z^6 + (y*z^5 + y^2*z^4)) + ((y^3*z^3 + y^4*z^2) + (y^5*z + y^6))) + ((x*z^5 + (x*y*z^4 +
    x*y^2*z^3)) + ((x*y^3*z^2 + x*y^4*z) + (x*y^5 + x^2*z^4)))) + (((x^2*y*z^3 + (x^2*y^2*z^2 +
    x^2*y^3*z)) + ((x^2*y^4 + x^3*z^3) + (x^3*y*z^2 + x^3*y^2*z))) + ((x^3*y^3 + (x^4*z^2 +
    x^4*y*z)) + ((x^4*y^2 + x^5*z) + (x^5*y + x^6))))) - 28*(x*y*z)^2

private theorem delta6_3 (x y z : ℝ) :
    28 * deltaKernel 6 3 ![x,y,z] = defect6_3 x y z := by
  rw [deltaKernel, kappaKernel, sum_composition_list (cs := comps6_3) (by decide)
    (by decide) (by decide) (by decide), card_compositions _ _ (by decide)]
  rw [show ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [comps6_3, defect6_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_three, Matrix.cons_val, Nat.reduceAdd, Nat.reduceSub,
    show Nat.choose 8 2 = 28 by decide, Nat.cast_ofNat]
  ring

private def comps12_3 : List (Fin 3 → ℕ) := [
  ![0,0,12], ![0,1,11], ![0,2,10], ![0,3,9], ![0,4,8], ![0,5,7], ![0,6,6],
  ![0,7,5], ![0,8,4], ![0,9,3], ![0,10,2], ![0,11,1], ![0,12,0], ![1,0,11],
  ![1,1,10], ![1,2,9], ![1,3,8], ![1,4,7], ![1,5,6], ![1,6,5], ![1,7,4],
  ![1,8,3], ![1,9,2], ![1,10,1], ![1,11,0], ![2,0,10], ![2,1,9], ![2,2,8],
  ![2,3,7], ![2,4,6], ![2,5,5], ![2,6,4], ![2,7,3], ![2,8,2], ![2,9,1],
  ![2,10,0], ![3,0,9], ![3,1,8], ![3,2,7], ![3,3,6], ![3,4,5], ![3,5,4],
  ![3,6,3], ![3,7,2], ![3,8,1], ![3,9,0], ![4,0,8], ![4,1,7], ![4,2,6],
  ![4,3,5], ![4,4,4], ![4,5,3], ![4,6,2], ![4,7,1], ![4,8,0], ![5,0,7],
  ![5,1,6], ![5,2,5], ![5,3,4], ![5,4,3], ![5,5,2], ![5,6,1], ![5,7,0],
  ![6,0,6], ![6,1,5], ![6,2,4], ![6,3,3], ![6,4,2], ![6,5,1], ![6,6,0],
  ![7,0,5], ![7,1,4], ![7,2,3], ![7,3,2], ![7,4,1], ![7,5,0], ![8,0,4],
  ![8,1,3], ![8,2,2], ![8,3,1], ![8,4,0], ![9,0,3], ![9,1,2], ![9,2,1],
  ![9,3,0], ![10,0,2], ![10,1,1], ![10,2,0], ![11,0,1], ![11,1,0], ![12,0,0]]

private def defect12_3 (x y z : ℝ) :=
  ((((((z^12 + y*z^11) + (y^2*z^10 + (y^3*z^9 + y^4*z^8))) + ((y^5*z^7 + (y^6*z^6 + y^7*z^5)) +
    (y^8*z^4 + (y^9*z^3 + y^10*z^2)))) + (((y^11*z + y^12) + (x*z^11 + (x*y*z^10 + x*y^2*z^9))) +
    ((x*y^3*z^8 + (x*y^4*z^7 + x*y^5*z^6)) + (x*y^6*z^5 + (x*y^7*z^4 + x*y^8*z^3))))) + ((((x*y^9*z^2 +
    x*y^10*z) + (x*y^11 + (x^2*z^10 + x^2*y*z^9))) + ((x^2*y^2*z^8 + (x^2*y^3*z^7 + x^2*y^4*z^6)) +
    (x^2*y^5*z^5 + (x^2*y^6*z^4 + x^2*y^7*z^3)))) + (((x^2*y^8*z^2 + (x^2*y^9*z + x^2*y^10)) +
    (x^3*z^9 + (x^3*y*z^8 + x^3*y^2*z^7))) + ((x^3*y^3*z^6 + (x^3*y^4*z^5 + x^3*y^5*z^4)) +
    (x^3*y^6*z^3 + (x^3*y^7*z^2 + x^3*y^8*z)))))) + (((((x^3*y^9 + x^4*z^8) + (x^4*y*z^7 + (x^4*y^2*z^6 +
    x^4*y^3*z^5))) + ((x^4*y^4*z^4 + (x^4*y^5*z^3 + x^4*y^6*z^2)) + (x^4*y^7*z + (x^4*y^8 +
    x^5*z^7)))) + (((x^5*y*z^6 + (x^5*y^2*z^5 + x^5*y^3*z^4)) + (x^5*y^4*z^3 + (x^5*y^5*z^2 +
    x^5*y^6*z))) + ((x^5*y^7 + (x^6*z^6 + x^6*y*z^5)) + (x^6*y^2*z^4 + (x^6*y^3*z^3 + x^6*y^4*z^2))))) +
    ((((x^6*y^5*z + x^6*y^6) + (x^7*z^5 + (x^7*y*z^4 + x^7*y^2*z^3))) + ((x^7*y^3*z^2 + (x^7*y^4*z +
    x^7*y^5)) + (x^8*z^4 + (x^8*y*z^3 + x^8*y^2*z^2)))) + (((x^8*y^3*z + (x^8*y^4 + x^9*z^3)) +
    (x^9*y*z^2 + (x^9*y^2*z + x^9*y^3))) + ((x^10*z^2 + (x^10*y*z + x^10*y^2)) + (x^11*z + (x^11*y +
    x^12))))))) - 91*(x*y*z)^4

private theorem delta12_3 (x y z : ℝ) :
    91 * deltaKernel 12 3 ![x,y,z] = defect12_3 x y z := by
  rw [deltaKernel, kappaKernel, sum_composition_list (cs := comps12_3) (by decide)
    (by decide) (by decide) (by decide), card_compositions _ _ (by decide)]
  rw [show ((12 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [comps12_3, defect12_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_three, Matrix.cons_val, Nat.reduceAdd, Nat.reduceSub,
    show Nat.choose 14 2 = 91 by decide, Nat.cast_ofNat]
  ring


private def outer (f : ℝ → ℝ) (s t : ℝ) := f s * f t

private def cubicCentered (G C : ℝ → ℝ → ℝ → ℝ) (c s t : ℝ) :=
  ((s-c)/(c+s) * ((t-c)/(c+t))) * (G c s t + C c s t / (s+t))

private theorem cubicCentered_gram {G C : ℝ → ℝ → ℝ → ℝ} {c : ℝ}
    (hG : admitsGram (G c)) (hC : admitsGram (C c)) : admitsGram (cubicCentered G C c) :=
  gram_congr (fun s => (s-c)/(c+s)) (gram_add hG (gram_cauchy hC))

private theorem cubic_identity {G C : ℝ → ℝ → ℝ → ℝ} {x y z D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (x+y)*(y+z)*(z+x)*D =
      (y-x)*(z-x)*((y+z)*G x y z+C x y z) +
      (z-y)*(x-y)*((z+x)*G y z x+C y z x) +
      (x-z)*(y-z)*((x+y)*G z x y+C z x y)) :
    D = cubicCentered G C x y z + cubicCentered G C y z x + cubicCentered G C z x y := by
  have hterm (c s t : ℝ) (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
      (c+s)*(s+t)*(t+c)*cubicCentered G C c s t =
      (s-c)*(t-c)*((s+t)*G c s t+C c s t) := by
    unfold cubicCentered
    field_simp; ring
  apply mul_left_cancel₀ (show (x+y)*(y+z)*(z+x) ≠ 0 by positivity)
  rw [h, mul_add ((x+y)*(y+z)*(z+x)), mul_add ((x+y)*(y+z)*(z+x)), hterm x y z hx hy hz,
    show (x+y)*(y+z)*(z+x) = (y+z)*(z+x)*(x+y) by ring, hterm y z x hy hz hx,
    show (y+z)*(z+x)*(x+y) = (z+x)*(x+y)*(y+z) by ring, hterm z x y hz hx hy]

private def g6feature0 (c s : ℝ) := c^3 + 3*c^2*s + 5*c*s^2 + 2*s^3
private def g6feature1 (c s : ℝ) := c*s^2 + (3/10)*s^3
private def g6feature2 (_c s : ℝ) := s^3

private def G6 (c s t : ℝ) :=
  outer (g6feature0 c) s t +
  (20) * outer (g6feature1 c) s t +
  (6/5) * outer (g6feature2 c) s t

private theorem gramG6 (c : ℝ) (_hc : 0 < c) : admitsGram (G6 c) := by
  unfold G6
  repeat' first | apply gram_add | apply gram_scale (by positivity) | exact gram_outer _

private def c6feature0 (_c s : ℝ) := s^2
private def c6feature1 (_c s : ℝ) := s^3

private def C6 (c s t : ℝ) :=
  (20*c^3) * outer (c6feature0 c) s t +
  (4*c) * outer (c6feature1 c) s t

private theorem gramC6 (c : ℝ) (hc : 0 < c) : admitsGram (C6 c) := by
  unfold C6
  repeat' first | apply gram_add | apply gram_scale (by positivity) | exact gram_outer _

theorem conjectureE_allDim_6_3 (d : ℕ) : ConjectureE d 6 3 := by
  apply cubic_bound (N := 28) (by norm_num) (cubicCentered G6 C6)
    (fun c hc => cubicCentered_gram (gramG6 c hc) (gramC6 c hc))
  intro x y z hx hy hz
  rw [delta6_3]
  apply cubic_identity hx hy hz
  unfold defect6_3 G6 C6 outer g6feature0 g6feature1 g6feature2 c6feature0 c6feature1
  ring

/-- The five nonzero columns of the rational LDL factorization of G12 supply its features. -/
private def g12feature0 (c s : ℝ) := c^6 + 3*c^5*s + 5*c^4*s^2 + 7*c^3*s^3 + 9*c^2*s^4 + 11*c*s^5 + (9/4)*s^6
private def g12feature1 (c s : ℝ) := c^3*s^3 + (280/129)*c^2*s^4 + (31/129)*c*s^5 + (14/43)*s^6
private def g12feature2 (c s : ℝ) := c^2*s^4 - (6745/33959)*c*s^5 - (2085/33959)*s^6
private def g12feature3 (c s : ℝ) := c*s^5 + (130686/1225327)*s^6
private def g12feature4 (_c s : ℝ) := s^6

private def G12 (c s t : ℝ) :=
  outer (g12feature0 c) s t +
  (43/2) * outer (g12feature1 c) s t +
  (33959/774) * outer (g12feature2 c) s t +
  (1225327/101877) * outer (g12feature3 c) s t +
  (105010009/19605232) * outer (g12feature4 c) s t

private theorem gramG12 (c : ℝ) (_hc : 0 < c) : admitsGram (G12 c) := by
  unfold G12
  repeat' first | apply gram_add | apply gram_scale (by positivity) | exact gram_outer _

private def c12feature0 (c s : ℝ) := c^2*s^4 - (45/7)*c*s^5 + (33/14)*s^6
private def c12feature1 (c s : ℝ) := c*s^5 - (22/53)*s^6
private def c12feature2 (_c s : ℝ) := s^6

private def C12 (c s t : ℝ) :=
  ((7/3)*c) * outer (c12feature0 c) s t +
  ((53/7)*c) * outer (c12feature1 c) s t +
  ((155/212)*c) * outer (c12feature2 c) s t

private theorem gramC12 (c : ℝ) (hc : 0 < c) : admitsGram (C12 c) := by
  unfold C12
  repeat' first | apply gram_add | apply gram_scale (by positivity) | exact gram_outer _

theorem conjectureE_allDim_12_3 (d : ℕ) : ConjectureE d 12 3 := by
  apply cubic_bound (N := 91) (by norm_num) (cubicCentered G12 C12)
    (fun c hc => cubicCentered_gram (gramG12 c hc) (gramC12 c hc))
  intro x y z hx hy hz
  rw [delta12_3]
  apply cubic_identity hx hy hz
  unfold defect12_3 G12 C12 outer g12feature0 g12feature1 g12feature2 g12feature3 g12feature4 c12feature0 c12feature1 c12feature2
  ring

theorem refinedBMV_E_allDim_12_3 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (((A ^ 4 * B) ^ 3).trace).re ≤ (wordAvg 12 3 A B).re := by
  have h := conjectureE_allDim_12_3 d A B hA hB
  simpa only [show ((12 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast _ _ hA.nonneg] using h


private def quartPoly (x z s t : ℝ) :=
  3 * outer (fun u => u^2-x*z+(x-z)^2/3) s t +
  (3*(x-z)^2) * outer (fun u => u+2*(x+z)/3) s t +
  ((x-z)^2*((x+z)^2+16*x*z)/3) * outer (fun _ => 1) s t

private def quartFirst (x z s t : ℝ) :=
  (2*(x-z)^2/(x+z)^2) * outer (fun u => (x+u)*(z+u)) s t

private def quartMixed (c e s t : ℝ) :=
  (1/4) * (outer (fun u => u*(u-c)*(u+e)) s t / (s+t) / (s+t)) +
  (e/2) * (outer (fun u => u*(u-c)) s t / (s+t))

private def quart (x z s t : ℝ) :=
  quartPoly x z s t + quartFirst x z s t + 16*(quartMixed x z s t + quartMixed z x s t)

private theorem quart_gram (x z : ℝ) (hx : 0 < x) (hz : 0 < z) : admitsGram (quart x z) := by
  have mixed (c e : ℝ) (he : 0 < e) : admitsGram (quartMixed c e) := by
    apply gram_add
    · exact gram_scale (by norm_num) (gram_cauchy (gram_cauchy (gram_outer _)))
    · exact gram_scale (by positivity) (gram_cauchy (gram_outer _))
  apply gram_add (gram_add _ _) (gram_scale (by norm_num) (gram_add (mixed x z hz) (mixed z x hx)))
  · unfold quartPoly
    apply gram_add (gram_add _ _) _
    · exact gram_scale (by norm_num) (gram_outer _)
    · exact gram_scale (by positivity) (gram_outer _)
    · exact gram_scale (by positivity) (gram_outer (fun _ => 1))
  · exact gram_scale (by positivity) (gram_outer _)

private def quartNum (x z s t : ℝ) :=
  let mixedNum := fun c e => (1/4)*outer (fun u => u*(u-c)*(u+e)) s t +
    (e/2)*(s+t)*outer (fun u => u*(u-c)) s t
  (x+z)^2*(s+t)^2*quartPoly x z s t +
    2*(x-z)^2*(s+t)^2*outer (fun u => (x+u)*(z+u)) s t +
    16*(x+z)^2*(mixedNum x z + mixedNum z x)

private theorem quart_clear (x z s t : ℝ) (hx : 0 < x) (hz : 0 < z) (hs : 0 < s) (ht : 0 < t) :
    (x+z)^2*(s+t)^2*quart x z s t = quartNum x z s t := by
  have h (p q A F u v u' v' : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
      p^2*q^2*(A+(F/p^2)+16*((u/q/q+v/q)+(u'/q/q+v'/q))) =
        p^2*q^2*A + F*q^2 + 16*p^2*((u+v*q)+(u'+v'*q)) := by
    field_simp
  unfold quartNum quart quartMixed quartFirst
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination h (x+z) (s+t) (quartPoly x z s t)
    (2*(x-z)^2*outer (fun u => (x+u)*(z+u)) s t)
    ((1/4)*outer (fun u => u*(u-x)*(u+z)) s t) ((z/2)*outer (fun u => u*(u-x)) s t)
    ((1/4)*outer (fun u => u*(u-z)*(u+x)) s t) ((x/2)*outer (fun u => u*(u-z)) s t)
    (by positivity) (by positivity)

private theorem quart_identity (x y z w : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    70 * deltaKernel 4 4 ![x,y,z,w] = quart x z y w + quart y w z x := by
  have hp : (x+z)^2*(y+w)^2*(2*defect4_4 x y z w) =
      quartNum x z y w + quartNum y w z x := by
    unfold defect4_4 quartNum quartPoly outer; ring
  rw [show (70:ℝ) = 2*35 by norm_num, mul_assoc, delta4_4]
  apply mul_left_cancel₀ (show (x+z)^2*(y+w)^2 ≠ 0 by positivity)
  rw [mul_add ((x+z)^2*(y+w)^2), quart_clear x z y w hx hz hy hw,
    show (x+z)^2*(y+w)^2 = (y+w)^2*(z+x)^2 by ring, quart_clear y w z x hy hw hz hx]
  rw [show (y+w)^2*(z+x)^2 = (x+z)^2*(y+w)^2 by ring]
  exact hp

private theorem quart_paths {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian) :
    0 ≤ ∑ p : Fin 4 → Fin d, (pathWeight B p).re * deltaKernel 4 4 (a ∘ p) := by
  rw [sum_quadruples]
  let T (i j k l : Fin d) := (B i j * B j k * B k l * B l i).re * quart (a i) (a k) (a j) (a l)
  have pos : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, T i j k l := by
    apply Finset.sum_nonneg; intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun k _ => (quart_gram (a i) (a k) (ha i) (ha k)).eval a ha _ (opposite_quad hB i k)
  have he (i j k l : Fin d) :
      70 * ((pathWeight B ![i,j,k,l]).re * deltaKernel 4 4 (a ∘ ![i,j,k,l])) =
      T i j k l + T j k l i := by
    have hw : pathWeight B ![i,j,k,l] = B i j * B j k * B k l * B l i := by
      rw [pathWeight, Fin.prod_univ_four]; rfl
    have hv : a ∘ ![i,j,k,l] = ![a i,a j,a k,a l] := by funext t; fin_cases t <;> rfl
    rw [hw, hv, mul_left_comm, quart_identity _ _ _ _ (ha _) (ha _) (ha _) (ha _)]
    have rot : B j k * B k l * B l i * B i j = B i j * B j k * B k l * B l i := by ring
    simp only [T, rot, mul_add]
  have hs : (70 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, (pathWeight B ![i,j,k,l]).re *
      deltaKernel 4 4 (a ∘ ![i,j,k,l])) = 2 * ∑ i, ∑ j, ∑ k, ∑ l, T i j k l := by
    simp only [Finset.mul_sum _ _ (70 : ℝ), he, Finset.sum_add_distrib, cycle4 T, two_mul]
  linarith

theorem refinedBMV_E_allDim_4_4_hermitian
    {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re := by
  let U := star hA.1.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hD : e A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have hB' : (e B).IsHermitian := by change star (e B) = e B; rw [← map_star]; exact congrArg e hB.eq
  have h := path_nonneg_of_pos (e B)
    (fun a ha => quart_paths a ha _ hB') _ hA.eigenvalues_nonneg
  rw [← path_expansion_re 4 4 (by decide) _ hA.eigenvalues_nonneg, ← hD] at h
  have h' := sub_nonneg.mp h
  rw [evenTrace_unitary 4 4 A B hA U] at h'
  simpa only [e, Unitary.conjStarAlgAut_apply, wordAvg_unitary,
    show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num, CFC.rpow_one A hA.nonneg] using h'

theorem conjectureE_allDim_4_4 (d : ℕ) : ConjectureE d 4 4 := by
  intro A B hA hB
  simpa only [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num, CFC.rpow_one A hA.nonneg]
    using refinedBMV_E_allDim_4_4_hermitian A B hA hB.1

end
end RefinedBMV

