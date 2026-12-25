module

public import Batteries.Tactic.OpenPrivate
public import FormalChemResearch.MoharMedians.Extensions.NonProjectivePlaneGaps

@[expose] public section

namespace FormalChemResearch.MoharMedians
open Matrix Finset Unitary
set_option maxHeartbeats 1500000

noncomputable def sixthQ (d x : ℝ) : ℝ :=
  (x ^ 2 - (d - 1)) ^ 2 * (d ^ 2 - x ^ 2)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem laplace (W B : Matrix V V ℝ) (hs : W.IsSymm) (r : ℝ) :
    ((r • (1 : Matrix V V ℝ) - W) * (B * Bᵀ)).trace =
      ∑ v, ((r - ∑ u, W v u) * (∑ a, B v a ^ 2) +
        (1/2 : ℝ) * ∑ u, W v u * ∑ a, (B v a - B u a)^2) := by
  let N (v : V) := ∑ a, B v a ^ 2
  let P (u v : V) := ∑ a, B u a * B v a
  have diff (v u : V) : ∑ a, (B v a - B u a)^2 = N v + N u - 2 * P u v := by
    unfold N P
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have swap : (∑ v, ∑ u, W v u * N u) = ∑ v, ∑ u, W v u * N v := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs.apply i j]
  have hd (v : V) : (B * Bᵀ) v v = N v := by simp [Matrix.mul_apply, N, pow_two]
  have hp (u v : V) : (B * Bᵀ) u v = P u v := by simp [Matrix.mul_apply, P]
  rw [sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace, Matrix.trace]
  simp only [diag_apply, hd, show ∀ v, (W * (B * Bᵀ)) v v = ∑ u, W v u * P u v from
    fun v => by rw [Matrix.mul_apply]; simp_rw [hp], diff]
  change _ = ∑ v, ((r - ∑ u, W v u) * N v +
    (1/2 : ℝ) * ∑ u, W v u * (N v + N u - 2 * P u v))
  simp only [sub_mul, mul_sub, mul_add, sum_mul, sum_add_distrib, sum_sub_distrib,
    mul_left_comm _ (2 : ℝ), ← mul_sum, swap]
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact row expansion of the sixth spectral defect. -/
theorem sixth_weighted_laplacian (d : ℝ) :
    let W := G.adjMatrix ℝ ^ 2
    let B := W - (d - 1) • (1 : Matrix V V ℝ)
    (∑ i, sixthQ d (adjacencyEigenvalue G i)) =
      ∑ v, ((d^2 - ∑ u, W v u) * (∑ a, B v a ^ 2) +
        (1/2 : ℝ) * ∑ u, W v u * ∑ a, (B v a - B u a)^2) := by
  intro W B
  have hs : W.IsSymm := (G.isSymm_adjMatrix (α := ℝ)).pow 2
  have hb : Bᵀ = B := by simp [B, hs.eq]
  rw [← laplace W B hs, hb]
  let U := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvectorUnitary
  let D := Matrix.diagonal (adjacencyEigenvalue G)
  let T := conjStarAlgAut ℝ _ U
  have hspec : G.adjMatrix ℝ = T D := by
    unfold T D U adjacencyEigenvalue
    simpa using (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).spectral_theorem
  have he (r : ℝ) : W - r • (1 : Matrix V V ℝ) =
      T (diagonal fun i => adjacencyEigenvalue G i ^ 2 - r) := by
    have hdiag : diagonal (fun i => adjacencyEigenvalue G i ^ 2 - r) = D ^ 2 - r • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, D, diagonal_pow]
    rw [hdiag, map_sub, map_pow, map_smul, map_one, ← hspec]
  rw [show B = _ from he (d-1), ← neg_sub W, he, ← map_neg, ← map_mul, ← map_mul]
  unfold T
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp only [Unitary.coe_star_mul_self, one_mul, diagonal_neg, diagonal_mul_diagonal,
    trace_diagonal]
  exact sum_congr rfl fun i _ => by unfold sixthQ; ring

noncomputable def corrected (d s K x : ℝ) : ℝ :=
  quartic d s x - sixthQ d x / K

theorem corrected_nonneg {d s K x : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (hs2 : s^2 = d - 1) (hK : (d+s)^2 ≤ K) (hx : |x| ≤ d) :
    0 ≤ corrected d s K x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hx' : 0 ≤ x+d := by linarith
  have hb : (x-s)^2 ≤ K := by
    refine le_trans ?_ hK
    nlinarith [mul_nonneg hx' (show 0 ≤ d + 2*s - x by linarith)]
  have he : sixthQ d x = (x-s)^2 * ((d-x)*(x+s)^2*(x+d)) := by
    unfold sixthQ; rw [← hs2]; ring
  have hf : 0 ≤ (d-x)*(x+s)^2*(x+d) := by have := sub_nonneg.mpr hr; positivity
  unfold corrected
  rw [sub_nonneg, div_le_iff₀ hk, he]
  refine (mul_le_mul_of_nonneg_right hb hf).trans ?_
  rw [mul_comm K]
  apply mul_le_mul_of_nonneg_right _ hk.le
  unfold quartic
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem corrected_tail {d s K x ε : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (hsd : s ≤ d) (hs2 : s^2 = d - 1) (hK : (d+s)^2 ≤ K)
    (hε : 0 ≤ ε) (hεs : ε ≤ s) (hx : s - ε ≤ x) (hr : x ≤ d) :
    quartic d s d - 30 * d^3 * ε ≤ corrected d s K x := by
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hx0 : 0 ≤ x := by linarith
  have hdx := sub_nonneg.mpr hr
  have ha : 0 < d+2*s := by positivity
  let b := ((d+s)*(d+4*s)*x + s*(3*d^2+6*d*s+2*s^2))/(d+2*s)
  let c := (x-s)*(x+s)^2*(d+x)/K
  have he : corrected d s K x - quartic d s d =
      (x-s)*(d-x)*(x^2+b-c) := by
    unfold corrected
    rw [sub_right_comm, quartic_endpoints hd hs]
    unfold sixthQ c b
    rw [← hs2]; ring
  have hsq : (x+s)^2 ≤ K := le_trans (by gcongr) hK
  have hb : x*d ≤ b := by
    apply (le_div_iff₀ ha).mpr
    linarith only [show 0 ≤ (3*d*s+4*s^2)*x+s*(3*d^2+6*d*s+2*s^2) by positivity]
  by_cases h : s ≤ x
  · have hc : c ≤ x*(d+x) := by
      apply (div_le_iff₀ hk).mpr
      rw [mul_right_comm _ (d+x) K]
      have := sub_nonneg.mpr h
      gcongr
      linarith
    have hpos : 0 ≤ (x-s)*(d-x)*(x^2+b-c) :=
      mul_nonneg (mul_nonneg (by linarith) hdx) (by nlinarith)
    linarith only [he, hpos, show 0 ≤ 30*d^3*ε by positivity]
  have hb' : b ≤ 21*d^2 := by
    apply (div_le_iff₀ ha).mpr
    calc
      _ ≤ (d+d)*(d+4*d)*d + d*(3*d^2+6*d*d+2*d^2) := by gcongr
      _ = 21*d^2*d := by ring
      _ ≤ _ := by gcongr; linarith
  have hc' : -c ≤ 2*d^2 := by
    unfold c
    rw [← neg_div, ← neg_mul, ← neg_mul, neg_sub]
    apply (div_le_iff₀ hk).mpr
    calc
      _ ≤ d*K*(d+d) := by
        have : 0 ≤ s-x := by linarith
        gcongr; linarith
      _ = _ := by ring
  have hu : x^2+b-c ≤ 30*d^2 := by nlinarith [sq_nonneg d]
  have hm : (s-x)*(d-x)*(x^2+b-c) ≤ ε*d*(30*d^2) := by
    have hsx : 0 ≤ s-x := by linarith
    refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hsx hdx)).trans ?_
    gcongr <;> linarith
  linarith only [he, hm]

noncomputable def fourthSlack (d : ℝ) : ℝ :=
  2*d*(d-1)*Fintype.card V - (4*d-3)*(∑ i, adjacencyEigenvalue G i ^ 2) +
    ∑ i, adjacencyEigenvalue G i ^ 4

theorem fourthSlack_nonneg (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d) :
    0 ≤ fourthSlack G d := by
  have hd (v : V) : 0 ≤ 2*(d:ℝ)*(d-1) - (4*(d:ℝ)-3)*G.degree v +
      (2*(G.degree v : ℝ)^2-G.degree v) := by
    rcases (hdeg v).eq_or_lt with h|h
    · rw [h]; exact le_of_eq (by ring)
    have ht : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) - G.degree v by linarith)
      (show 0 ≤ (d:ℝ) - G.degree v - 1 by linarith)]
  have h := sum_nonneg (s := univ) fun v _ => hd v
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  have h4 := sum_degree_sq_le_eigenvalue_fourth G
  rw [sum_sub_distrib, ← mul_sum] at h4
  unfold fourthSlack
  rw [sum_eigenvalue_sq]
  linarith

def SixthCombined (d a b : ℝ) : Prop :=
  2*(d-1)*Fintype.card V ≤ (∑ i, sixthQ d (adjacencyEigenvalue G i)) +
    a * (d * Fintype.card V - ∑ i, adjacencyEigenvalue G i ^ 2) + b * fourthSlack G d

theorem quartic_mean {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hs2 : s^2 = d-1) :
    (∑ i, quartic d s (-adjacencyEigenvalue G i)) = quartic d s d / 2 * Fintype.card V -
      (d-1)*(d-2)*(d*Fintype.card V - ∑ i, adjacencyEigenvalue G i ^ 2) - fourthSlack G d +
      (2*s*(d+s)/(d+2*s)) * ∑ i, adjacencyEigenvalue G i ^ 3 := by
  let a := d+2*s
  let b := d^2+2*d*s+2*s^2
  have ha : 0 < a := by unfold a; positivity
  have hexp (x : ℝ) : a * quartic d s (-x) =
      a * (d^2+s^2) * x^2 - a * x^4 + 2*s*(d+s)*x^3 -
      (b*(2*d*s+s^2)-a*d*s^2)*x + b*s^2*d := by
    unfold a b
    rw [quartic_scaled _ _ _ ha.ne']
    ring
  have hf : a * quartic d s d / 2 = a * (2*d^2) +
      a*(d*(d-3))*d + b*s^2*d := by
    unfold a b
    rw [quartic_scaled _ _ _ ha.ne']
    linear_combination d * (d + 2*s) * d * hs2
  apply (mul_right_inj' ha.ne').mp
  rw [mul_sum]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_eigenvalue,
    mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul, fourthSlack]
  have hc : a * (2*s*(d+s)/(d+2*s)) = 2*s*(d+s) := by
    change a * (_ / a) = _
    field_simp
  linear_combination -(Fintype.card V : ℝ) * hf +
    a * (∑ i, adjacencyEigenvalue G i ^ 2) * hs2 - (∑ i, adjacencyEigenvalue G i ^ 3) * hc

variable [Nonempty V]

/-- The analytic implication in Theorem 1.3(b), with the combined inequality
from Theorem 4.3 kept as a separate premise. -/
theorem lower_gap_of_sixth_combined {d : ℕ} (hd : 4 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) {a b K s ε : ℝ} (hc : SixthCombined G d a b)
    (hs : 0 ≤ s) (hs2 : s^2 = (d:ℝ)-1) (hK : ((d:ℝ)+s)^2 ≤ K)
    (ha : a ≤ K*((d:ℝ)-1)*(d-2)) (hb : b ≤ K)
    (hε : 0 ≤ ε) (hεs : ε ≤ s)
    (htri : K*(2*s*(d+s)/(d+2*s))*(∑ i, adjacencyEigenvalue G i ^ 3) +
      15*K*(d:ℝ)^3*ε*Fintype.card V < 2*((d:ℝ)-1)*Fintype.card V) :
    -s + ε < (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  classical
  let D : ℝ := d
  let n : ℝ := Fintype.card V
  let g (i : V) := corrected D s K (-adjacencyEigenvalue G i)
  let F := quartic D s D - 30*D^3*ε
  have hd' : 4 ≤ D := by unfold D; exact_mod_cast hd
  have hd0 : 0 < D := by linarith
  have hsd : s ≤ D := by change s^2 = D-1 at hs2; nlinarith
  have hk : 0 < K := lt_of_lt_of_le (by change 0 < (D+s)^2; positivity) hK
  have hn : 0 < n := by unfold n; positivity
  have hx (i : V) : |-adjacencyEigenvalue G i| ≤ D := by
    rw [abs_neg]; exact abs_eigenvalue_le G hdeg i
  have hg (i : V) : 0 ≤ g i := corrected_nonneg hd0 hs hs2 hK (hx i)
  have hsum : (∑ i, g i) < F / 2 * n := by
    have hq (x : ℝ) : sixthQ D (-x) = sixthQ D x := by simp [sixthQ]
    unfold g corrected
    simp_rw [hq, sum_sub_distrib, ← Finset.sum_div, quartic_mean G hd0 hs hs2]
    apply (mul_lt_mul_iff_of_pos_left hk).mp
    have he : K*((∑ i, sixthQ D (adjacencyEigenvalue G i))/K) = ∑ i, sixthQ D (adjacencyEigenvalue G i) :=
      by field_simp
    have hdg := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (sum_eigenvalue_sq_le G hdeg))
    have hsl := mul_le_mul_of_nonneg_right hb (fourthSlack_nonneg G d hdeg)
    unfold SixthCombined at hc
    dsimp only [F, D, n] at *
    linarith only [htri, hc, hdg, hsl, he]
  have hF : 0 < F := by
    have hpos := (sum_nonneg (s := univ) fun i _ => hg i).trans_lt hsum
    exact pos_of_mul_pos_left (show 0 < F*n by linarith) hn.le
  apply lower_median_gt_of_tail_count
  let S := univ.filter fun i => adjacencyEigenvalue G i ≤ -s + ε
  have hle : (S.card : ℝ)*F ≤ ∑ i, g i := by
    calc
      _ = ∑ _i ∈ S, F := by simp
      _ ≤ ∑ i ∈ S, g i := by
        apply sum_le_sum
        intro i hi
        have hi' := (mem_filter.mp hi).2
        exact corrected_tail hd0 hs hsd hs2 hK hε hεs (by linarith) (abs_le.mp (hx i)).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i
  rw [Fintype.card_subtype]
  have hlt : 2*(S.card : ℝ) < n :=
    (mul_lt_mul_iff_of_pos_right hF).mp (by linarith)
  unfold n at hlt
  exact_mod_cast hlt

theorem d7_gaps_of_sixth_combined (hdeg : ∀ v, G.degree v ≤ 7)
    (hc : SixthCombined G 7 3108 (51/2)) :
    let M₃ := (∑ i, adjacencyEigenvalue G i ^ 3) / (Fintype.card V : ℝ)
    let l := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
    (M₃ ≤ 21/4472 + 37/8944 * Real.sqrt 6 → -Real.sqrt 6 + 1/214032 < l) ∧
    (M₃ < 29658/1000000 → -Real.sqrt 6 < l) := by
  intro M₃ l
  let s := Real.sqrt (6:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 6 := Real.sq_sqrt (by norm_num)
  have hs' : s^2 = ((7:ℕ):ℝ) - 1 := by norm_num; exact hs2
  have hK : (((7:ℕ):ℝ)+s)^2 ≤ 104 := by norm_num; nlinarith
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  let c := 104*(2*s*(7+s)/(7+2*s))
  let m := 21/4472 + 37/8944*s
  have hc0 : 0 < c := by have : 0 < s := by nlinarith
                         unfold c; positivity
  have hcm : c*m = 6 := by
    unfold c m
    field_simp
    ring_nf
    nlinarith [congrArg (fun x : ℝ => x*s) hs2]
  have hmt : (29658/1000000 : ℝ) < 2*m := by
    unfold m
    nlinarith
  have aux (ε : ℝ) := lower_gap_of_sixth_combined G (ε := ε) (by decide : 4 ≤ 7) hdeg hc hs hs' hK
    (by norm_num) (by norm_num)
  constructor
  · intro h
    have h' : c*M₃ ≤ 6 := (mul_le_mul_of_nonneg_left h hc0.le).trans_eq hcm
    unfold M₃ at h'
    rw [← mul_div_assoc, div_le_iff₀ hn] at h'
    apply aux (ε := 1/214032) (by norm_num) (by nlinarith)
    norm_num
    unfold c at h'
    linarith
  · intro h
    have h' : c*M₃ < 2*6 := by
      refine (mul_lt_mul_of_pos_left (h.trans hmt) hc0).trans_eq ?_
      linarith
    unfold M₃ at h'
    rw [← mul_div_assoc, div_lt_iff₀ hn] at h'
    rw [← add_zero (-Real.sqrt 6)]
    apply aux (ε := 0) le_rfl hs
    norm_num
    unfold c at h'
    linarith

theorem d11_gaps_of_sixth_combined (hdeg : ∀ v, G.degree v ≤ 11)
    (hc : SixthCombined G 11 22220 (341/2)) :
    let M₃ := (∑ i, adjacencyEigenvalue G i ^ 3) / (Fintype.card V : ℝ)
    let l := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
    (M₃ ≤ 55/27417 + 101/54834 * Real.sqrt 10 → -Real.sqrt 10 + 5/5917626 < l) ∧
    (M₃ < 15661/1000000 → -Real.sqrt 10 < l) := by
  intro M₃ l
  let s := Real.sqrt (10:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 10 := Real.sq_sqrt (by norm_num)
  have hs' : s^2 = ((11:ℕ):ℝ) - 1 := by norm_num; exact hs2
  have hK : (((11:ℕ):ℝ)+s)^2 ≤ 247 := by norm_num; nlinarith
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  let c := 247*(2*s*(11+s)/(11+2*s))
  let m := 55/27417 + 101/54834*s
  have hc0 : 0 < c := by have : 0 < s := by nlinarith
                         unfold c; positivity
  have hcm : c*m = 10 := by
    unfold c m
    field_simp
    ring_nf
    nlinarith [congrArg (fun x : ℝ => x*s) hs2]
  have hmt : (15661/1000000 : ℝ) < 2*m := by
    unfold m
    nlinarith
  have aux (ε : ℝ) := lower_gap_of_sixth_combined G (ε := ε) (by decide : 4 ≤ 11) hdeg hc hs hs' hK
    (by norm_num) (by norm_num)
  constructor
  · intro h
    have h' : c*M₃ ≤ 10 := (mul_le_mul_of_nonneg_left h hc0.le).trans_eq hcm
    unfold M₃ at h'
    rw [← mul_div_assoc, div_le_iff₀ hn] at h'
    apply aux (ε := 5/5917626) (by norm_num) (by nlinarith)
    norm_num
    unfold c at h'
    linarith
  · intro h
    have h' : c*M₃ < 2*10 := by
      refine (mul_lt_mul_of_pos_left (h.trans hmt) hc0).trans_eq ?_
      linarith
    unfold M₃ at h'
    rw [← mul_div_assoc, div_lt_iff₀ hn] at h'
    rw [← add_zero (-Real.sqrt 10)]
    apply aux (ε := 0) le_rfl hs
    norm_num
    unfold c at h'
    linarith

end FormalChemResearch.MoharMedians
