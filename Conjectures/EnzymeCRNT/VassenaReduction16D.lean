import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Conjectures.EnzymeCRNT.VassenaBoundary15D
import Conjectures.EnzymeCRNT.VassenaGPlus16D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaReduction16D

/-! # Hybrid reduction along the Vassena `v6` homotopy

The two-branch coefficients give a frequency restriction for imaginary roots.
Hurwitz stability at the boundary then propagates along the path under the
upper-root inequality.
-/

open VassenaBoundary15D VassenaGPlus16D
open VassenaGPlus16D.BoundaryCalculations
open scoped BigOperators Polynomial Topology

attribute [local irreducible] charPolyComplex gPlusComplex Matrix.det

namespace BranchCoefficients

open Lean in
run_cmd
  let boundary := `Conjectures.EnzymeCRNT.VassenaBoundary15D
  let here ← getCurrNamespace
  for name in [`Branch.a, `Branch.e, `Branch.u₂, `Branch.u, `Branch.coupling, `Branch.flow] do
    let original := mkPrivateNameCore boundary (boundary ++ name)
    modifyEnv fun env => addAlias env (here ++ name) original

end BranchCoefficients

open BranchCoefficients

abbrev Params := VassenaParams

private def leftBranch (p : Params) : Branch :=
  Branch.mk p.a p.e1 p.u2 p.u3 p.e4 (p.v5 + p.v6)

private def rightBranch (p : Params) : Branch :=
  Branch.mk p.c p.f7 p.x8 p.x9 p.f10 (p.y11 + p.y12)

private def H₂ (b : Branch) : ℝ := (Branch.l b) + (Branch.flow b) + (Branch.coupling b)
private def H₁ (b : Branch) : ℝ :=
  (Branch.a b) * (Branch.u b) + (Branch.flow b) * (Branch.l b) + (Branch.coupling b) * ((Branch.a b) + (Branch.u₂ b) + (Branch.u b))
private def H₀ (b : Branch) : ℝ := ((Branch.flow b) + (Branch.coupling b)) * ((Branch.a b) * (Branch.u b))
private def K₀ (b : Branch) : ℝ := Branch.a b * Branch.u b + Branch.e b * Branch.u b
private def T₀ (b : Branch) : ℝ := (Branch.flow b) * (Branch.l b) + (Branch.coupling b) * ((Branch.u₂ b) + (Branch.u b))

/-- The coefficient of degree five, shared by both polynomials. -/
def c1 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₂ l + H₂ r + p.b4 + p.b10

def c2 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₁ l + H₂ l * H₂ r + H₁ r +
    p.b4 * ((Branch.l l) + H₂ r) + p.b10 * ((Branch.l r) + H₂ l) + p.b4 * p.v6 + p.b10 * p.y12

def c3 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₀ l + H₁ l * H₂ r + H₂ l * H₁ r + H₀ r +
    p.b4 * (K₀ l + (Branch.l l) * H₂ r + H₁ r) +
    p.b10 * (K₀ r + (Branch.l r) * H₂ l + H₁ l) +
    p.b4 * p.v6 * ((Branch.l l) + H₂ r) + p.b10 * p.y12 * ((Branch.l r) + H₂ l)

def c4 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₀ l * H₂ r + H₁ l * H₁ r + H₂ l * H₀ r +
    p.b4 * (K₀ l * H₂ r + (Branch.l l) * H₁ r + H₀ r) +
    p.b10 * (K₀ r * H₂ l + (Branch.l r) * H₁ l + H₀ l) +
    p.b4 * p.v6 * ((Branch.a l) * (Branch.u l) + (Branch.l l) * H₂ r + T₀ r) +
    p.b10 * p.y12 * ((Branch.a r) * (Branch.u r) + (Branch.l r) * H₂ l + T₀ l)

def P5 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₀ l * H₁ r + H₁ l * H₀ r +
    p.b4 * (K₀ l * H₁ r + (Branch.l l) * H₀ r) + p.b10 * (K₀ r * H₁ l + (Branch.l r) * H₀ l) +
    p.b4 * p.v6 * ((Branch.a l) * (Branch.u l) * H₂ r + (Branch.l l) * T₀ r) +
    p.b10 * p.y12 * ((Branch.a r) * (Branch.u r) * H₂ l + (Branch.l r) * T₀ l)

def P6 (p : Params) : ℝ :=
  let l := leftBranch p
  let r := rightBranch p
  H₀ l * H₀ r + p.b4 * K₀ l * H₀ r + p.b10 * H₀ l * K₀ r +
    p.b4 * p.v6 * ((Branch.a l) * (Branch.u l) * T₀ r) + p.b10 * p.y12 * ((Branch.a r) * (Branch.u r) * T₀ l)

def c5 (p : Params) : ℝ := P5 p - N5 p
def c6 (p : Params) : ℝ := P6 p - N6 p

def Δ2 (p : Params) : ℝ := c1 p * c2 p - c3 p

def R (p : Params) (u : ℝ) : ℝ := P6 p - c4 p * u + c2 p * u ^ 2 - u ^ 3
def Q (p : Params) (u : ℝ) : ℝ := c1 p * u ^ 2 - c3 p * u + P5 p

private theorem branch_h (b : Branch) (s : ℂ) :
    Branch.h b s = s ^ 3 + ↑(H₂ b) * s ^ 2 + ↑(H₁ b) * s + ↑(H₀ b) := by
  simp only [Branch.h, Branch.p, H₂, H₁, H₀, Branch.l]
  push_cast
  ring

private theorem branch_k (b : Branch) (s : ℂ) :
    Branch.k b s = s ^ 2 + ↑(Branch.l b) * s + ↑(K₀ b) := by
  simp only [Branch.k, Branch.p, K₀]
  push_cast
  ring

private theorem branch_t (b : Branch) (s : ℂ) :
    Branch.t b s = s ^ 2 + ↑(H₂ b) * s + ↑(T₀ b) := by
  simp only [Branch.t, H₂, T₀]
  push_cast
  ring

private theorem gPlus_eq_coefficients (p : Params) (s : ℂ) :
    gPlusComplex p s =
      s ^ 6 + ↑(c1 p) * s ^ 5 + ↑(c2 p) * s ^ 4 + ↑(c3 p) * s ^ 3 +
        ↑(c4 p) * s ^ 2 + ↑(P5 p) * s + ↑(P6 p) := by
  rw [gPlusComplex_eq_branch]
  let l := leftBranch p
  let r := rightBranch p
  change Branch.h l s * Branch.h r s + p.b4 * Branch.k l s * Branch.h r s +
    p.b10 * Branch.h l s * Branch.k r s + p.b4 * p.v6 * Branch.p l s * Branch.t r s +
    p.b10 * p.y12 * Branch.t l s * Branch.p r s = _
  simp only [branch_h, branch_k, branch_t, Branch.p, c1, c2, c3, c4, P5, P6, l, r]
  push_cast
  ring

private theorem charPoly_eq_coefficients (p : Params) (s : ℂ) :
    charPolyComplex p s =
      s ^ 6 + ↑(c1 p) * s ^ 5 + ↑(c2 p) * s ^ 4 + ↑(c3 p) * s ^ 3 +
        ↑(c4 p) * s ^ 2 + ↑(c5 p) * s + ↑(c6 p) := by
  have h := gPlus_eq_coefficients p s
  rw [gPlusComplex] at h
  simp only [c5, c6]
  push_cast
  linear_combination h

theorem charPolyComplex_imaginary (p : Params) (ω : ℝ) :
    charPolyComplex p (Complex.I * ω) =
      ((c6 p - c4 p * ω ^ 2 + c2 p * ω ^ 4 - ω ^ 6 : ℝ) : ℂ) +
        Complex.I * ω * ((c5 p - c3 p * ω ^ 2 + c1 p * ω ^ 4 : ℝ) : ℂ) := by
  rw [charPoly_eq_coefficients]
  push_cast
  simp only [mul_pow, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
    show Complex.I ^ 5 = Complex.I by rw [show (5 : ℕ) = 4 + 1 by decide, pow_add,
      Complex.I_pow_four, pow_one, one_mul],
    show Complex.I ^ 6 = -1 by rw [show (6 : ℕ) = 4 + 2 by decide, pow_add,
      Complex.I_pow_four, Complex.I_sq, one_mul]]
  ring

theorem gPlusComplex_imaginary (p : Params) (ω : ℝ) :
    gPlusComplex p (Complex.I * ω) = (R p (ω ^ 2) : ℂ) +
      Complex.I * ω * (Q p (ω ^ 2) : ℂ) := by
  rw [gPlusComplex, charPolyComplex_imaginary]
  simp only [R, Q, c5, c6]
  push_cast
  ring

private theorem c1_pos {p : Params} (hp : AllPositive p) : 0 < c1 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold c1 H₂ Branch.l leftBranch rightBranch
  positivity

private theorem c3_pos {p : Params} (hp : AllPositive p) : 0 < c3 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold c3 H₂ H₁ H₀ K₀ Branch.l leftBranch rightBranch
  positivity

private theorem P5_pos {p : Params} (hp : AllPositive p) : 0 < P5 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold P5 H₂ H₁ H₀ K₀ T₀ Branch.l leftBranch rightBranch
  positivity

private theorem P6_pos {p : Params} (hp : AllPositive p) : 0 < P6 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold P6 H₀ K₀ T₀ Branch.l leftBranch rightBranch
  positivity

private theorem N5_pos {p : Params} (hp : AllPositive p) : 0 < N5 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold N5
  positivity

private theorem N6_pos {p : Params} (hp : AllPositive p) : 0 < N6 p := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  unfold N6
  positivity

private theorem branch_constant_bounds (b : Branch) (hb : Branch.Positive b) :
    0 < H₀ b ∧ 0 < H₁ b ∧ H₀ b < Branch.l b * H₁ b ∧
    0 < K₀ b ∧ K₀ b < Branch.l b ^ 2 ∧
    0 < Branch.a b * Branch.u b ∧ Branch.a b * Branch.u b < Branch.l b ^ 2 ∧
    0 < T₀ b ∧ 0 < H₂ b ∧ T₀ b < Branch.l b * H₂ b := by
  rcases hb with ⟨ha, he, hu₂, hu, hc, hf⟩
  change 0 < Branch.a b at ha
  change 0 < Branch.e b at he
  change 0 < Branch.u₂ b at hu₂
  change 0 < Branch.u b at hu
  change 0 < Branch.coupling b at hc
  change 0 < Branch.flow b at hf
  have hl : 0 < Branch.l b := by unfold Branch.l; positivity
  have hK : K₀ b < Branch.l b ^ 2 := by
    calc
      K₀ b = (Branch.a b + Branch.e b) * Branch.u b := by unfold K₀; ring
      _ < Branch.l b * Branch.l b := by
        apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos <;> (try simp only [Branch.l]) <;> linarith
      _ = _ := by ring
  have hA : Branch.a b * Branch.u b < Branch.l b ^ 2 := by
    apply lt_trans _ hK
    unfold K₀
    linarith [mul_pos he hu]
  have hH : H₀ b < Branch.l b * H₁ b := by
    have hAu : Branch.a b * Branch.u b <
        Branch.l b * (Branch.a b + Branch.u₂ b + Branch.u b) := by
      apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos <;> (try simp only [Branch.l]) <;> linarith
    unfold H₀ H₁
    nlinarith [mul_pos hf (sub_pos.mpr hA), mul_pos hc (sub_pos.mpr hAu),
      mul_pos hl (mul_pos ha hu)]
  have hT : T₀ b < Branch.l b * H₂ b := by
    have hid : Branch.l b * H₂ b - T₀ b =
        Branch.l b ^ 2 + Branch.coupling b * (Branch.a b + Branch.e b) := by
      unfold H₂ T₀ Branch.l
      ring
    rw [← sub_pos, hid]
    positivity
  refine ⟨?_, ?_, hH, ?_, hK, by positivity, hA, ?_, ?_, hT⟩ <;>
    simp only [H₀, H₁, K₀, T₀, H₂] <;> positivity

private theorem ratio_product {L M b d e a₀ a₁ b₀ b₁ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (ha : a₀ < L * a₁) (hb' : b₀ < M * b₁) :
    a₀ * b₀ * (b + d) < (a₀ * b₁ + a₁ * b₀) * (L * b + M * d + e) := by
  have h₁ : a₀ * b₀ < (a₀ * b₁ + a₁ * b₀) * L := by
    nlinarith [mul_pos (sub_pos.mpr ha) hb₀, mul_pos (mul_pos ha₀ hb₁) hL]
  have h₂ : a₀ * b₀ < (a₀ * b₁ + a₁ * b₀) * M := by
    nlinarith [mul_pos (sub_pos.mpr hb') ha₀, mul_pos (mul_pos ha₁ hb₀) hM]
  nlinarith [mul_pos (sub_pos.mpr h₁) hb, mul_pos (sub_pos.mpr h₂) hd,
    mul_pos (show 0 < a₀ * b₁ + a₁ * b₀ by positivity) he]

theorem p5_mul_n6_gt_p6_mul_n5 (p : Params) (hp : AllPositive p) :
    P6 p * N5 p < P5 p * N6 p := by
  let l := leftBranch p
  let r := rightBranch p
  have hl : Branch.Positive l :=
    Branch.Positive.mk hp.a hp.e1 hp.u2 hp.u3 hp.e4 (add_pos hp.v5 hp.v6)
  have hr : Branch.Positive r :=
    Branch.Positive.mk hp.c hp.f7 hp.x8 hp.x9 hp.f10 (add_pos hp.y11 hp.y12)
  have hL : 0 < Branch.l l := by
    change 0 < p.a + p.e1 + p.u2 + p.u3
    exact add_pos (add_pos (add_pos hp.a hp.e1) hp.u2) hp.u3
  have hM : 0 < Branch.l r := by
    change 0 < p.c + p.f7 + p.x8 + p.x9
    exact add_pos (add_pos (add_pos hp.c hp.f7) hp.x8) hp.x9
  obtain ⟨hlH₀, hlH₁, hlH, hlK₀, hlK, hlA, hlA', hlT₀, hlH₂, hlT⟩ :=
    branch_constant_bounds l hl
  obtain ⟨hrH₀, hrH₁, hrH, hrK₀, hrK, hrA, hrA', hrT₀, hrH₂, hrT⟩ :=
    branch_constant_bounds r hr
  have bound {a₀ a₁ b₀ b₁ : ℝ} :=
    @ratio_product _ _ _ _ _ a₀ a₁ b₀ b₁ hL hM (mul_pos (mul_pos hp.b4 hp.c) hp.f10)
      (mul_pos (mul_pos hp.a hp.b10) hp.e4) (mul_pos (mul_pos (mul_pos hp.a hp.c) hp.e4) hp.f10)
  rw [pow_two] at hlK hrK hlA' hrA'
  have h₁ := bound hlH₀ hlH₁ hrH₀ hrH₁ hlH hrH
  have h₂ := mul_lt_mul_of_pos_left (bound hlK₀ hL hrH₀ hrH₁ hlK hrH) hp.b4
  have h₃ := mul_lt_mul_of_pos_left (bound hlH₀ hlH₁ hrK₀ hM hlH hrK) hp.b10
  have h₄ := mul_lt_mul_of_pos_left (bound hlA hL hrT₀ hrH₂ hlA' hrT)
    (mul_pos hp.b4 hp.v6)
  have h₅ := mul_lt_mul_of_pos_left (bound hlT₀ hlH₂ hrA hM hlT hrA')
    (mul_pos hp.b10 hp.y12)
  have total := mul_lt_mul_of_pos_left
    (add_lt_add (add_lt_add (add_lt_add (add_lt_add h₁ h₂) h₃) h₄) h₅) (mul_pos hp.v6 hp.y12)
  have hN : N6 p = p.v6 * p.y12 *
      (Branch.l l * (p.b4 * p.c * p.f10) + Branch.l r * (p.a * p.b10 * p.e4) +
      p.a * p.c * p.e4 * p.f10) := by
    simp only [N6, l, r, leftBranch, rightBranch, Branch.l]
    ring
  rw [hN]
  simp only [N5, P5, P6, show leftBranch p = l from rfl, show rightBranch p = r from rfl]
  linear_combination total

open Polynomial Filter Set

private noncomputable def sextic (a b c d e f : ℝ) : ℂ[X] :=
  X ^ 6 + C (a : ℂ) * X ^ 5 + C (b : ℂ) * X ^ 4 + C (c : ℂ) * X ^ 3 +
    C (d : ℂ) * X ^ 2 + C (e : ℂ) * X + C (f : ℂ)

private theorem sextic_monic (a b c d e f : ℝ) : (sextic a b c d e f).Monic := by
  unfold sextic
  monicity!

private theorem sextic_degree (a b c d e f : ℝ) : (sextic a b c d e f).natDegree = 6 := by
  unfold sextic
  compute_degree!

private theorem sextic_map_star (a b c d e f : ℝ) :
    (sextic a b c d e f).map (starRingEnd ℂ) = sextic a b c d e f := by
  simp [sextic]

private noncomputable def gPlusPoly (p : Params) : ℂ[X] :=
  sextic (c1 p) (c2 p) (c3 p) (c4 p) (P5 p) (P6 p)

private theorem eval_gPlusPoly (p : Params) (z : ℂ) :
    (gPlusPoly p).eval z = gPlusComplex p z := by
  rw [gPlus_eq_coefficients]
  simp [gPlusPoly, sextic]

private theorem root_enumeration {f : ℂ[X]} (hf : f.Monic) (hd : f.natDegree = 6) :
    ∃ r : Fin 6 → ℂ, (↑(List.ofFn r) : Multiset ℂ) = f.roots ∧
      ∀ z : ℂ, f.eval z = ∏ i, (z - r i) := by
  let roots := f.roots.toList
  have hlen : roots.length = 6 := by
    simp [roots, ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hd]
  let r (i : Fin 6) := roots.get (Fin.cast hlen.symm i)
  have hlist : List.ofFn r = roots := by
    exact (List.ofFn_congr hlen roots.get).symm.trans (List.ofFn_get roots)
  refine ⟨r, by rw [hlist]; exact Multiset.coe_toList _, fun z => ?_⟩
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf, ← Multiset.coe_toList f.roots]
  change ((roots.map (z - ·)).prod : ℂ) = _
  rw [← hlist, List.map_ofFn, List.prod_ofFn]
  rfl

open Complex in
private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

private noncomputable def rootAngle (r : ℂ) (ω : ℝ) : ℝ :=
  Real.arctan ((ω - r.im) / (-r.re))

private theorem continuous_rootAngle (r : ℂ) : Continuous (rootAngle r) := by
  unfold rootAngle
  exact Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)

private theorem rootAngle_atTop {r : ℂ} (hr : r.re < 0) :
    Tendsto (rootAngle r) atTop (𝓝 (Real.pi / 2)) := by
  apply (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
  simpa only [sub_eq_add_neg, div_eq_mul_inv, id_eq] using
    (tendsto_atTop_add_const_right atTop (-r.im) tendsto_id).atTop_mul_const
      (inv_pos.mpr (neg_pos.mpr hr))

private theorem rootAngle_zero_sum (f : ℂ[X]) (hf : f.map (starRingEnd ℂ) = f)
    (r : Fin 6 → ℂ) (hr : (↑(List.ofFn r) : Multiset ℂ) = f.roots) :
    ∑ i, rootAngle (r i) 0 = 0 := by
  have hsym : f.roots.map (starRingEnd ℂ) = f.roots := by
    rw [← (IsAlgClosed.splits f).roots_map_of_injective (star_injective : Function.Injective
      (starRingEnd ℂ)), hf]
  have h := congrArg (fun m : Multiset ℂ => (m.map (fun z => rootAngle z 0)).sum) hsym
  rw [Multiset.map_map] at h
  have hneg : (fun z : ℂ => rootAngle ((starRingEnd ℂ) z) 0) =
      fun z => -(rootAngle z 0) := by
    funext z
    simp [rootAngle,  Complex.conj_im, Complex.conj_re,
      ← Real.arctan_neg, neg_div]
  change (f.roots.map (fun z => rootAngle ((starRingEnd ℂ) z) 0)).sum =
    (f.roots.map (fun z => rootAngle z 0)).sum at h
  rw [hneg, ← hr] at h
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Finset.sum_neg_distrib] at h
  linarith

private theorem gPlus_phase (p : Params) (hp : AllPositive p) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ θ 0 = 0 ∧
      Tendsto θ atTop (𝓝 (3 * Real.pi)) ∧
      ∀ ω : ℝ, ∃ ρ : ℝ, 0 < ρ ∧
        gPlusComplex p (Complex.I * ω) = ρ * Complex.exp (↑(θ ω) * Complex.I) := by
  obtain ⟨r, hr, heval⟩ := root_enumeration (f := gPlusPoly p)
    (sextic_monic ..) (sextic_degree ..)
  have hstable (i : Fin 6) : (r i).re < 0 := by
    apply vassena_gPlus_hurwitz_stable p hp
    rw [← eval_gPlusPoly, heval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  let θ (ω : ℝ) := ∑ i, rootAngle (r i) ω
  refine ⟨θ, continuous_finsetSum _ (fun i _ => continuous_rootAngle (r i)), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact Real.arctan_strictMono ((div_lt_div_iff_of_pos_right (neg_pos.mpr (hstable i))).mpr
      (sub_lt_sub_right hxy _))
  · exact rootAngle_zero_sum (gPlusPoly p) (sextic_map_star ..) r hr
  · have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 6))
      (fun i _ => rootAngle_atTop (hstable i))
    convert ht using 2
    simp
    ring
  · intro ω
    let z (i : Fin 6) : ℂ := Complex.I * ω - r i
    have hzr (i : Fin 6) : 0 < (z i).re := by
      simpa [z, Complex.sub_re, Complex.mul_re] using neg_pos.mpr (hstable i)
    have ha (i : Fin 6) : (z i).arg = rootAngle (r i) ω := by
      rw [arg_eq_arctan_of_re_pos (hzr i)]
      simp [rootAngle, z, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im]
    refine ⟨∏ i, ‖z i‖, Finset.prod_pos (fun i _ => norm_pos_iff.mpr ?_), ?_⟩
    · intro hz
      exact (hzr i).ne' (by simp [hz])
    · rw [← eval_gPlusPoly, heval, Complex.ofReal_prod]
      change ∏ i, z i = _
      simp only [θ, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← ha, Complex.norm_mul_exp_arg_mul_I]

private theorem phase_crossing {θ : ℝ → ℝ} (hc : Continuous θ) (hm : StrictMono θ)
    (h₀ : θ 0 = 0) (ht : Tendsto θ atTop (𝓝 (3 * Real.pi)))
    {y : ℝ} (hy : 0 < y) (hy' : y < 3 * Real.pi) : ∃ x : ℝ, 0 < x ∧ θ x = y := by
  obtain ⟨b, hb⟩ := (ht.eventually (Ioi_mem_nhds hy')).exists
  have hb' : y < θ b := hb
  have hb₀ : 0 < b := hm.lt_iff_lt.mp (by rw [h₀]; exact hy.trans hb')
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hb₀.le hc.continuousOn
    (show y ∈ Icc (θ 0) (θ b) by rw [h₀]; exact ⟨hy.le, hb'.le⟩)
  exact ⟨x, hm.lt_iff_lt.mp (by rwa [h₀, hx]), hx⟩

private theorem gPlus_parts (p : Params) (ω : ℝ) :
    (gPlusComplex p (Complex.I * ω)).re = R p (ω ^ 2) ∧
    (gPlusComplex p (Complex.I * ω)).im = ω * Q p (ω ^ 2) := by
  rw [gPlusComplex_imaginary]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private theorem interlacing_crossings (p : Params) (hp : AllPositive p) :
    ∃ r₁ a r₂ b r₃ : ℝ,
      0 < r₁ ∧ r₁ < a ∧ a < r₂ ∧ r₂ < b ∧ b < r₃ ∧
      Q p a = 0 ∧ Q p b = 0 ∧ R p a < 0 ∧ 0 < R p b ∧
      R p r₁ = 0 ∧ R p r₂ = 0 ∧ R p r₃ = 0 := by
  obtain ⟨θ, hc, hm, h₀, ht, hpolar⟩ := gPlus_phase p hp
  have hπ := Real.pi_pos
  obtain ⟨w₁, hp₁, h₁⟩ := phase_crossing hc hm h₀ ht (y := Real.pi / 2) (by linarith) (by linarith)
  obtain ⟨w₂, hp₂, h₂⟩ := phase_crossing hc hm h₀ ht (y := Real.pi) (by linarith) (by linarith)
  obtain ⟨w₃, hp₃, h₃⟩ := phase_crossing hc hm h₀ ht (y := Real.pi + Real.pi / 2)
    (by linarith) (by linarith)
  obtain ⟨w₄, hp₄, h₄⟩ := phase_crossing hc hm h₀ ht (y := 2 * Real.pi) (by linarith) (by linarith)
  obtain ⟨w₅, hp₅, h₅⟩ := phase_crossing hc hm h₀ ht (y := 2 * Real.pi + Real.pi / 2)
    (by linarith) (by linarith)
  have expHalf : Complex.exp (↑(Real.pi / 2) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have expTwice : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  obtain ⟨ρ₁, _, hρ₁⟩ := hpolar w₁
  obtain ⟨ρ₂, hρ₂pos, hρ₂⟩ := hpolar w₂
  obtain ⟨ρ₃, _, hρ₃⟩ := hpolar w₃
  obtain ⟨ρ₄, hρ₄pos, hρ₄⟩ := hpolar w₄
  obtain ⟨ρ₅, _, hρ₅⟩ := hpolar w₅
  rw [h₁, expHalf] at hρ₁
  rw [h₂, Complex.exp_pi_mul_I] at hρ₂
  rw [h₃, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, expHalf] at hρ₃
  rw [h₄, expTwice] at hρ₄
  rw [h₅, Complex.ofReal_add, add_mul, Complex.exp_add, expTwice, expHalf] at hρ₅
  have hR₁ := (gPlus_parts p w₁).1
  have hR₂ := (gPlus_parts p w₂).1
  have hR₃ := (gPlus_parts p w₃).1
  have hR₄ := (gPlus_parts p w₄).1
  have hR₅ := (gPlus_parts p w₅).1
  have hQ₂ := (gPlus_parts p w₂).2
  have hQ₄ := (gPlus_parts p w₄).2
  rw [hρ₁] at hR₁
  rw [hρ₂] at hR₂ hQ₂
  rw [hρ₃] at hR₃
  rw [hρ₄] at hR₄ hQ₄
  rw [hρ₅] at hR₅
  simp [Complex.mul_re] at hR₁ hR₂ hR₃ hR₄ hR₅ hQ₂ hQ₄
  have sq_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : θ x < θ y) : x ^ 2 < y ^ 2 := by
    have hh := hm.lt_iff_lt.mp hxy
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < y + x by linarith)]
  refine ⟨w₁ ^ 2, w₂ ^ 2, w₃ ^ 2, w₄ ^ 2, w₅ ^ 2, by positivity,
    sq_lt hp₁.le (by rw [h₁, h₂]; linarith), sq_lt hp₂.le (by rw [h₂, h₃]; linarith),
    sq_lt hp₃.le (by rw [h₃, h₄]; linarith), sq_lt hp₄.le (by rw [h₄, h₅]; linarith), ?_, ?_,
    by linarith, by linarith, hR₁.symm, hR₃.symm, hR₅.symm⟩
  · exact hQ₂.resolve_left hp₂.ne'
  · exact hQ₄.resolve_left hp₄.ne'

def discriminant (p : Params) : ℝ := c3 p ^ 2 - 4 * c1 p * P5 p

noncomputable def uMinus (p : Params) : ℝ :=
  (c3 p - Real.sqrt (discriminant p)) / (2 * c1 p)

noncomputable def uPlus (p : Params) : ℝ :=
  (c3 p + Real.sqrt (discriminant p)) / (2 * c1 p)

private theorem quadratic_root_pair (p : Params) (hp : AllPositive p)
    {a b : ℝ} (hlt : a < b) (ha : Q p a = 0) (hb : Q p b = 0) :
    0 < discriminant p ∧ uMinus p = a ∧ uPlus p = b ∧
      ∀ u : ℝ, Q p u = c1 p * (u - a) * (u - b) := by
  have hc := c1_pos hp
  have hsum : c1 p * (a + b) = c3 p := by
    have he : (b - a) * (c1 p * (a + b) - c3 p) = 0 := by
      unfold Q at ha hb
      linear_combination hb - ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hlt.ne'))
  have hprod : P5 p = c1 p * a * b := by
    unfold Q at ha
    linear_combination ha - a * hsum
  have hdisc : discriminant p = (c1 p * (b - a)) ^ 2 := by
    unfold discriminant
    rw [← hsum, hprod]
    ring
  have hwidth : 0 < c1 p * (b - a) := mul_pos hc (sub_pos.mpr hlt)
  have hsqrt : Real.sqrt (discriminant p) = c1 p * (b - a) := by rw [hdisc, Real.sqrt_sq hwidth.le]
  refine ⟨hdisc ▸ sq_pos_of_pos hwidth, ?_, ?_, ?_⟩
  · unfold uMinus
    rw [hsqrt, div_eq_iff (by positivity : 2 * c1 p ≠ 0), ← hsum]
    ring
  · unfold uPlus
    rw [hsqrt, div_eq_iff (by positivity : 2 * c1 p ≠ 0), ← hsum]
    ring
  · intro u
    unfold Q
    rw [← hsum, hprod]
    ring

theorem gPlus_interlacing_roots (p : Params) (hp : AllPositive p) :
    0 < discriminant p ∧ 0 < uMinus p ∧ uMinus p < uPlus p ∧
      Q p (uMinus p) = 0 ∧ Q p (uPlus p) = 0 ∧
      R p (uMinus p) < 0 ∧ 0 < R p (uPlus p) ∧
      ∃ r₁ r₂ r₃ : ℝ, 0 < r₁ ∧ r₁ < uMinus p ∧ uMinus p < r₂ ∧
        r₂ < uPlus p ∧ uPlus p < r₃ ∧ R p r₁ = 0 ∧ R p r₂ = 0 ∧ R p r₃ = 0 := by
  obtain ⟨r₁, a, r₂, b, r₃, hr₁, h₁a, ha₂, h₂b, hb₃, ha, hb, hra, hrb, h₁, h₂, h₃⟩ :=
    interlacing_crossings p hp
  obtain ⟨hd, hua, hub, _⟩ := quadratic_root_pair p hp (ha₂.trans h₂b) ha hb
  rw [hua, hub]
  exact ⟨hd, hr₁.trans h₁a, ha₂.trans h₂b, ha, hb, hra, hrb,
    r₁, r₂, r₃, hr₁, h₁a, ha₂, h₂b, hb₃, h₁, h₂, h₃⟩

private theorem R_factorization (p : Params) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : R p a = 0) (hb : R p b = 0) (hc : R p c = 0) :
    ∀ u : ℝ, R p u = (u - a) * (u - b) * (c - u) := by
  have hpair {x y : ℝ} (hne : x ≠ y) (hx : R p x = 0) (hy : R p y = 0) :
      c4 p = c2 p * (x + y) - (x ^ 2 + x * y + y ^ 2) := by
    have h : (x - y) * (c4 p - (c2 p * (x + y) - (x ^ 2 + x * y + y ^ 2))) = 0 := by
      unfold R at hx hy
      linear_combination hy - hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  have h₁ := hpair hab.ne ha hb
  have h₂ := hpair hbc.ne hb hc
  have hsum : c2 p = a + b + c := by
    have h : (c - a) * (c2 p - (a + b + c)) = 0 := by
      linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne'))
  have hfour : c4 p = a * b + a * c + b * c := by
    rw [hsum] at h₁
    linear_combination h₁
  have hsix : P6 p = a * b * c := by
    rw [R, hsum, hfour] at ha
    linear_combination ha
  intro u
  unfold R
  rw [hsum, hfour, hsix]
  ring

private theorem root_parts (p : Params) {ω : ℝ} (hω : ω ≠ 0)
    (h : charPolyComplex p (Complex.I * ω) = 0) :
    R p (ω ^ 2) = N6 p ∧ Q p (ω ^ 2) = N5 p := by
  have hplus : gPlusComplex p (Complex.I * ω) =
      (N6 p : ℂ) + Complex.I * ω * (N5 p : ℂ) := by
    rw [gPlusComplex, h]
    ring
  obtain ⟨hr, hi⟩ := gPlus_parts p ω
  rw [hplus] at hr hi
  simp [Complex.mul_re] at hr hi
  exact ⟨hr.symm, (hi.resolve_right hω).symm⟩

private theorem ratio_factor_lt {u x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hxy : x < y) :
    (x - u) / x < (y - u) / y := by
  rw [div_lt_div_iff₀ hx (hx.trans hxy)]
  nlinarith [mul_pos hu (sub_pos.mpr hxy)]

private theorem no_low_frequency (p : Params) (hp : AllPositive p)
    {r₁ a r₂ b r₃ u : ℝ} (hr₁ : 0 < r₁) (h₁a : r₁ < a) (ha₂ : a < r₂)
    (h₂b : r₂ < b) (hb₃ : b < r₃) (hu : 0 < u) (hua : u < a)
    (hR : ∀ x, R p x = (x - r₁) * (x - r₂) * (r₃ - x))
    (hQ : ∀ x, Q p x = c1 p * (x - a) * (x - b))
    (hRu : R p u = N6 p) (hQu : Q p u = N5 p) : False := by
  have hr₂ := hr₁.trans (h₁a.trans ha₂)
  have hr₃ := hr₂.trans (h₂b.trans hb₃)
  have ha := hr₁.trans h₁a
  have hb := hr₂.trans h₂b
  have hur₁ : u < r₁ := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hua.trans ha₂).le))
      (sub_nonneg.mpr (hua.trans (ha₂.trans (h₂b.trans hb₃))).le)
    rw [← hR, hRu] at hneg
    exact (N6_pos hp).not_ge hneg
  have hR₀ : P6 p = r₁ * r₂ * r₃ := by simpa [R] using hR 0
  have hQ₀ : P5 p = c1 p * a * b := by simpa [Q, mul_neg, neg_mul] using hQ 0
  have hRnorm : R p u / P6 p =
      (r₁ - u) / r₁ * ((r₂ - u) / r₂) * ((r₃ - u) / r₃) := by
    rw [hR, hR₀]
    ring
  have hQnorm : Q p u / P5 p = (a - u) / a * ((b - u) / b) := by
    rw [hQ, hQ₀]
    field_simp [ha.ne', hb.ne', (c1_pos hp).ne']
    ring
  have h12 : (r₁ - u) / r₁ * ((r₂ - u) / r₂) < (a - u) / a * ((b - u) / b) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ratio_factor_lt hu hr₁ h₁a)
      (ratio_factor_lt hu hr₂ h₂b).le
      (div_nonneg (sub_nonneg.mpr hur₁.le) hr₁.le)
      (div_pos (sub_pos.mpr (hua.trans (ha₂.trans h₂b))) hb)
  have h3 : (r₃ - u) / r₃ ≤ 1 := (div_le_one hr₃).mpr (by linarith)
  have hnorm : R p u / P6 p < Q p u / P5 p := by
    rw [hRnorm, hQnorm]
    calc
      _ ≤ ((r₁ - u) / r₁ * ((r₂ - u) / r₂)) * 1 := by
        apply mul_le_mul_of_nonneg_left h3
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hur₁.le) hr₁.le)
          (div_nonneg (sub_nonneg.mpr (hua.trans ha₂).le) hr₂.le)
      _ < _ := by rw [mul_one]; exact h12
  rw [hRu, hQu, div_lt_div_iff₀ (P6_pos hp) (P5_pos hp)] at hnorm
  exact hnorm.not_gt (by simpa only [mul_comm] using p5_mul_n6_gt_p6_mul_n5 p hp)

private theorem Q_sum (p : Params) {a b : ℝ} (hab : a < b) (ha : Q p a = 0) (hb : Q p b = 0) :
    c1 p * (a + b) = c3 p := by
  have he : (b - a) * (c1 p * (a + b) - c3 p) = 0 := by
    unfold Q at ha hb
    linear_combination hb - ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab.ne'))

private theorem Q_product (p : Params) {a b : ℝ} (hab : a < b) (ha : Q p a = 0)
    (hb : Q p b = 0) : P5 p = c1 p * a * b := by
  have hs := Q_sum p hab ha hb
  unfold Q at ha
  linear_combination ha - a * hs

private theorem R_big_endpoint (p : Params) (hp : AllPositive p)
    (hgap : c1 p ^ 2 * c4 p < c3 p * Δ2 p) :
    P6 p < R p (c3 p / c1 p) := by
  have h := mul_pos (c3_pos hp) (sub_pos.mpr hgap)
  have h₁ := c1_pos hp
  have he : R p (c3 p / c1 p) - P6 p =
      c3 p * (c3 p * Δ2 p - c1 p ^ 2 * c4 p) / c1 p ^ 3 := by
    unfold R Δ2
    field_simp
    ring
  exact sub_pos.mp (he ▸ div_pos h (pow_pos h₁ _))

private theorem log_affine_ge {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
  simpa only [smul_eq_mul] using
    (strictConcaveOn_log_Ioi.concaveOn.2 (show x ∈ Ioi (0 : ℝ) from hx)
      (show y ∈ Ioi (0 : ℝ) from hy) ha hb hab)

private theorem log_R_ge {l u v r₁ r₂ r₃ : ℝ} (h₁ : r₁ < r₂) (h₂ : r₂ < l)
    (hlu : l < u) (huv : u < v) (h₃ : v < r₃) :
    ((v - u) / (v - l)) * Real.log ((l - r₁) * (l - r₂) * (r₃ - l)) +
      ((u - l) / (v - l)) * Real.log ((v - r₁) * (v - r₂) * (r₃ - v)) ≤
      Real.log ((u - r₁) * (u - r₂) * (r₃ - u)) := by
  let a := (v - u) / (v - l)
  let b := (u - l) / (v - l)
  have hlv := hlu.trans huv
  have hd := sub_pos.mpr hlv
  have ha : 0 < a := div_pos (sub_pos.mpr huv) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hlu) hd
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hl₁ : 0 < l - r₁ := sub_pos.mpr (h₁.trans h₂)
  have hl₂ : 0 < l - r₂ := sub_pos.mpr h₂
  have hl₃ : 0 < r₃ - l := sub_pos.mpr (hlv.trans h₃)
  have hv₁ : 0 < v - r₁ := sub_pos.mpr ((h₁.trans h₂).trans hlv)
  have hv₂ : 0 < v - r₂ := sub_pos.mpr (h₂.trans hlv)
  have hv₃ : 0 < r₃ - v := sub_pos.mpr h₃
  have hu₁ : 0 < u - r₁ := sub_pos.mpr ((h₁.trans h₂).trans hlu)
  have hu₂ : 0 < u - r₂ := sub_pos.mpr (h₂.trans hlu)
  have hu₃ : 0 < r₃ - u := sub_pos.mpr (huv.trans h₃)
  have hA : a * (l - r₁) + b * (v - r₁) = u - r₁ := by dsimp [a, b]; field_simp; ring
  have hB : a * (l - r₂) + b * (v - r₂) = u - r₂ := by dsimp [a, b]; field_simp; ring
  have hC : a * (r₃ - l) + b * (r₃ - v) = r₃ - u := by dsimp [a, b]; field_simp; ring
  have hA' := log_affine_ge hl₁ hv₁ ha.le hb.le hab
  have hB' := log_affine_ge hl₂ hv₂ ha.le hb.le hab
  have hC' := log_affine_ge hl₃ hv₃ ha.le hb.le hab
  rw [hA] at hA'
  rw [hB] at hB'
  rw [hC] at hC'
  change a * _ + b * _ ≤ _
  rw [Real.log_mul (mul_pos hl₁ hl₂).ne' hl₃.ne', Real.log_mul hl₁.ne' hl₂.ne',
    Real.log_mul (mul_pos hv₁ hv₂).ne' hv₃.ne', Real.log_mul hv₁.ne' hv₂.ne',
    Real.log_mul (mul_pos hu₁ hu₂).ne' hu₃.ne', Real.log_mul hu₁.ne' hu₂.ne']
  linarith

private theorem imag_root_strict_bounds (p : Params) (hp : AllPositive p)
    (hgap : c1 p ^ 2 * c4 p < c3 p * Δ2 p) (h₆ : 0 ≤ c6 p)
    {ω : ℝ} (hω : 0 < ω) (hroot : charPolyComplex p (Complex.I * ω) = 0) :
    uPlus p < ω ^ 2 ∧ ω ^ 2 < c3 p / c1 p ∧ c3 p < 2 * c1 p * ω ^ 2 ∧
      R p (uPlus p) < N6 p := by
  obtain ⟨_, ha, hab, hqa, hqb, _, hRb, r₁, r₂, r₃, hr₁, h₁a, ha₂, h₂b, hb₃, h₁, h₂, h₃⟩ :=
    gPlus_interlacing_roots p hp
  let u := ω ^ 2
  let a := uMinus p
  let b := uPlus p
  let v := c3 p / c1 p
  have hR := R_factorization p (h₁a.trans ha₂) (h₂b.trans hb₃) h₁ h₂ h₃
  have hQ := (quadratic_root_pair p hp hab hqa hqb).2.2.2
  obtain ⟨hRu, hQu⟩ := root_parts p hω.ne' hroot
  have hu : 0 < u := sq_pos_of_pos hω
  have hu' : b < u := by
    by_contra! h
    by_cases hua : u < a
    · exact no_low_frequency p hp hr₁ h₁a ha₂ h₂b hb₃ hu hua hR hQ hRu hQu
    · have hn := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (c1_pos hp).le (sub_nonneg.mpr (le_of_not_gt hua))) (sub_nonpos.mpr h)
      rw [← hQ, hQu] at hn
      exact (N5_pos hp).not_ge hn
  have hsum : v = a + b := by
    apply (div_eq_iff (c1_pos hp).ne').mpr
    rw [mul_comm]
    exact (Q_sum p hab hqa hqb).symm
  have hN6 : N6 p ≤ P6 p := sub_nonneg.mp h₆
  have hN5 : N5 p < P5 p := by
    have h := p5_mul_n6_gt_p6_mul_n5 p hp
    exact lt_of_mul_lt_mul_left
      (h.trans_le (mul_le_mul_of_nonneg_left hN6 (P5_pos hp).le) |>.trans_eq (mul_comm _ _))
      (P6_pos hp).le
  have huv : u < v := by
    by_contra! h
    have h₁ : a ≤ u - b := by rw [hsum] at h; linarith
    have h₂ : b ≤ u - a := by rw [hsum] at h; linarith
    have hmul : c1 p * a * b ≤ c1 p * (u - a) * (u - b) := by
      calc
        c1 p * a * b = c1 p * b * a := by ring
        _ ≤ _ := by
          have := c1_pos hp
          have : 0 ≤ u - a := sub_nonneg.mpr (hab.le.trans hu'.le)
          gcongr
    rw [← Q_product p hab hqa hqb, ← hQ, hQu] at hmul
    exact hN5.not_ge hmul
  have hRv : P6 p < R p v := R_big_endpoint p hp hgap
  have hv₃ : v < r₃ := by
    by_contra! h
    have hRnonpos := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr (h₁a.trans (hab.trans (hu'.trans huv))).le)
        (sub_nonneg.mpr (h₂b.trans (hu'.trans huv)).le)) (sub_nonpos.mpr h)
    rw [← hR] at hRnonpos
    exact (N6_pos hp).not_ge (hN6.trans (hRv.le.trans hRnonpos))
  have hfreq : c3 p < 2 * c1 p * u := by
    rw [← Q_sum p hab hqa hqb]
    have h : a + b < 2 * u := by linarith [hab, hu']
    nlinarith [mul_pos (c1_pos hp) (sub_pos.mpr h)]
  refine ⟨hu', huv, hfreq, ?_⟩
  by_contra! hn
  have hlog := log_R_ge (h₁a.trans ha₂) h₂b hu' huv hv₃
  rw [← hR, ← hR, ← hR, hRu] at hlog
  have hl := Real.log_le_log (N6_pos hp) hn
  have hr := Real.log_lt_log (N6_pos hp) (hN6.trans_lt hRv)
  have hd := sub_pos.mpr (hu'.trans huv)
  have hw₁ : 0 < (v - u) / (v - b) := div_pos (sub_pos.mpr huv) hd
  have hw₂ : 0 < (u - b) / (v - b) := div_pos (sub_pos.mpr hu') hd
  have hw : (v - u) / (v - b) + (u - b) / (v - b) = 1 := by field_simp; ring
  nlinarith [mul_nonneg hw₁.le (sub_nonneg.mpr hl), mul_pos hw₂ (sub_pos.mpr hr),
    congrArg (· * Real.log (N6 p)) hw]

private theorem no_imag_root_of_R_uPlus_ge_N6_aux (p : Params) (hp : AllPositive p)
    (hgap : c1 p ^ 2 * c4 p < c3 p * Δ2 p) (h₆ : 0 ≤ c6 p)
    (hR : N6 p ≤ R p (uPlus p)) (ω : ℝ) (hω : ω ≠ 0) :
    charPolyComplex p (Complex.I * ω) ≠ 0 := by
  intro hroot
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have he : star (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by simp
    have hz : charPolyComplex p (Complex.I * ((-ω : ℝ) : ℂ)) = 0 := by
      rw [← he, charPolyComplex_star, hroot, star_zero]
    exact hR.not_gt (imag_root_strict_bounds p hp hgap h₆ (neg_pos.mpr hneg) hz).2.2.2
  · exact hR.not_gt (imag_root_strict_bounds p hp hgap h₆ hpos hroot).2.2.2

def D0Plus (p : Params) : ℝ :=
  c4 p * (c3 p * Δ2 p - c1 p ^ 2 * c4 p) -
    P5 p * (c2 p * Δ2 p - 2 * c1 p * c4 p) - P5 p ^ 2

private theorem R_remainder (p : Params) {u : ℝ} (hu : Q p u = 0) :
    c1 p ^ 2 * (R p u - P6 p) =
      (c3 p * Δ2 p - c1 p ^ 2 * c4 p + c1 p * P5 p) * u - P5 p * Δ2 p := by
  unfold R Δ2
  unfold Q at hu
  linear_combination (c1 p * c2 p - c3 p - c1 p * u) * hu

theorem R_uPlus_ge_of_D0Plus_nonneg (p : Params) (hp : AllPositive p)
    (hD : 0 ≤ D0Plus p) :
    P6 p ≤ R p (uPlus p) ∧ (0 < D0Plus p → P6 p < R p (uPlus p)) := by
  obtain ⟨_, _, hab, ha, hb, hRa, _, _⟩ := gPlus_interlacing_roots p hp
  let a := uMinus p
  let b := uPlus p
  let A := c3 p * Δ2 p - c1 p ^ 2 * c4 p + c1 p * P5 p
  let B := P5 p * Δ2 p
  have hsum := Q_sum p hab ha hb
  have hprod := Q_product p hab ha hb
  have h₁ : c1 p ^ 2 * (R p a - P6 p) = A * a - B := R_remainder p ha
  have h₂ : c1 p ^ 2 * (R p b - P6 p) = A * b - B := R_remainder p hb
  have hid : c1 p * ((A * a - B) * (A * b - B)) = -(c1 p ^ 2 * P5 p) * D0Plus p := by
    calc
      c1 p * ((A * a - B) * (A * b - B)) =
          A ^ 2 * P5 p - A * B * c3 p + c1 p * B ^ 2 := by
        change c1 p * (a + b) = c3 p at hsum
        change P5 p = c1 p * a * b at hprod
        linear_combination -A ^ 2 * hprod - A * B * hsum
      _ = _ := by unfold A B D0Plus Δ2; ring
  rw [← h₁, ← h₂] at hid
  have hc := c1_pos hp
  have hleft : c1 p * (c1 p ^ 2 * (R p a - P6 p)) * c1 p ^ 2 < 0 := by
    have hn : R p a - P6 p < 0 := by linarith [P6_pos hp, show R p a < 0 from hRa]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc
      (mul_neg_of_pos_of_neg (pow_pos hc _) hn)) (pow_pos hc _)
  have hid' : c1 p * (c1 p ^ 2 * (R p a - P6 p)) * c1 p ^ 2 * (R p b - P6 p) =
      -(c1 p ^ 2 * P5 p) * D0Plus p := by linear_combination hid
  have hcoef : 0 < c1 p ^ 2 * P5 p := mul_pos (pow_pos hc _) (P5_pos hp)
  have hsign : 0 ≤ R p b - P6 p := by
    by_contra! hn
    rw [← not_lt] at hD
    apply hD
    have hh := mul_pos_of_neg_of_neg hleft hn
    rw [hid'] at hh
    by_contra! hD
    exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcoef.le) hD)
  refine ⟨sub_nonneg.mp hsign, fun hD' => sub_pos.mp ?_⟩
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos hcoef) hD'
  rw [← hid'] at hneg
  by_contra! hsign
  exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos hleft.le hsign)

def scaleV6 (p : Params) (t : ℝ) : Params := { p with v6 := t * p.v6 }

private theorem scaleV6_allPositive (p : Params) (hp : AllPositive p) {t : ℝ} (ht : 0 < t) :
    AllPositive (scaleV6 p t) :=
  ⟨hp.a, hp.b4, hp.b10, hp.c, hp.e1, hp.e4, hp.f7, hp.f10, hp.u2, hp.u3, hp.v5,
    mul_pos ht hp.v6, hp.x8, hp.x9, hp.y11, hp.y12⟩

private theorem scaleV6_boundary_positive (p : Params) (hp : AllPositive p) :
    PositiveExceptV6 (scaleV6 p 0) :=
  ⟨hp.a, hp.b4, hp.b10, hp.c, hp.e1, hp.e4, hp.f7, hp.f10, hp.u2, hp.u3, hp.v5,
    hp.x8, hp.x9, hp.y11, hp.y12⟩

private theorem c6_scaleV6_affine (p : Params) (t : ℝ) :
    c6 (scaleV6 p t) = (1 - t) * c6 (scaleV6 p 0) + t * c6 p := by
  simp only [c6, P6, N6, H₀, K₀, T₀, Branch.l, leftBranch, rightBranch, scaleV6]
  ring

private theorem c6_scaleV6_pos (p : Params) (hp : AllPositive p) (h₆ : 0 < c6 p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < c6 (scaleV6 p t) := by
  have hzero : (scaleV6 p 0).v6 = 0 := zero_mul _
  have hboundary := vassena_v6_zero_det_pos (scaleV6 p 0) hzero (scaleV6_boundary_positive p hp)
  have hconst : charPolyComplex (scaleV6 p 0) 0 = (c6 (scaleV6 p 0) : ℂ) := by
    simp [charPoly_eq_coefficients]
  rw [charPolyComplex_zero] at hconst
  have hconst' : (G_red (scaleV6 p 0)).det = c6 (scaleV6 p 0) := by exact_mod_cast hconst
  have h₀ : 0 < c6 (scaleV6 p 0) := hconst' ▸ hboundary
  rw [c6_scaleV6_affine]
  by_cases ht₁ : t = 1
  · simpa [ht₁] using h₆
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 ht₁)) h₀) (mul_nonneg ht.1 h₆.le)

private noncomputable def charPoly (p : Params) : ℂ[X] :=
  sextic (c1 p) (c2 p) (c3 p) (c4 p) (c5 p) (c6 p)

private theorem eval_charPoly (p : Params) (z : ℂ) : (charPoly p).eval z = charPolyComplex p z := by
  rw [charPoly_eq_coefficients]
  simp [charPoly, sextic]

private theorem continuous_homotopy_eval (p : Params) :
    Continuous (fun x : ℝ × ℂ => charPolyComplex (scaleV6 p x.1) x.2) := by
  simp only [charPoly_eq_coefficients, c1, c2, c3, c4, c5, c6, P5, P6, N5, N6,
    H₂, H₁, H₀, K₀, T₀, Branch.l, leftBranch, rightBranch, scaleV6]
  fun_prop

private theorem continuous_homotopy_coeff (p : Params) (i : Fin 6) :
    Continuous (fun t : ℝ => (charPoly (scaleV6 p t)).coeff i) := by
  fin_cases i <;>
    simp only [charPoly, sextic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ite_false, ite_true,
      zero_add, mul_zero, mul_one, add_zero, c1, c2, c3, c4, c5, c6, P5, P6, N5, N6,
      H₂, H₁, H₀, K₀, T₀, Branch.l, leftBranch, rightBranch, scaleV6] <;> fun_prop

private theorem sextic_root_norm_bound {f : ℂ[X]} (hm : f.Monic) (hd : f.natDegree = 6)
    {s : ℂ} (hs : f.IsRoot s) :
    ‖s‖ ≤ (1 : ℝ) + ∑ i : Fin 6, ‖f.coeff i‖ := by
  have hsup : ((Finset.range 6).sup fun j => ‖f.coeff j‖₊) ≤
      ∑ i : Fin 6, ‖f.coeff i‖₊ := by
    apply Finset.sup_le
    intro j hj
    let i : Fin 6 := ⟨j, Finset.mem_range.mp hj⟩
    exact Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin 6 => ‖f.coeff i‖₊)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  apply le_trans (show ‖s‖ ≤ (f.cauchyBound : ℝ) from (hs.norm_lt_cauchyBound hm.ne_zero).le)
  rw [cauchyBound, hm.leadingCoeff, nnNorm_one, div_one, hd, NNReal.coe_add, NNReal.coe_one,
    add_comm _ (1 : ℝ)]
  apply add_le_add_right
  exact_mod_cast hsup

private theorem homotopy_root_uniform_bound (p : Params) :
    ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℂ,
      charPolyComplex (scaleV6 p t) s = 0 → ‖s‖ ≤ M := by
  let B (t : ℝ) := 1 + ∑ i : Fin 6, ‖(charPoly (scaleV6 p t)).coeff i‖
  have hcont : Continuous B :=
    continuous_const.add (continuous_finsetSum Finset.univ fun i _ => (continuous_homotopy_coeff p i).norm)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hcont).bddAbove
  refine ⟨M, fun t ht s hs => ?_⟩
  let f := charPoly (scaleV6 p t)
  have hr : f.IsRoot s := by rwa [IsRoot, eval_charPoly]
  exact (sextic_root_norm_bound (f := f) (sextic_monic ..) (sextic_degree ..) hr).trans
    (hM ⟨t, ht, rfl⟩)

private theorem eval_norm_lower_of_no_RHP_root (p : Params) {z : ℂ} (hz : 0 < z.re)
    (hstable : ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0) :
    z.re ^ 6 ≤ ‖charPolyComplex p z‖ := by
  obtain ⟨r, _, hr⟩ := root_enumeration (f := charPoly p) (sextic_monic ..) (sextic_degree ..)
  rw [← eval_charPoly, hr, norm_prod]
  have h (i : Fin 6) : z.re ≤ ‖z - r i‖ := by
    have hs : (r i).re < 0 := by
      apply hstable
      rw [← eval_charPoly, hr]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hh := Complex.abs_re_le_norm (z - r i)
    rw [Complex.sub_re, abs_of_pos (by linarith)] at hh
    linarith
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 6 => z.re)
    (g := fun i => ‖z - r i‖) (fun _ _ => hz.le) (fun i _ => h i)

private theorem homotopy_preserves_hurwitz (p : Params) (hp : AllPositive p)
    (himag : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℂ, s.re = 0 →
      charPolyComplex (scaleV6 p t) s ≠ 0) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0 := by
  let T := Icc (0 : ℝ) 1
  let Bad : Set T := {t | ∃ s : ℂ, 0 ≤ s.re ∧ charPolyComplex (scaleV6 p t) s = 0}
  have hconnected : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hcont := continuous_homotopy_eval p
  obtain ⟨M, hM⟩ := homotopy_root_uniform_bound p
  let Z : Set (ℝ × ℂ) :=
    (T ×ˢ Metric.closedBall 0 M) ∩
      ((fun x : ℝ × ℂ => x.2.re) ⁻¹' Ici 0 ∩
        (fun x : ℝ × ℂ => charPolyComplex (scaleV6 p x.1) x.2) ⁻¹' {0})
  have hZ : IsCompact Z := by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    exact (isClosed_Ici.preimage (Complex.continuous_re.comp continuous_snd)).inter
      (isClosed_singleton.preimage hcont)
  have heq : Bad = Subtype.val ⁻¹' (Prod.fst '' Z) := by
    ext t
    constructor
    · rintro ⟨s, hs, hroot⟩
      exact ⟨(t, s), ⟨⟨t.property, by simpa using hM t t.property s hroot⟩, hs, hroot⟩, rfl⟩
    · rintro ⟨⟨t', s⟩, ⟨_, hs, hroot⟩, ht'⟩
      change t' = (t : ℝ) at ht'
      exact ⟨s, hs, ht' ▸ hroot⟩
  have hclosed : IsClosed Bad := by
    rw [heq]
    exact (hZ.image continuous_fst).isClosed.preimage continuous_subtype_val
  have hopen : IsOpen Bad := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨z, hzge, hroot⟩
    have hz : 0 < z.re := lt_of_le_of_ne hzge
      (fun he => himag t t.property z he.symm hroot)
    have hc₀ : Continuous (fun x : T => charPolyComplex (scaleV6 p (x : ℝ)) z) :=
      Continuous.comp₂ (g := fun x : ℝ × ℂ => charPolyComplex (scaleV6 p x.1) x.2)
        hcont (show Continuous (fun x : T => (x : ℝ)) from continuous_subtype_val)
        (show Continuous (fun _ : T => z) from continuous_const)
    have hc : Continuous (fun x : T => ‖charPolyComplex (scaleV6 p (x : ℝ)) z‖) := hc₀.norm
    have hlt : ‖charPolyComplex (scaleV6 p t) z‖ < z.re ^ 6 := by
      rw [hroot, norm_zero]
      exact pow_pos hz _
    have hn : {x : T | ‖charPolyComplex (scaleV6 p x) z‖ < z.re ^ 6} ∈ 𝓝 t :=
      (isOpen_lt hc continuous_const).mem_nhds hlt
    refine Filter.mem_of_superset hn (fun x hx => ?_)
    by_contra hbad
    have hlower := eval_norm_lower_of_no_RHP_root (scaleV6 p x) hz
      (fun s hs => lt_of_not_ge (fun h => hbad ⟨s, h, hs⟩))
    exact (not_lt_of_ge hlower) hx
  have hzero : (⟨0, by exact ⟨le_rfl, zero_le_one⟩⟩ : T) ∉ Bad := by
    rintro ⟨s, hs, hroot⟩
    exact (vassena_v6_zero_hurwitz_stable (scaleV6 p 0) (zero_mul _)
      (scaleV6_boundary_positive p hp) s hroot).not_ge hs
  intro s hs
  by_contra! hsre
  have hb : (⟨1, by exact ⟨zero_le_one, le_rfl⟩⟩ : T) ∈ Bad := by
    have he : scaleV6 p 1 = p := by cases p; simp [scaleV6]
    exact ⟨s, hsre, by rwa [he]⟩
  exact hzero (by rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, hb⟩]; trivial)

private def branchMass (b : Branch) : ℝ := Branch.a b * Branch.u b
private def branchInternal (b : Branch) : ℝ := Branch.a b + Branch.u₂ b + Branch.u b
private def branchTail (b : Branch) : ℝ := Branch.u₂ b + Branch.u b

private theorem branchMass_blocks (b : Branch) :
    Branch.a b * Branch.u b = branchMass b := rfl

private theorem H₁_blocks (b : Branch) :
    H₁ b = branchMass b + Branch.flow b * Branch.l b + Branch.coupling b * branchInternal b :=
  rfl

private theorem H₀_blocks (b : Branch) :
    H₀ b = (Branch.flow b + Branch.coupling b) * branchMass b := rfl

private theorem T₀_blocks (b : Branch) :
    T₀ b = Branch.flow b * Branch.l b + Branch.coupling b * branchTail b := rfl

private theorem gap_nat_raw_cast (n : ℕ) : (Nat.rawCast n : ℕ) = n := rfl

open Lean Meta Elab Tactic in
private partial def gapSummands (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return ← gapSummands e.appArg! (← gapSummands e.appFn!.appArg! acc)
  if e.isAppOfArity ``HSub.hSub 6 then
    let preceding ← gapSummands e.appFn!.appArg! acc
    let subtracted ← gapSummands e.appArg! #[]
    return ← subtracted.foldlM (fun terms t => return terms.push (← mkAppM ``Neg.neg #[t])) preceding
  return acc.push e

open Lean Meta Elab Tactic in
private partial def gapGrade (weights : Array (Expr × Nat)) (e : Expr) : MetaM Nat := do
  if let some (_, weight) := weights.find? (fun (atom, _) => atom == e) then
    return weight
  if e.isAppOfArity ``HMul.hMul 6 then
    return (← gapGrade weights e.appFn!.appArg!) + (← gapGrade weights e.appArg!)
  if e.isAppOfArity ``HPow.hPow 6 then
    let exponent := e.appArg!
    let exponent := if exponent.isAppOf ``Nat.rawCast then exponent.appArg! else exponent
    let some n ← getNatValue? exponent | throwError "Expected a natural exponent, got {exponent}"
    return n * (← gapGrade weights e.appFn!.appArg!)
  if e.isAppOfArity ``Neg.neg 3 then
    return ← gapGrade weights e.appArg!
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOf ``Nat.rawCast || e.isAppOf ``Int.rawCast then
    return 0
  for (atom, weight) in weights do
    if ← withReducible (isDefEq e atom) then return weight
  throwError "Missing grading for {e}"

open Lean.Grind.CommRing in
private def coeffsNonneg : Poly → Bool
  | .num k => decide (0 ≤ k)
  | .add k _ p => decide (0 ≤ k) && coeffsNonneg p

open Lean.Grind.CommRing in
private theorem monNonneg (ctx : Context ℝ) (hctx : ∀ i, 0 ≤ ctx.get i) (m : Mon) :
    0 ≤ m.denote ctx := by
  induction m with
  | unit => exact zero_le_one
  | mult power m ih =>
    apply mul_nonneg _ ih
    rcases power with ⟨i, k⟩
    rcases k with _ | k
    · exact zero_le_one
    rcases k with _ | k
    · exact hctx i
    · exact pow_nonneg (hctx i) _

open Lean.Grind.CommRing in
private theorem polyNonneg (ctx : Context ℝ) (hctx : ∀ i, 0 ≤ ctx.get i)
    (p : Poly) (hp : coeffsNonneg p = true) : 0 ≤ p.denote ctx := by
  induction p with
  | num k =>
    have hk : 0 ≤ k := of_decide_eq_true hp
    change (0 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  | add k m p ih =>
    have hh : 0 ≤ k ∧ coeffsNonneg p = true := by simpa [coeffsNonneg] using hp
    exact add_nonneg (zsmul_nonneg (monNonneg ctx hctx m) hh.1) (ih hh.2)

open Lean.Grind.CommRing in
private theorem reflectedNonneg (ctx : Context ℝ) (hctx : ∀ i, 0 ≤ ctx.get i)
    (e : Expr) (he : coeffsNonneg e.toPoly = true) :
    0 ≤ e.denote ctx := by
  rw [← Expr.denote_toPoly]
  exact polyNonneg ctx hctx _ he

private theorem nonnegLeaf (a : ℝ) (h : 0 ≤ a) (i : ℕ) :
    0 ≤ (Lean.RArray.leaf a).get i := h

private theorem nonnegBranch (n : ℕ) (l r : Lean.RArray ℝ)
    (hl : ∀ i, 0 ≤ l.get i) (hr : ∀ i, 0 ≤ r.get i) (i : ℕ) :
    0 ≤ (Lean.RArray.branch n l r).get i := by
  change (0 : ℝ) ≤ Bool.rec (motive := fun _ => ℝ) (l.get i) (r.get i) (Nat.ble n i)
  cases Nat.ble n i <;> [exact hl i; exact hr i]

open Lean Meta in
private partial def reifyGapRing (idx : Std.HashMap Expr Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some i := idx[e]? then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (mkRawNatLit i)
  if e.isAppOf ``Nat.rawCast then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.natCast) e.appArg!
  if e.isAppOf ``Int.rawCast then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.intCast) e.appArg!
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.natCast) e.appFn!.appArg!
  if e.isAppOfArity ``HPow.hPow 6 then
    return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.pow) (← reifyGapRing idx e.appFn!.appArg!) e.appArg!
  if e.isAppOfArity ``Neg.neg 3 then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.neg) (← reifyGapRing idx e.appArg!)
  let op := match e.getAppFn.constName? with
    | some ``HAdd.hAdd => ``Lean.Grind.CommRing.Expr.add
    | some ``HSub.hSub => ``Lean.Grind.CommRing.Expr.sub
    | some ``HMul.hMul => ``Lean.Grind.CommRing.Expr.mul
    | _ => Name.anonymous
  unless op == Name.anonymous do
    return mkApp2 (mkConst op) (← reifyGapRing idx e.appFn!.appArg!) (← reifyGapRing idx e.appArg!)
  throwError "Unexpected rate coefficient: {e}"

private inductive GapAddition
  | term (index : ℕ)
  | add (left right : GapAddition)

private noncomputable def GapAddition.value (context : Lean.RArray ℝ) : GapAddition → ℝ
  | .term i => context.get i
  | .add a b => a.value context + b.value context

private def GapAddition.indicesAux : GapAddition → List ℕ → List ℕ
  | .term i, rest => i :: rest
  | .add a b, rest => a.indicesAux (b.indicesAux rest)

private def GapAddition.indices (t : GapAddition) : List ℕ := t.indicesAux []

private theorem filter_partition (p : ℕ → Bool) (xs : List ℕ) :
    (xs.filter p ++ xs.filter (fun i => !(p i))).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    cases h : p x
    · simpa [h] using
        (List.perm_middle (a := x) (l₁ := xs.filter p)
          (l₂ := xs.filter (fun i => !(p i)))).trans (ih.cons x)
    · simpa [h] using ih.cons x

private theorem perm_of_partition (p : ℕ → Bool) (xs ys : List ℕ)
    (hl : (xs.filter p).Perm (ys.filter p))
    (hr : (xs.filter (fun i => !(p i))).Perm (ys.filter (fun i => !(p i)))) :
    xs.Perm ys :=
  (filter_partition p xs).symm.trans ((hl.append hr).trans (filter_partition p ys))

private theorem GapAddition.value_eq_sum_aux (context : Lean.RArray ℝ) (t : GapAddition) (rest : List ℕ) :
    (t.indicesAux rest |>.map context.get).sum =
      t.value context + (rest.map context.get).sum := by
  induction t generalizing rest with
  | term i => rfl
  | add l r hl hr => simp [GapAddition.value, GapAddition.indicesAux, hl, hr, add_assoc]

private theorem GapAddition.value_eq_sum (context : Lean.RArray ℝ) (t : GapAddition) :
    t.value context = (t.indices.map context.get).sum := by
  simpa [GapAddition.indices] using (t.value_eq_sum_aux context []).symm

private theorem GapAddition.value_eq_of_indices_perm (context : Lean.RArray ℝ)
    (a b : GapAddition) (h : a.indices.Perm b.indices) :
    a.value context = b.value context := by
  rw [a.value_eq_sum, b.value_eq_sum]
  exact (h.map context.get).sum_eq

open Lean Meta in
private partial def reifyGapAddition (idx : Std.HashMap Expr Nat) (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return mkApp2 (mkConst ``GapAddition.add)
      (← reifyGapAddition idx e.appFn!.appArg!) (← reifyGapAddition idx e.appArg!)
  let some i := idx[e]? | throwError "Unexpected term in regrouped Hurwitz expression"
  return mkApp (mkConst ``GapAddition.term) (mkRawNatLit i)

open Lean Meta in
private partial def proveIndexPermutation (base width : ℕ) (xs ys : Array Nat) : MetaM Expr := do
  let xsExpr ← mkListLit (mkConst ``Nat) (xs.toList.map mkRawNatLit)
  if xs == ys then
    return mkApp2 (mkConst ``List.Perm.refl [Level.zero]) (mkConst ``Nat) xsExpr
  unless 1 < width do throwError "Different coefficient indices after regrouping"
  let half := width / 2
  let pivot := base + half
  let ysExpr ← mkListLit (mkConst ``Nat) (ys.toList.map mkRawNatLit)
  let pred := mkLambda `i .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.blt) (mkBVar 0) (mkRawNatLit pivot))
  let low ← proveIndexPermutation base half (xs.filter (· < pivot)) (ys.filter (· < pivot))
  let high ← proveIndexPermutation pivot (width - half)
    (xs.filter (pivot ≤ ·)) (ys.filter (pivot ≤ ·))
  return mkApp5 (mkConst ``perm_of_partition) pred xsExpr ysExpr low high

open Lean Meta in
private def proveGapRegrouping (terms : Array Expr) (grouped original : Expr) : MetaM Expr := do
  let mut idx : Std.HashMap Expr Nat := {}
  for h : i in [:terms.size] do
    idx := idx.insert terms[i] i
  if h : 0 < terms.size then
    let ctx ← (Lean.RArray.ofArray terms h).toExpr (mkConst ``Real) id
    let a ← reifyGapAddition idx grouped
    let b ← reifyGapAddition idx original
    let groupedTerms ← gapSummands grouped #[]
    let lookup (term : Expr) : MetaM Nat := do
      let some i := idx[term]? | throwError "Unexpected coefficient index"
      return i
    let idsA ← groupedTerms.mapM lookup
    let idsB ← terms.mapM lookup
    let rearranged ← proveIndexPermutation 0 terms.size idsA idsB
    return mkApp4 (mkConst ``GapAddition.value_eq_of_indices_perm) ctx a b rearranged
  else
    throwError "Empty Hurwitz expression"

-- The Hurwitz expression is homogeneous of degree six. Separate it by the
-- two binding rates and by the slow and fast degrees of the two branches.
-- Within each block the elementary rates have a nonnegative normal form.
open Lean Meta Elab Tactic in
elab "positive_gap_blocks" "[" pairs:term,* "]" : tactic => withMainContext do
  let fields ← pairs.getElems.mapM fun pair => do
    let e ← elabTerm pair none
    unless e.isAppOfArity ``Prod.mk 4 do throwError "Expected a grading pair"
    let some n ← getNatValue? e.appArg! | throwError "Expected a grading weight"
    return (e.appFn!.appArg!, n)
  let target ← getMainTarget
  let zero := target.appFn!.appArg!
  let norm ← Mathlib.Tactic.AtomM.run .reducible
    (Mathlib.Tactic.RingNF.evalExpr target.appArg!)
  let rhs := norm.expr
  let mut blocks : Std.HashMap Nat (Array Expr) := {}
  for summand in ← gapSummands rhs #[] do
    let degree ← gapGrade fields summand
    blocks := blocks.alter degree fun existing => some ((existing.getD #[]).push summand)
  -- The block with three powers of b4, one left fast rate, and two
  -- right fast rates is strictly positive.
  let strictDegree := 3 + 7^4
  let some strict := blocks[strictDegree]? | throwError "Missing strict block"
  let mut nonnegativeRates : Std.HashMap Expr Expr := {}
  for declaration in ← getLCtx do
    if declaration.type.isAppOfArity ``LT.lt 4 then
      let proof ← mkAppM ``LT.lt.le #[declaration.toExpr]
      nonnegativeRates := nonnegativeRates.insert declaration.type.appArg!.consumeMData proof
  let rates := nonnegativeRates.toArray
  let some (lastAtom, lastProof) := rates.back? | throwError "Missing positive rates"
  let mut ctx ← mkAppM ``Lean.RArray.leaf #[lastAtom]
  let mut ctxProof := mkApp2 (mkConst ``nonnegLeaf) lastAtom lastProof
  let mut idx : Std.HashMap Expr Nat := {}
  idx := idx.insert lastAtom (rates.size - 1)
  for i in (List.range (rates.size - 1)).reverse do
    let (rate, hrate) := rates[i]!
    let leaf ← mkAppM ``Lean.RArray.leaf #[rate]
    let pivot := mkRawNatLit (i + 1)
    ctxProof := mkAppN (mkConst ``nonnegBranch)
      #[pivot, leaf, ctx, mkApp2 (mkConst ``nonnegLeaf) rate hrate, ctxProof]
    ctx ← mkAppM ``Lean.RArray.branch #[pivot, leaf, ctx]
    idx := idx.insert rate i
  let checkByReflection (active : MVarId) : TacticM Unit := do
    let type ← active.getType
    unless type.isAppOfArity ``LE.le 4 do throwError "Expected a nonnegative block"
    let polynomialExpr ← reifyGapRing idx type.appArg!
    let check := mkApp (mkConst ``coeffsNonneg) (mkApp (mkConst ``Lean.Grind.CommRing.Expr.toPoly) polynomialExpr)
    let condition ← mkEq check (mkConst ``Bool.true)
    let certificate ← mkDecideProof condition
    let proof := mkApp4 (mkConst ``reflectedNonneg) ctx ctxProof polynomialExpr certificate
    let proofType ← inferType proof
    let eq ← mkFreshExprSyntheticOpaqueMVar (← mkEq proofType.appArg! type.appArg!)
    setGoals [eq.mvarId!]
    evalTactic (← `(tactic| first | rfl | norm_num [Lean.Grind.CommRing.Expr.denote,
      Lean.Grind.CommRing.Var.denote, Lean.Grind.CommRing.denoteInt, Lean.RArray.get,
      Nat.rawCast, Int.rawCast]))
    let typEq ← mkAppM ``congrArg #[type.appFn!, eq]
    active.assign (← mkAppM ``Eq.mp #[typEq, proof])
    setGoals []
  let ordered := (blocks.toArray.qsort (fun a b => a.1 < b.1)).filter
    (fun entry => entry.1 != strictDegree)
  let sumBlock (block : Array Expr) : TacticM Expr := do
    let some firstTerm := block[0]? | throwError "Empty coefficient block"
    block[1:].toArray.foldlM (fun a b => mkAppM ``HAdd.hAdd #[a, b]) firstTerm
  let firstSum ← sumBlock strict
  let remaining ← ordered.mapM fun (degree, block) => do return (degree, ← sumBlock block)
  let sum ← remaining.foldlM (fun acc (_, blockSum) => mkAppM ``HAdd.hAdd #[acc, blockSum]) firstSum
  let hEq ← proveGapRegrouping (← gapSummands rhs #[]) sum rhs
  let hEq ← mkAuxTheorem (← mkEq sum rhs) hEq
  let proveBlock (term : Expr) (strict : Bool) : TacticM Expr := do
    let prop ← mkAppM (if strict then ``LT.lt else ``LE.le) #[zero, term]
    let goal ← mkFreshExprSyntheticOpaqueMVar prop
    let outer ← getGoals
    setGoals [goal.mvarId!]
    evalTactic (← `(tactic| (
      try simp (config := { zetaDelta := true }) only
        [branchMass, branchInternal, branchTail, K₀, Branch.l, leftBranch, rightBranch,
          gap_nat_raw_cast, pow_one, mul_one, add_zero]
      try positivity)))
    if let active :: _ ← getGoals then
      if strict then
        evalTactic (← `(tactic| norm_num [Nat.rawCast, Int.rawCast] <;> positivity))
      else
        checkByReflection active
    unless (← getGoals).isEmpty do throwError "Unproved coefficient block"
    setGoals outer
    mkAuxTheorem prop (← instantiateMVars goal)
  let mut proof ← proveBlock firstSum true
  for (_, blockSum) in remaining do
    proof ← mkAppM ``add_pos_of_pos_of_nonneg #[proof, ← proveBlock blockSum false]
  let proofEq ← match norm.proof? with
    | none => pure hEq
    | some normalized => mkEqTrans hEq (← mkEqSymm normalized)
  let converted ← mkAppM ``congrArg #[← mkAppM ``LT.lt #[zero], proofEq]
  closeMainGoal `positive_gap_blocks (← mkAppM ``Eq.mp #[converted, proof])

set_option Elab.async false in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem c3_mul_delta2_gt_c1_sq_mul_c4 (p : Params) (hp : AllPositive p) :
    c1 p ^ 2 * c4 p < c3 p * (c1 p * c2 p - c3 p) := by
  rcases hp with ⟨ha, hb, hg, hc, he, hE, hf, hF, hu, hU, hv, hV, hx, hX, hy, hY⟩
  let l := leftBranch p
  let r := rightBranch p
  rw [← sub_pos]
  simp only [c1, c2, c3, c4, H₂, H₁_blocks, H₀_blocks, T₀_blocks, branchMass_blocks,
    show leftBranch p = l from rfl, show rightBranch p = r from rfl]
  positive_gap_blocks [(p.b4, (1 : ℕ)), (p.b10, (7 : ℕ)),
    (Branch.l l, (49 : ℕ)), (Branch.l r, (343 : ℕ)),
    (branchMass l, (98 : ℕ)), (branchMass r, (686 : ℕ)),
    (K₀ l, (98 : ℕ)), (K₀ r, (686 : ℕ)),
    (branchInternal l, (49 : ℕ)), (branchInternal r, (343 : ℕ)),
    (branchTail l, (49 : ℕ)), (branchTail r, (343 : ℕ)),
    (Branch.flow l, (2401 : ℕ)), (Branch.coupling l, (2401 : ℕ)), (p.v6, (2401 : ℕ)),
    (Branch.flow r, (0 : ℕ)), (Branch.coupling r, (0 : ℕ)), (p.y12, (0 : ℕ))]

theorem imag_root_freq_bounds (p : Params) (hp : AllPositive p) (h₆ : 0 ≤ c6 p)
    {ω : ℝ} (hω : 0 < ω) (hroot : charPolyComplex p (Complex.I * ω) = 0) :
    uPlus p < ω ^ 2 ∧ ω ^ 2 < c3 p / c1 p ∧ c3 p < 2 * c1 p * ω ^ 2 ∧
      R p (uPlus p) ≤ N6 p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    imag_root_strict_bounds p hp (c3_mul_delta2_gt_c1_sq_mul_c4 p hp) h₆ hω hroot
  exact ⟨h₁, h₂, h₃, h₄.le⟩

theorem no_imag_root_of_R_uPlus_gt_N6 (p : Params) (hp : AllPositive p) (h₆ : 0 ≤ c6 p)
    (hR : N6 p < R p (uPlus p)) (ω : ℝ) (hω : ω ≠ 0) :
    charPolyComplex p (Complex.I * ω) ≠ 0 :=
  no_imag_root_of_R_uPlus_ge_N6_aux p hp (c3_mul_delta2_gt_c1_sq_mul_c4 p hp) h₆ hR.le ω hω

theorem no_imag_root_of_D0Plus_nonneg (p : Params) (hp : AllPositive p) (h₆ : 0 ≤ c6 p)
    (hD : 0 ≤ D0Plus p) (ω : ℝ) (hω : ω ≠ 0) :
    charPolyComplex p (Complex.I * ω) ≠ 0 := by
  have hR := (R_uPlus_ge_of_D0Plus_nonneg p hp hD).1
  exact no_imag_root_of_R_uPlus_ge_N6_aux p hp (c3_mul_delta2_gt_c1_sq_mul_c4 p hp)
    h₆ ((sub_nonneg.mp h₆).trans hR) ω hω

theorem R_uPlus_bounds_of_D0Plus_nonneg (p : Params) (hp : AllPositive p)
    (h₆ : 0 ≤ c6 p) (hD : 0 ≤ D0Plus p) :
    N6 p ≤ P6 p ∧ P6 p ≤ R p (uPlus p) ∧
      (0 < c6 p ∨ 0 < D0Plus p → N6 p < R p (uPlus p)) := by
  obtain ⟨hR, hRstrict⟩ := R_uPlus_ge_of_D0Plus_nonneg p hp hD
  have hN : N6 p ≤ P6 p := sub_nonneg.mp h₆
  refine ⟨hN, hR, ?_⟩
  rintro (h₆' | hD')
  · exact (sub_pos.mp h₆').trans_le hR
  · exact hN.trans_lt (hRstrict hD')

theorem no_imag_eigenvalue_of_D0Plus_nonneg (p : Params) (hp : AllPositive p)
    (h₆ : 0 ≤ c6 p) (hD : 0 ≤ D0Plus p) (ω : ℝ) (hω : ω ≠ 0) :
    ¬ Module.End.HasEigenvalue ((G_red p).map Complex.ofReal).toLin' (Complex.I * ω) := by
  intro h
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp h
  rw [Matrix.charpoly_toLin', Polynomial.IsRoot] at hroot
  apply no_imag_root_of_D0Plus_nonneg p hp h₆ hD ω hω
  rw [charPolyComplex_eq_eval₂, ← Polynomial.eval_map, ← Matrix.charpoly_map]
  exact hroot

theorem hurwitz_of_hybrid_along_v6_homotopy (p : Params) (hp : AllPositive p) (h₆ : 0 < c6 p)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, N6 (scaleV6 p t) < R (scaleV6 p t) (uPlus (scaleV6 p t))) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0 := by
  apply homotopy_preserves_hurwitz p hp
  intro t ht s hs hroot
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · subst t
    exact (vassena_v6_zero_hurwitz_stable (scaleV6 p 0) (zero_mul _)
      (scaleV6_boundary_positive p hp) s hroot).ne hs
  · have hc := c6_scaleV6_pos p hp h₆ ht
    have he : s = Complex.I * (s.im : ℂ) := by
      apply Complex.ext <;> simp [hs, Complex.mul_re]
    by_cases hω : s.im = 0
    · have hz : s = 0 := Complex.ext (by simpa using hs) (by simpa using hω)
      rw [hz, charPoly_eq_coefficients] at hroot
      simp at hroot
      exact hc.ne' hroot
    · rw [he] at hroot
      exact no_imag_root_of_R_uPlus_gt_N6 (scaleV6 p t) (scaleV6_allPositive p hp hpos)
        hc.le (hR t ⟨hpos, ht.2⟩) s.im hω hroot

end Conjectures.EnzymeCRNT.VassenaReduction16D
