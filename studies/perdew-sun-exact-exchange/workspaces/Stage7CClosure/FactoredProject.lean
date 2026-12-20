import Stage7CClosure.FactoredCoefficients
import Stage7CClosure.FactoredJet

noncomputable section
namespace Stage7C.Factored
open Signed PerdewSunSchurPSD6
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def basisE (s : ℝ) (i : Fin 8) (k : Fin 7) :=
  s * (rateE i*s^2)^k.val * Real.exp (-(rateE i*s^2)) * s6Pi32 (rateE i)
def basisY (s : ℝ) (i : Fin 14) :=
  Real.exp (-(rateY i*s)) * ((rateY i)^2/(4*Real.pi))

variable {u v t : ℝ} {U : Jet} {w : Table} {p : Cache}

theorem cached {δ x y : ℝ} {i : ℕ} {J : Jet} (h : Models δ J x y) (g : fits p i J = true) :
    Models δ (readJ p i J) x y := by
  rw [fits,Bool.and_eq_true] at g
  obtain ⟨d,hd,e⟩ := h.slope
  exact ⟨inside_has g.1 h.base,h.left,h.full,d,inside_has g.2 hd,e⟩

theorem e_model (h : Models (u-v) U v u) (i : Fin 8) (k : Fin 7) :
    Models (u-v) (eBasis U i.val k.val) (basisE v i k) (basisE u i k) := by
  have hp : Has (pVal i.val) (rateE i) := by
    unfold pVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateE,val,unit]; ring
  have hx := (h.mul h).times hp
  rw [← sq,← sq,mul_comm (v^2),mul_comm (u^2)] at hx
  have hh : Has (point (unit/2:ℕ)) (1/2) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]
  have h0 : 0 < rateE i := certificate.p_pos i
  have he := (hx.times hh).decay (by positivity) (by positivity)
  have hz := (((h.mul (hx.pow k.val)).mul he).mul he).times (pref_has i)
  have eq (s : ℝ) : s * (rateE i*s^2)^k.val *
      Real.exp (-(rateE i*s^2 * (1/2))) * Real.exp (-(rateE i*s^2 * (1/2))) *
      s6Pi32 (rateE i) = basisE s i k := by
    rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
      show -(rateE i*s^2 * (1/2)) + -(rateE i*s^2 * (1/2)) = -(rateE i*s^2) by ring]
    rfl
  rw [eq,eq] at hz
  exact hz

theorem y_model (h : Models (u-v) U v u) (hv : 0 ≤ v) (hu : 0 ≤ u) (i : Fin 14) :
    Models (u-v) (yBasis U i.val) (basisY v i) (basisY u i) := by
  have hy : Has (yVal i.val) (rateY i) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]; ring
  have h0 : 0 < rateY i := certificate.y_pos i
  have hx := h.times hy
  rw [mul_comm v,mul_comm u] at hx
  exact (hx.decay (by positivity) (by positivity)).times (yuk_pref_has i)

def contraction (C : Fin 8 → Fin 7 → ℕ → ℝ) (D : Fin 14 → ℕ → ℝ) (s : ℝ) (j : ℕ) :=
  (∑ i, ∑ k, basisE s i k * C i k j) + ∑ i, basisY s i * D i j

theorem contraction_eq {n : ℕ} {x : ℝ} {C : Fin 8 → Fin 7 → ℕ → ℝ} {D : Fin 14 → ℕ → ℝ}
    (hc : ∀ i k, combined gaussian (7*i.val+k.val) t =
      ∑ j : Fin n, C i k j.val * x^j.val)
    (hd : ∀ i, combined yukawa i.val t = ∑ j : Fin n, D i j.val * x^j.val)
    (ht : 0 < t) (hu : 0 < u) :
    t*u*complexDirectCol certificate t u =
      ∑ j : Fin n, contraction C D u j.val * x^j.val := by
  rw [scaled_direct ht hu]
  simp only [contraction,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    simp only [radial,hc,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    unfold basisE; ring
  · conv_rhs => rw [Finset.sum_comm]
    simp only [screened,hd,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold basisY; ring

theorem unscale {r : Coeff} {i j : ℕ} {x : ℝ} (h : Has (coeff r i j) x) :
    Has (coeff r i 0) (x / (↑(64^j : ℕ) : ℝ)) := by
  have hp : (0:ℝ) < ↑(64^j : ℕ) := by positivity
  simp only [Has,le_div_iff₀ hp,div_le_iff₀ hp]
  simp only [Has,coeff,Range.scale,val] at h ⊢
  push_cast at h ⊢
  constructor
  · convert h.1 using 1; ring
  · convert h.2 using 1; ring

theorem rescale {δ a b : ℝ} {J : Jet} {n : ℕ} (hn : 0 < (n:ℝ))
    (h : Models δ J (a/n) (b/n)) : Models δ (J.scale n) a b := by
  have he := h.base.scale n
  have hf := h.left.scale n
  have hg := h.full.scale n
  rw [div_mul_cancel₀ _ hn.ne'] at he hf hg
  obtain ⟨d,hd,e⟩ := h.slope
  refine ⟨he,hf,hg,_,hd.scale n,?_⟩
  have H := congrArg (fun z : ℝ => z*n) e
  rw [add_mul,div_mul_cancel₀ _ hn.ne',div_mul_cancel₀ _ hn.ne',mul_assoc] at H
  exact H

theorem projection (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    (hp : valid p U = true) (h : Models (u-v) U v u) (ht : 0 < t) (hu : 0 < u) (hv : 0 ≤ v) :
    ∃ A B : ℕ → ℝ, (∀ j, j < w.rows.length → Models (u-v) (project w p U j) (A j) (B j)) ∧
      t*u*complexDirectCol certificate t u =
        ∑ j : Fin w.rows.length, B j.val * displacement w.m t ^ j.val := by
  choose C hc he using (fun (i : Fin 8) (k : Fin 7) =>
    approximation hw hd gaussian_freq (7*i.val+k.val))
  choose D hy hy' using (fun (i : Fin 14) => approximation hw hd yukawa_freq i.val)
  refine ⟨contraction C D v,contraction C D u,?_,contraction_eq he hy' ht hu⟩
  intro j hj
  rw [Table.ok,Bool.and_eq_true] at hw
  have hr := row_at hw.2 j hj
  rw [zero_add,rowOK,Bool.and_eq_true] at hr
  rw [valid,Bool.and_eq_true] at hp
  unfold project contraction
  apply rescale (by positivity)
  simp only [add_div,Finset.sum_div,mul_div_assoc]
  refine Models.add (sum_models fun i => sum_models fun k => ?_) (sum_models fun i => ?_)
  · exact (cached (e_model h i k) (each_lt (each_lt hp.1 i.isLt) k.isLt)).times
      (unscale (inside_has (each_lt hr.1 (show 7*i.val+k.val < 56 by omega)) (hc i k j hj)))
  · exact (cached (y_model h hv hu.le i) (each_lt hp.2 i.isLt)).times
      (unscale (inside_has (each_lt hr.2 i.isLt) (hy i j hj)))

end Stage7C.Factored
