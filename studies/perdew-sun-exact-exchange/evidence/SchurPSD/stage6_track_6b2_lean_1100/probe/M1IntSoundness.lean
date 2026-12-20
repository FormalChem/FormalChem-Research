import PerdewSunSchurPSD6Cert.M1IntJetReal
import PerdewSunSchurPSD6Cert.M1IntTaylor
import PerdewSunSchurPSD6Cert.M1IntEdge
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor
open MellinInterval M1IntCore

theorem anchor_multiple (a : M1IntExp.Anchor) (h : a.check = true) (k : ℕ) :
    M1IntExp.readQ a.lo ^ k ≤ Real.exp (-((k:ℝ)*(a.num/(a.den:ℝ)))) ∧
      Real.exp (-((k:ℝ)*(a.num/(a.den:ℝ)))) ≤ M1IntExp.readQ a.hi ^ k := by
  have hs := M1IntExp.anchor_sound a h
  rw [← mul_neg,Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) M1IntExp.scale_pos.le) hs.1 k,
    pow_le_pow_left₀ (Real.exp_pos _).le hs.2 k⟩

def price (u : ℝ) := profile firstKnot knots u
def claim (t u : ℝ) :=
  t^2*(t*(1-alpha*(1+t)*u)+value (allTerms witness) t u) ≤ price u+t^6*price (t*u)

theorem price_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ price x :=
  profile_nonneg ordered (by simpa [firstKnot] using hx)

def originRadius : ℝ := 1/281474976710656

theorem price_origin {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ originRadius) :
    501/1000 ≤ price u := by
  apply profile_floor ordered (show u ∈ Icc 0 originRadius from ⟨hu,hb⟩)
  · rw [show (0:ℝ) = firstKnot.x by norm_num [firstKnot],at_left ordered]
    norm_num [firstKnot]
  · norm_num [originRadius,firstKnot,knots,profile,interp]
  · intro b hk h
    norm_num [knots,List.mem_cons] at hk
    rcases hk with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      norm_num [Set.mem_Icc,originRadius] at h

theorem near_origin {t u : ℝ} (ht : 0 < t) (hb : t ≤ 1) (hu : 0 < u)
    (hr : u ≤ originRadius) : claim t u := by
  have hp := price_origin hu.le hr
  have hq := price_origin (mul_pos ht hu).le ((mul_le_of_le_one_left hu.le hb).trans hr)
  have hn := pow_le_one₀ (n:=3) ht.le hb
  have ha : 0 < alpha := by norm_num [alpha]
  have he : hermiteSum witness t u ≤ 100000007400 := by
    rw [contact_split ht]
    linarith [direct_global u,scaled_global ht u]
  have hf : 2*u*hermiteSum witness t u ≤ 1/1000 := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*u)).trans
    norm_num [originRadius] at hr
    linarith
  have hv := mul_le_of_le_one_right ht.le
    (sub_le_self (1:ℝ) (show 0 ≤ alpha*(1+t)*u by positivity))
  unfold claim
  rw [allTerms_value witness (fun _ => rfl) ht]
  refine (mul_le_mul_of_nonneg_left (add_le_add hv hf) (sq_nonneg _)).trans ?_
  linarith only [sq_nonneg (t^3-1),pow_nonneg ht.le 6,pow_le_one₀ (n:=2) ht.le hb,hp,
    mul_le_mul_of_nonneg_left hq (pow_nonneg ht.le 6)]

theorem by_relative {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hl : 16 ≤ u)
    (h : 1/u+2*(scaled t u/t) ≤ alpha*(1+t)) : claim t u := by
  unfold claim
  rw [← base_radial witness (fun _ => rfl) ht u alpha]
  apply large_tail ht hu _ (price_nn hu.le) (price_nn (mul_pos ht hu).le)
  rw [zero_div,add_zero,contact_split ht]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_of_nonpos_left (direct_tail_16 hl)) ht.le) (by norm_num))) h

theorem outer_radial {t u : ℝ} (ht : 0 < t) (hu : 58 ≤ u) : claim t u :=
  by_relative ht (by linarith) (by linarith) (scaled_tail_58 ht hu)

theorem outer_scale {t u : ℝ} (ht : 0 < t) (hd : t ≤ axis) (hu : 0 < u) : claim t u := by
  rcases le_total u 16 with h|h
  · have hv := axis_bound ht hd (show u ∈ Ioc (0:ℝ) 16 from ⟨hu,h⟩)
    have hf := axis_floor (show u ∈ Ioc (0:ℝ) 16 from ⟨hu,h⟩)
    unfold claim
    rw [allTerms_value witness (fun _ => rfl) ht]
    exact (mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hd 2) (by norm_num :
      (0:ℝ) ≤ 1000000)).trans (hf.trans (le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg ht.le _) (price_nn (mul_pos ht hu).le)))))
  apply by_relative ht hu h
  have h₁ : 100000000000*t^2 ≤ 1/1000 := by
    have hh := pow_le_pow_left₀ ht.le hd 2
    norm_num [axis] at hh
    linarith
  have h₂ : scaled t u / t ≤ 1/1000 := by
    rw [div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le,scaled_global ht u]
  have h₃ : 1/u ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) h
  unfold alpha
  linarith

theorem tensor_panel {t u x y X Y a b c d D K C M : ℝ} {n w : ℕ}
    {T z p : MatrixZ} (hx : positiveColumns X w T) (hy : positiveColumns Y w T)
    (hc : certified w T z p = true) (hC : 0 < C)
    (ht : t+x ∈ Icc a b) (hu : u+y ∈ Icc c d) (ha : 0 ≤ a) (hc' : 0 ≤ c)
    (hl : D ≤ price c) (hr : D ≤ price d)
    (hk : ∀ q ∈ knots, q.x ∈ Icc c d → D ≤ q.h)
    (hL : K ≤ price (a*c)) (hR : K ≤ price (b*d))
    (hK : ∀ q ∈ knots, q.x ∈ Icc (a*c) (b*d) → K ≤ q.h) (hn : 0 ≤ K)
    (ht' : ∀ s ∈ Icc (0:ℝ) 1, 0 < t+s*x) (hu' : ∀ s ∈ Icc (0:ℝ) 1, 0 < u+s*y)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, along t u x y (n+1) (allTerms witness) s ≤ M)
    (he : evalTensor X Y p = C * (D+a^6*K-b^2*((t+x)*(1-alpha*(1+(t+x))*(u+y))+
      (moving (fun j => along t u x y j (allTerms witness)) n 0 + M/(n+1).factorial)))) :
    claim (t+x) (u+y) := by
  have hv := tensor_sound hx hy hc
  rw [he] at hv
  have h₀ := sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hC)
  have ht₀ := ha.trans ht.1
  have hu₀ := hc'.trans hu.1
  have hh := two_floors ordered ht₀ ht ha hu hc' hl hr hk hL hR hK hn
  have h₁ := high_degree_upper (allTerms witness) t u x y n M ht' hu' hm
  unfold claim
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (sq_nonneg (t+x))).trans ?_
  rcases le_total 0 ((t+x)*(1-alpha*(1+(t+x))*(u+y))+
    (moving (fun j => along t u x y j (allTerms witness)) n 0+M/(n+1).factorial)) with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ ht.2 2) h).trans (h₀.trans hh)
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans
    (add_nonneg (price_nn hu₀) (mul_nonneg (pow_nonneg ht₀ _) (price_nn (mul_nonneg ht₀ hu₀))))

def InteriorBound : Prop := ∀ t ∈ Ioc axis 1, ∀ u ∈ Ioo originRadius 58, claim t u

theorem reduced_of_interior (h : InteriorBound) :
    MellinReducedOK witness alpha (fun u => price u/u) := by
  refine witness_reduced (fun t ht u hu => scaled_tail
    (lt_of_lt_of_le (by norm_num [delta]) ht.1) hu) ?_
  intro t ht u hu
  have h₀ : 0 < t := lt_of_lt_of_le (by norm_num [delta]) ht.1
  rcases le_or_gt t axis with h₁|h₁
  · exact outer_scale h₀ h₁ hu.1
  rcases le_or_gt 58 u with h₂|h₂
  · exact outer_radial h₀ h₂
  rcases le_or_gt u originRadius with h₃|h₃
  · exact near_origin h₀ ht.2 hu.1 h₃
  exact h t ⟨h₁,ht.2⟩ u ⟨h₃,h₂⟩

theorem exact_target : alpha + c0 witness +
    4*Real.pi*(∫ u in Ioi (0:ℝ), u^2*(price u/u)) ≤ 10999/10000 :=
  budget_ok.trans margin.le

theorem finite_of_interior (h : InteriorBound) {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤
    ENNReal.ofReal (10999/10000 : ℝ) * extendedDensityMoment γ := by
  have hf : firstKnot.x = 0 := by norm_num [firstKnot]
  exact (m1_mellin_contact_bound_ennreal γ witness (by norm_num [alpha] : 0 < alpha)
    (majorant_nonneg ordered hf) (majorant_moment ordered hf).1 (reduced_of_interior h)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal exact_target) zero_le)

theorem countable_of_interior (h : InteriorBound) (γ : CountableFiniteTraceRDM) :
    countableExchangeMagnitude γ ≤
    ENNReal.ofReal (10999/10000 : ℝ) * countableDensityMoment γ := by
  have hf : firstKnot.x = 0 := by norm_num [firstKnot]
  exact (m1_mellin_contact_bound_countable_trace γ witness (by norm_num [alpha] : 0 < alpha)
    (majorant_nonneg ordered hf) (majorant_moment ordered hf).1 (reduced_of_interior h)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal exact_target) zero_le)

end PerdewSunSchurPSD6Cert.HermiteTaylor
