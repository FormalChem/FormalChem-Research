module

public import FormalChemResearch.EnzymeCRNT.Coefficients

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Polynomial
open scoped ComplexConjugate

def factors (l : Multiset ℂ) (s : ℂ) := (l.map (s - ·)).prod

theorem factors_cons (a : ℂ) (l : Multiset ℂ) (s : ℂ) :
    factors (a ::ₘ l) s = (s-a)*factors l s := by simp [factors]

theorem reflected_norm {l : Multiset ℂ} {s : ℂ}
    (hs : 0 < s.re) (h : ∀ a ∈ l, (a : ℂ).re < 0) :
    0 < ‖factors l s‖ ∧ ‖factors l (-conj s)‖ ≤ ‖factors l s‖ ∧
    (l ≠ 0 → ‖factors l (-conj s)‖ < ‖factors l s‖) := by
  induction l using Multiset.induction_on with
  | empty => simp [factors]
  | cons a l ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    obtain ⟨hp,hle,_⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have he : ‖-conj s-a‖ < ‖s-a‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
      nlinarith [mul_neg_of_pos_of_neg hs ha]
    rw [factors_cons,factors_cons,norm_mul,norm_mul]
    have hh := (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right he hp)
    exact ⟨(mul_pos ((norm_nonneg _).trans_lt he) hp),hh.le,fun _ => hh⟩

theorem factors_deriv {l : Multiset ℂ} {s : ℂ}
    (hs : s.re = 0) (h : ∀ a ∈ l, (a : ℂ).re < 0) :
    ∃ w, HasDerivAt (factors l) w s ∧ factors l s ≠ 0 ∧ 0 ≤ dot w (factors l s) ∧
      (l ≠ 0 → 0 < dot w (factors l s)) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [show factors 0 = fun _ => 1 by funext; simp [factors]]
    exact ⟨0,hasDerivAt_const s (1 : ℂ),by simp [dot]⟩
  | cons a l ih =>
    obtain ⟨w,hd,hne,hp,_⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha : 0 < (s-a).re := by
      rw [Complex.sub_re,hs]
      exact sub_pos.mpr (h a (Multiset.mem_cons_self _ _))
    have hn : s-a ≠ 0 := by intro e; simp [e] at ha
    have eq (x y w : ℂ) : dot (y+x*w) (x*y) =
        Complex.normSq y*x.re + Complex.normSq x*dot w y := by
      simp only [dot,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      ring
    have he : 0 < dot (factors l s + (s-a)*w) ((s-a)*factors l s) := by
      rw [eq]
      exact add_pos_of_pos_of_nonneg (mul_pos (Complex.normSq_pos.mpr hne) ha)
        (mul_nonneg (Complex.normSq_nonneg _) hp)
    refine ⟨factors l s + (s-a)*w,?_,?_⟩
    · simpa only [one_mul,show factors (a ::ₘ l) = fun z => (z-a)*factors l z from
        funext (factors_cons a l)] using (((hasDerivAt_id' s).sub_const a).fun_mul hd)
    · rw [factors_cons]
      exact ⟨mul_ne_zero hn hne,he.le,fun _ => he⟩

namespace Sextic

def Stable (c : Sextic) := ∀ z : ℂ, 0 ≤ z.re → c.eval z ≠ 0

def poly (c : Sextic) : ℂ[X] := X^6 + (C (c.c₁ : ℂ)*X^5 + C (c.c₂ : ℂ)*X^4 +
  C (c.c₃ : ℂ)*X^3 + C (c.c₄ : ℂ)*X^2 + C (c.p₅ : ℂ)*X + C (c.p₆ : ℂ))

theorem factorization {c : Sextic} (h : c.Stable) :
    ∃ l : Multiset ℂ, c.eval = factors l ∧ l ≠ 0 ∧ ∀ a ∈ l, (a : ℂ).re < 0 := by
  have hm : c.poly.Monic := by unfold poly; apply monic_X_pow_add; compute_degree!
  have hn : c.poly.natDegree = 6 := by unfold poly; compute_degree!
  have he (z : ℂ) : c.eval z = c.poly.eval z := by simp [poly,eval]; ring
  have hs : c.poly.Splits := IsAlgClosed.splits _
  refine ⟨c.poly.roots,funext fun z => (he z).trans (hs.eval_eq_prod_roots_of_monic hm z),?_,?_⟩
  · intro e
    rw [hs.natDegree_eq_card_roots,e] at hn
    simp at hn
  · intro z hz
    by_contra! h'
    exact h z h' ((he z).trans ((mem_roots hm.ne_zero).mp hz))

theorem odd_roots {c : Sextic} (h : c.Stable) (z : ℂ)
    (hz : c.c₁*z^4 + c.c₃*z^2 + c.p₅ = 0) : z.re = 0 := by
  obtain ⟨l,he,hn,hl⟩ := factorization h
  have same : c.eval z = c.eval (-z) := by
    unfold eval
    linear_combination 2*z*hz
  have hconj (w : ℂ) : c.eval (-star w) = star (c.eval (-w)) := by
    simp [eval]
  have aux (w : ℂ) (h₁ : 0 < w.re) (h₂ : c.eval w = c.eval (-w)) : False := by
    have lt := (reflected_norm h₁ hl).2.2 hn
    rw [← he] at lt
    change ‖c.eval (-star w)‖ < ‖c.eval w‖ at lt
    rw [hconj,norm_star,← h₂] at lt
    exact lt_irrefl _ lt
  rcases lt_trichotomy z.re 0 with hp | hp | hp
  · exact (aux (-z) (by simpa using hp) (by simpa using same.symm)).elim
  · exact hp
  · exact (aux z hp same).elim

theorem discriminant_nonneg {c : Sextic} (h : c.Stable) (hc : 0 < c.c₁) :
    0 ≤ c.c₃^2-4*c.c₁*c.p₅ := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq
    ((c.c₃ : ℂ)^2 - 4*c.c₁*c.p₅) (show 0 < 2 by decide)
  have ha : (c.c₁ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((d-c.c₃)/(2*c.c₁)) (show 0 < 2 by decide)
  have hq : c.c₁*z^4 + c.c₃*z^2 + c.p₅ = 0 := by
    rw [show z^4 = (z^2)^2 by ring,hz]
    field_simp
    linear_combination hd
  have hre := odd_roots h z hq
  have him := congrArg Complex.im ((eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ha)).mp hz)
  simp [pow_two,hre] at him
  have e := congrArg Complex.re hd
  simp [pow_two,← him] at e
  nlinarith [sq_nonneg d.re]
