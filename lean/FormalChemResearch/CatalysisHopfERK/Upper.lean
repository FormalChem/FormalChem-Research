module

public import FormalChemResearch.CatalysisHopfERK.Elimination

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial Filter
namespace Curve

variable {v : Curve} {m : ℕ} {s f r : ℝ}

theorem Regular.extra (h : v.Regular m) (hf : 0 < f) (hr : 0 < r) :
    ∃ g > 0, (v.eliminant s f r).eval g = 0 ∧
      (0 ≤ v.d.eval g * (v.n r).eval g → (X - C g)^2 ∣ v.eliminant s f r) := by
  let P := v.eliminant s f r
  have p0 : 0 < P.eval 0 := by
    simp [P,eliminant,d]
    nlinarith [mul_pos (mul_pos (h.ep 0 le_rfl) hr) (h.ap 0 le_rfl)]
  have dt := h.d_top
  have pt := h.degree s f r
  have dp : 0 < v.d.degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp dt.leading.ne'),dt.degree_eq]
    exact_mod_cast (show 0 < m+1 by omega)
  have pp : 0 < P.degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp pt.leading.ne'),pt.degree_eq]
    exact_mod_cast (show 0 < m+1+1+(m+1) by omega)
  obtain ⟨t,ht,htd,htp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((v.d.tendsto_atTop_of_leadingCoeff_nonneg dp dt.leading.le).eventually_gt_atTop 0).and
     ((P.tendsto_atTop_of_leadingCoeff_nonneg pp pt.leading.le).eventually_gt_atTop 0))).exists
  let a := fun u => f*u*(v.α.eval u + v.β.eval u)
  let b := fun u => a u - v.η.eval u - s*u*v.β.eval u
  have ident (u : ℝ) : v.β.eval u * P.eval u =
      v.η.eval u * v.d.eval u ^ 2 + b u * v.d.eval u * (v.n r).eval u -
      a u * (v.n r).eval u ^ 2 := by
    simp [a,b,P,eliminant,d,n]
    ring
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  obtain ⟨g,hg,hp,alt⟩ := ghost_root v.d.eval (v.n r).eval v.η.eval a b
    (fun u => v.β.eval u * P.eval u) v.d.continuous (v.n r).continuous v.η.continuous
    ca cb ident h.ep (fun u hu => mul_pos (mul_pos hf hu) (add_pos (h.ap u hu.le) (h.bp u hu.le)))
    (by simp [a]) (by simpa [d] using h.ap 0 le_rfl) (mul_pos (h.bp 0 le_rfl) p0)
    ht htd (mul_pos (h.bp t ht.le) htp)
  refine ⟨g,hg,(mul_eq_zero.mp hp).resolve_left (h.bp g hg.le).ne',fun hsign => ?_⟩
  obtain ⟨hd,hn⟩ := alt.resolve_left (not_lt.mpr hsign)
  have hgr : g = r := by
    simp [d] at hd
    simp [n] at hn
    exact mul_right_cancel₀ (h.bp g hg.le).ne' (by linarith)
  have dd := dvd_iff_isRoot.mpr (show v.d.IsRoot g from hd)
  have dn := dvd_iff_isRoot.mpr (show (v.n r).IsRoot g from hn)
  subst g
  unfold eliminant
  rw [pow_two]
  exact dvd_sub (dvd_add (mul_dvd_mul (dvd_mul_left _ _) dd)
    (mul_dvd_mul (dvd_mul_left _ _) dn)) (mul_dvd_mul (dvd_mul_of_dvd_right dd _) dn)

theorem Regular.count (h : v.Regular m) (hf : 0 < f) (hr : 0 < r)
    (T : Finset ℝ) (ht : ∀ u ∈ T, 0 < u ∧ (v.eliminant s f r).eval u = 0 ∧
      0 ≤ v.d.eval u * (v.n r).eval u) : T.card ≤ 2*m+1 := by
  have top := h.degree s f r
  have p0 : 0 < (v.eliminant s f r).eval 0 := by
    simp [eliminant,d]
    nlinarith [mul_pos (mul_pos (h.ep 0 le_rfl) hr) (h.ap 0 le_rfl)]
  obtain ⟨l,hl,pl⟩ := negative_root p0 top.leading (by rw [top.degree_eq]; exact ⟨m+1,by omega⟩)
  obtain ⟨g,hg,pg,hg'⟩ := h.extra (s := s) hf hr
  have bound := count_physical (leadingCoeff_ne_zero.mp top.leading.ne') hl hg pl pg T
    (fun x hx => ⟨(ht x hx).1,(ht x hx).2.1⟩) (fun hx => hg' (ht g hx).2.2)
  rw [top.degree_eq] at bound
  omega

end Curve

end CatalysisHopfERK.ERK
