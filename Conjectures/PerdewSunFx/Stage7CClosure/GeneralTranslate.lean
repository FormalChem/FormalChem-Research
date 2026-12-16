import Stage7CClosure.GeneralEval
import Stage7CClosure.FactoredProducts

noncomputable section
namespace Stage7C.General
open Signed Factored PerdewSunSchurPSD6
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {code : ℕ} {w : Table} {p : Cache} {U : Jet} {t u v : ℝ}

def moved (r : ℕ) (a : Fin 7 → ℝ) (k : Fin 7) :=
  if r = 0 then a k else ∑ l : Fin 7, a l * multiplier r k.val l.val

theorem binomial (r : ℕ) (x : ℝ) (l : Fin 7) :
    (∑ k : Fin 7, (x-r)^k.val * (multiplier r k.val l.val : ℝ)) = x^l.val := by
  have h := add_pow (x-(r:ℝ)) (r:ℝ) l.val
  rw [sub_add_cancel] at h
  rw [← Finset.sum_range (fun k => (x-r)^k * (multiplier r k l.val : ℝ)),← Finset.sum_subset
    (Finset.range_mono (show l.val+1 ≤ 7 by omega)) (by
      intro k _ hk
      have hn : l.val < k := by simp only [Finset.mem_range] at hk; omega
      simp [multiplier,Nat.choose_eq_zero_of_lt hn])]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  simp only [multiplier,Nat.cast_mul,Nat.cast_pow]
  ring

theorem regroup (x : ℝ) (r : ℕ) (a : Fin 7 → ℝ) :
    (∑ k : Fin 7, (x-r)^k.val * moved r a k) = ∑ l : Fin 7, x^l.val * a l := by
  by_cases h : r = 0
  · simp [h,moved]
  simp only [moved,h,↓reduceIte,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← binomial r x l,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def centered (code : ℕ) (u : ℝ) (i : Fin 8) (k : Fin 7) :=
  u * (rateE i*u^2 - pivot code i.val)^k.val * Real.exp (-(rateE i*u^2)) * s6Pi32 (rateE i)

theorem center_eq (code : ℕ) (s : ℝ) (i : Fin 8) (a : Fin 7 → ℝ) :
    (∑ k, basisE s i k * a k) = ∑ k, centered code s i k * moved (pivot code i.val) a k := by
  have h := congrArg (fun y => s*y*Real.exp (-(rateE i*s^2))*s6Pi32 (rateE i))
    (regroup (rateE i*s^2) (pivot code i.val) a).symm
  simp only [Finset.mul_sum,Finset.sum_mul] at h
  unfold basisE centered
  convert h using 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem basis_model (h : Models (u-v) U v u) (i : Fin 8) (k : Fin 7) :
    Models (u-v) (basis code U i.val k.val) (centered code v i k) (centered code u i k) := by
  have hp : Has (pVal i.val) (rateE i) := by
    unfold pVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateE,val,unit]; ring
  have hx := (h.mul h).times hp
  rw [← sq,← sq,mul_comm (v^2),mul_comm (u^2)] at hx
  have hh : Has (point (unit/2:ℕ)) (1/2) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]
  have hr (r : ℕ) : Has (point (↑(r*unit:ℕ) : ℤ)) (r:ℝ) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]
  have h0 : 0 < rateE i := certificate.p_pos i
  have he := (hx.times hh).decay (by positivity) (by positivity)
  have hs := hx.add (constant (hr (pivot code i.val)).neg)
  have hz := (((h.mul (hs.pow k.val)).mul he).mul he).times (pref_has i)
  have eq (s : ℝ) : s * (rateE i*s^2 + -(pivot code i.val:ℝ))^k.val *
      Real.exp (-(rateE i*s^2 * (1/2))) * Real.exp (-(rateE i*s^2 * (1/2))) *
      s6Pi32 (rateE i) = centered code s i k := by
    rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
      show -(rateE i*s^2 * (1/2)) + -(rateE i*s^2 * (1/2)) = -(rateE i*s^2) by ring]
    rfl
  rw [eq,eq] at hz
  exact hz

theorem translate_has {row : Coeff} {j : ℕ} {a : Fin 7 → ℝ} (i : Fin 8)
    (h : ∀ k : Fin 7, Has (coeff row (7*i.val+k.val) j) (a k)) (k : Fin 7) :
    Has (translated row code i.val k.val)
      (moved (pivot code i.val) a k / (↑(64^j : ℕ) : ℝ)) := by
  unfold translated moved
  dsimp only
  split
  · exact unscale (h k)
  · rw [Finset.sum_div]
    apply has_sum
    intro l
    rw [mul_div_right_comm]
    exact (unscale (h l)).scale _

def action (code : ℕ) (w : Table) (v : Cache) (u : Jet) (j : ℕ) : Jet :=
  ((sumJ (fun i => sumJ (fun k => (readJ v (7*i+k) (basis code u i k)).times
      (translated (w.rows[j]?.getD (0,0)) code i k)) 7) 8).add
    (sumJ (fun i => (readJ v (56+i) (yBasis u i)).times (w.entry (56+i) j)) 14)).scale (64^j)

theorem project_at (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    (hp : validAt code p U = true) (h : Models (u-v) U v u) (ht : 0 < t) (hu : 0 < u) (hv : 0 ≤ v) :
    ∃ A B : ℕ → ℝ, (∀ j, j < w.rows.length → Models (u-v) (action code w p U j) (A j) (B j)) ∧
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
  rw [validAt,Bool.and_eq_true] at hp
  unfold action contraction
  simp_rw [center_eq code _ _ (fun k => C _ k j)]
  apply rescale (by positivity)
  simp only [add_div,Finset.sum_div,mul_div_assoc]
  refine Models.add (sum_models fun i => sum_models fun k => ?_) (sum_models fun i => ?_)
  · refine (cached (basis_model h i k) (each_lt (each_lt hp.1 i.isLt) k.isLt)).times ?_
    exact translate_has i (fun l => inside_has
      (each_lt hr.1 (show 7*i.val+l.val < 56 by omega)) (hc i l j hj)) k
  · exact (cached (y_model h hv hu.le i) (each_lt hp.2 i.isLt)).times
      (unscale (inside_has (each_lt hr.2 i.isLt) (hy i j hj)))

theorem products_checked {p : Cache} {xs : List Coeff} {ys : List (Range × Range)} {i : ℕ}
    (h : productsAt code p i xs ys = true) (j : ℕ) (hj : j < xs.length) :
    inside ((inner code (xs[j]?.getD (0,0)) p.endpoint).scale (64^(i+j))) (ys[j]?.getD (point 0,point 0)).1 = true ∧
    inside ((inner code (xs[j]?.getD (0,0)) p.secant).scale (64^(i+j))) (ys[j]?.getD (point 0,point 0)).2 = true := by
  induction xs generalizing i j ys with
  | nil => simp at hj
  | cons a xs ih =>
    cases ys with
    | nil => simp [productsAt] at h
    | cons b ys =>
      simp only [productsAt,Bool.and_eq_true] at h
      cases j with
      | zero => exact h.1
      | succ j =>
        rw [show i+j.succ = i+1+j by omega]
        exact ih h.2 j (by simpa using hj)


theorem read_at (h : productsAt code p 0 w.rows p.values = true)
    (j : ℕ) (hj : j < w.rows.length) :
    inside (action code w p U j).base (p.get j).1 = true ∧
    inside (action code w p U j).slope (p.get j).2 = true := by
  have hg := products_checked h j hj
  rw [zero_add] at hg
  simp only [action,Jet.scale,Jet.add,sum_base,sum_slope,Jet.times,readJ]
  exact hg

theorem polynomial_at (hw : w.ok = true) (hd : |displacement w.m t| ≤ val w.r)
    (hp : validAt code p U = true) (h : Models (u-v) U v u) (ht : 0 < t) (hu : 0 < u) (hv : 0 ≤ v)
    (hc : productsAt code p 0 w.rows p.values = true) {X : Range} (hx : Has X (displacement w.m t)) :
    ∃ (f : ℕ → ℝ) (d : ℝ), (∀ j, j < w.rows.length → Has (p.get j).1 (f j)) ∧
      Has (horner X (fun j => (p.get j).2) 0 w.rows.length) d ∧
      t*u*PerdewSunSchurPSD6.complexDirectCol certificate t u =
        series f 0 w.rows.length (displacement w.m t) + (u-v)*d := by
  obtain ⟨A,B,hp',e⟩ := project_at hw hd hp h ht hu hv
  let J := fun j => Jet.mk (p.get j).1 (p.get j).2 (action code w p U j).full
  have hm (j : ℕ) (hj : j < w.rows.length) : Models (u-v) (J j) (A j) (B j) := by
    have hb := hp' j hj
    obtain ⟨x,hx,he⟩ := hb.slope
    have hg := read_at (U := U) hc j hj
    exact ⟨inside_has hg.1 hb.base,hb.left,hb.full,x,inside_has hg.2 hx,he⟩
  obtain ⟨d,hd',hg⟩ := diff_slope (F := J) (f := A) (g := B) hx 0 w.rows.length
    (fun j _ hj => hm j (by simpa using hj))
  refine ⟨A,d,fun j hj => (hm j hj).base,hd',e.trans ?_⟩
  simpa only [series,zero_add] using hg

end Stage7C.General
