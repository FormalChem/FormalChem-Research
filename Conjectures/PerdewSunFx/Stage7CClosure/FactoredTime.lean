import Stage7CClosure.FactoredProject

noncomputable section
namespace Stage7C.Factored
open Signed
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def series (f : ℕ → ℝ) (a n : ℕ) (x : ℝ) :=
  ∑ j : Fin n, f (a+j.val) * x^j.val

theorem series_succ (f : ℕ → ℝ) (a n : ℕ) (x : ℝ) :
    series f a (n+1) x = f a + x * series f (a+1) n x := by
  unfold series
  rw [Fin.sum_univ_succ,Fin.val_zero,Nat.add_zero,pow_zero,mul_one,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_succ,pow_succ,show a + 1 + j.val = a + (j.val+1) by omega]
  ring

theorem eval_models {δ x y : ℝ} {X : Jet} {F : ℕ → Range} {f : ℕ → ℝ}
    (hx : Models δ X x y) (a n : ℕ) (h : ∀ j, a ≤ j → j < a+n → Has (F j) (f j)) :
    Models δ (evalJ X F a n) (series f a n x) (series f a n y) := by
  induction n generalizing a with
  | zero => simpa [series,evalJ] using constant (δ := δ) zero_has
  | succ n ih =>
    rw [series_succ,series_succ,evalJ]
    exact (constant (h a le_rfl (by omega))).add
      (hx.mul (ih (a+1) (fun j _ _ => h j (by omega) (by omega))))

theorem diff_slope {δ x : ℝ} {X : Range} {F : ℕ → Jet} {f g : ℕ → ℝ}
    (hx : Has X x) (a n : ℕ) (h : ∀ j, a ≤ j → j < a+n → Models δ (F j) (f j) (g j)) :
    ∃ d, Has (horner X (fun j => (F j).slope) a n) d ∧
      series g a n x = series f a n x + δ*d := by
  induction n generalizing a with
  | zero => exact ⟨0,zero_has,by simp [series]⟩
  | succ n ih =>
    obtain ⟨s,hs,es⟩ := (h a le_rfl (by omega)).slope
    obtain ⟨d,hd,ed⟩ := ih (a+1) (fun j _ _ => h j (by omega) (by omega))
    refine ⟨_,hs.add (hx.mul hd),?_⟩
    rw [series_succ,series_succ,es,ed]; ring

variable {w : Table} {a b : ℕ} {t : ℝ}

theorem safe_delta (hs : safe w a b = true) (ht : val a ≤ t) (ht' : t ≤ val b) :
    Has (delta w.m a b) (displacement w.m t) ∧ |displacement w.m t| ≤ val w.r := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨ha,hab⟩,hb⟩,hr⟩ := hs
  have hp : 0 < val a := div_pos (by positivity) upos
  have hg : Has ⟨(logPos b).lo,(logPos a).hi⟩ (-Real.log t / 8) :=
    ⟨(log_has (ha.trans_le hab) hb).1.trans (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (hp.trans_le ht) ht')) (by norm_num)),
      (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp ht))
        (by norm_num)).trans (log_has ha (hab.trans hb)).2⟩
  have h : Has (delta w.m a b) (displacement w.m t) := hg.sub (point_has _)
  exact ⟨h,h.radius.trans (div_le_div_of_nonneg_right (by exact_mod_cast hr) upos.le)⟩

def value (t v k : ℝ) := t*t*(t*(1 - (spec.alpha:ℝ)*(1+t)*v) + (k*2))

theorem at_time {U : Jet} {v : ℝ} {p : Cache} {f : ℕ → ℝ}
    (hs : safe w a b = true) (ht : val a < t) (ht' : t ≤ val b)
    (hu : Has U.base v) (hf : ∀ j, j < w.rows.length → Has (p.get j).1 (f j))
    (k : ℤ) (right : Bool) :
    Has (timeBound w p U k a b right)
      (value t v (series f 0 w.rows.length (displacement w.m t) + val k)) := by
  let s := if right then b else a
  let I : Range := ⟨a,b⟩
  let x := displacement w.m (val s)
  let y := displacement w.m t
  let X := variableJ ((logPos s).sub (point w.m)) (delta w.m a b)
  let T : Jet := ⟨point s,(I.scale 8).neg,I⟩
  have hh := hs
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨ha,hab⟩,hb⟩,_⟩ := hh
  have hp : 0 < val a := div_pos (by positivity) upos
  have hI : Has I t := ⟨ht.le,ht'⟩
  have hS : Has I (val s) := by
    have h := ht.le.trans ht'
    unfold s
    split
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  have hx : Models (y-x) X x y := variable_has
    ((log_has (a := s) (by unfold s; split <;> omega)
      (by unfold s; split <;> omega)).sub (point_has _))
    (safe_delta hs hS.1 hS.2).1 (safe_delta hs ht.le ht').1
  have htj : Models (y-x) T (val s) t := by
    have he := exp_secant (x := Real.log (val s)) (y := Real.log t) (e := I)
      (by rw [Real.exp_log (hp.trans_le hS.1)]; exact hS)
      (by rw [Real.exp_log (hp.trans ht)]; exact hI)
    obtain ⟨d,hd,e⟩ := he
    rw [Real.exp_log (hp.trans_le hS.1),Real.exp_log (hp.trans ht)] at e
    refine ⟨point_has _,hS,hI,_,(hd.scale 8).neg,?_⟩
    unfold x y displacement
    push_cast; linarith only [e]
  have hk := eval_models (F := fun j => (p.get j).1) (f := f)
    hx 0 w.rows.length (fun j _ hj => hf j (by simpa using hj))
  have hb := htj.mul ((constant unit_has).add
    (((constant unit_has).add htj).times (alpha_has.mul hu).neg))
  have two : Has (point (2*unit:ℕ)) 2 := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]
  have h := ((htj.mul htj).mul (hb.add ((hk.add (constant (point_has k))).times two))).value
    (hx.full.sub hx.base)
  rw [show 1+(1+t)*-((spec.alpha:ℝ)*v) = 1 - (spec.alpha:ℝ)*(1+t)*v by ring] at h
  exact h

end Stage7C.Factored
