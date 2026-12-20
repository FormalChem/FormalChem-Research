import Stage7CClosure.FactoredGrid
import Stage7CClosure.FactoredPrice

noncomputable section
namespace Stage7C.Factored
open Signed PerdewSunSchurPSD6
set_option maxHeartbeats 230000
set_option maxRecDepth 1600

variable {w : Table} {p : Cache} {a b c d g h q : ℕ} {t u v : ℝ}

theorem time_sound {U : Jet} {xs : Times} {k : ℤ} {f : ℕ → ℝ}
    (hs : (sweepT w p U h q k a b xs).all id = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : Has U.base v)
    (hf : ∀ j, j < w.rows.length → Has (p.get j).1 (f j)) :
    value t v (series f 0 w.rows.length (displacement w.m t) + val k) -
      (h:ℝ)/2^120 ≤ -(q:ℝ)/2^100 := by
  induction xs generalizing a with
  | nil =>
    simp [sweepT] at hs
    exact False.elim (ht.not_ge (hs.symm ▸ ht'))
  | cons x xs ih =>
    obtain ⟨r,right⟩ := x
    simp only [sweepT,List.all_cons,id_eq,Bool.and_eq_true] at hs
    rcases le_or_gt t (val r) with hr | hr
    · exact (sub_le_sub (at_time hs.1.1 ht hr hu hf k right).2 le_rfl).trans
        (price_sub (q := q) (h := h) (of_decide_eq_true hs.1.2) le_rfl)
    · exact ih hs.2 hr

theorem upper (hs : safe w a b = true) (hg : Dyad.StripAt g t)
    (ht : val a < t) (ht' : t ≤ val b)
    (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d) :
    u * complexResidual certificate spec.alpha profile t u ≤
      value t u (t*u*complexDirectCol certificate t u + val (charge g a b c d)) - profile u := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hp := hs.1.1.1
  have ha : 0 < Dyad.val (a*2^224) := by
    rw [lift_val,val]
    exact div_pos (by positivity) upos
  rw [← lift_val] at ht ht'
  have hu0 := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hu
  have ht0 := ha.trans ht
  have hr := Dyad.rest_le (c := Dyad.radial c) (d := Dyad.radial d) hg ha ht ht'
    (by rw [← Dyad.pos_eq]; exact hu.le) (by rw [← Dyad.pos_eq]; exact hu') hu0
  have hk : t*u*complexNonDirectKernel certificate t u ≤ val (charge g a b c d) :=
    hr.trans (round_up _)
  have hn := mul_nonneg (pow_nonneg ht0.le 6) (profile_nonneg (t*u))
  have he : u * complexResidual certificate spec.alpha profile t u =
      value t u (t*u*complexOffDiagKernel certificate 1 t u) - profile u - t^6 * profile (t*u) := by
    unfold complexResidual value
    field_simp
    ring
  rw [he,complexOffDiagKernel_eq_direct_add_nondirect,mul_add (t*u) (complexDirectCol certificate t u)]
  refine (sub_le_self _ hn).trans (sub_le_sub ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk) (by norm_num))) (mul_nonneg ht0.le ht0.le)

theorem assemble {t u v k d H Q z c : ℝ}
    (hb : value t v (k + c) - H ≤ Q)
    (hp : H + (u-v)*(t*t*(d*2 - t*(spec.alpha:ℝ)*(1+t))) ≤ z) :
    value t u (k+(u-v)*d+c) - z ≤ Q := by
  refine le_trans (sub_le_sub le_rfl hp) (le_trans (le_of_eq ?_) hb)
  unfold value
  ring

theorem leg_data {r h idx : ℕ} {right : Bool} {xs : Times}
    (hh : leg w g a b c q (r,h,idx,right,p,xs) = true) :
    valid p (argU c r right) = true ∧ products p 0 w.rows p.values = true ∧
    priced c r h idx right (slopeBound w p a b) = true ∧
    (sweepT w p (argU c r right) h q (charge g a b c r) a b xs).all id = true := by
  rw [leg,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hh
  exact hh

theorem slope_sound {δ : ℝ}
    (hT : Has ⟨a,b⟩ t)
    (hD : Has (horner (delta w.m a b) (fun j => (p.get j).2) 0 w.rows.length) δ) :
    Has (slopeBound w p a b) (t*t*(δ*2 - t*(spec.alpha:ℝ)*(1+t))) := by
  unfold slopeBound
  have he := hD.scale 2
  rw [Nat.cast_ofNat] at he
  exact (hT.mul hT).mul (he.sub ((hT.mul alpha_has).mul (unit_has.add hT)))

theorem panel_sound {U : Jet} {v : ℝ} {xs : Times} {k : ℤ}
    (hw : w.ok = true) (hs : safe w a b = true)
    (hv : valid p U = true) (hp : products p 0 w.rows p.values = true)
    (hx : (sweepT w p U h q k a b xs).all id = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu0 : 0 < u)
    (hU : Models (u-v) U v u) (hv0 : 0 ≤ v)
    (hl : ∀ δ, Has (slopeBound w p a b) δ → (h:ℝ)/2^120 + (u-v)*δ ≤ profile u) :
    value t u (t*u*complexDirectCol certificate t u + val k) - profile u ≤ -(q:ℝ)/2^100 := by
  have hd := safe_delta hs ht.le ht'
  have hT : Has ⟨a,b⟩ t := ⟨ht.le,ht'⟩
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  obtain ⟨f,d,hf,hD,eq⟩ := polynomial hw hd.2 hv hU ht0 hu0 hv0 hp hd.1
  have hb := time_sound hx ht ht' hU.base hf
  have hprice := hl _ (slope_sound (w := w) (p := p) hT hD)
  rw [eq]
  exact assemble hb hprice

theorem leg_aux {r idx : ℕ} {right : Bool} {xs : Times} {k : ℤ}
    (hw : w.ok = true) (hs : safe w a b = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos r)
    (hv : valid p (argU c r right) = true) (hc : products p 0 w.rows p.values = true)
    (hl : priced c r h idx right (slopeBound w p a b) = true)
    (hx : (sweepT w p (argU c r right) h q k a b xs).all id = true) :
    value t u (t*u*complexDirectCol certificate t u + val k) - profile u ≤ -(q:ℝ)/2^100 := by
  have hu0 := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hu
  have hU := argU_has hu hu' right
  exact panel_sound hw hs hv hc hx ht ht' hu0 hU.1 hU.2
    (fun _ hd => priced_sound hl hd hu hu')

theorem leg_sound {r idx : ℕ} {right : Bool} {xs : Times} (hw : w.ok = true) (hs : safe w a b = true)
    (hg : Dyad.StripAt g t) (hh : leg w g a b c q (r,h,idx,right,p,xs) = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos r) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  have hc := leg_data hh
  exact (upper hs hg ht ht' hu hu').trans
    (leg_aux hw hs ht ht' hu hu' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

theorem run_sound {ps : List Piece} (hw : w.ok = true) (hs : safe w a b = true)
    (hg : Dyad.StripAt g t) (hh : (run w g a b c d q ps).all id = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos d) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  induction ps generalizing c with
  | nil =>
    simp [run] at hh
    exact False.elim (hu.not_ge (hh.symm ▸ hu'))
  | cons x xs ih =>
    obtain ⟨r,y,k,d,v,ts⟩ := x
    rw [run] at hh
    have hc := Dyad.check_cons hh
    rcases le_or_gt u (Dyad.pos r) with h | h
    · exact leg_sound hw hs hg hc.1 ht ht' hu h
    · exact ih hc.2 h

end Stage7C.Factored
