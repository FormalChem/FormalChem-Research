import Stage7CClosure.FullPhase
import Stage7CClosure.SeparableBernstein

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD6 Signed Factored
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {w : Table} {h : Caps} {a b c d q : ℕ} {t u : ℝ}

/-- The left boundary is zero and the contact lies after all finite rates. -/
def edge (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if h : i < 14 then shape u (some ⟨i,h⟩) else 1

theorem edge_fin (u : ℝ) (i : YI) : edge u (i.val+1) = shape u (some i) := by
  simp only [edge,dite_eq_left i.isLt]

theorem rates_sorted : each (fun i => decide (yN i ≤ yN (i+1))) 13 = true := by
  decide +kernel

theorem edge_mono (hu : 0 ≤ u) (i : Fin 15) : edge u i.val ≤ edge u (i.val+1) := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero => exact shape_nonneg hu (some 0)
  | succ i =>
    simp only [edge,dite_eq_left (show i < 14 by omega)]
    split
    · have hy : (yN i : ℝ) ≤ yN (i+1) := by
        exact_mod_cast of_decide_eq_true (each_lt rates_sorted (show i < 13 by omega))
      exact sub_le_sub le_rfl (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 2^35)) hu)))
    · exact sub_le_self _ (Real.exp_pos _).le

theorem edge_has (hc : Dyad.pos c ≤ u) (hd : u ≤ Dyad.pos d)
    (hu : 0 ≤ u) (i : ℕ) : Has (yEdge c d i) (edge u i) := by
  cases i with
  | zero => exact zero_has
  | succ i =>
    by_cases hi : i < 14
    · let j : YI := ⟨i,hi⟩
      have hy : Has (yVal i) (rateY j) := by
        unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
        norm_num [j,rateY,val,unit]; ring
      rw [radius_val] at hc hd
      have hv : Has ⟨↑(c*2^111:ℕ),↑(d*2^111:ℕ)⟩ u := ⟨hc,hd⟩
      simp only [yEdge,edge,hi,↓reduceIte]
      exact unit_has.sub (decay60_has (hy.mul hv) (mul_nonneg (certificate.y_pos j).le hu))
    · simp only [yEdge,edge,hi,↓reduceIte]
      exact unit_has

/-- Discrete summation by parts keeps the sign until the cumulative
coefficients have been formed. Each radial difference is nonnegative. -/
theorem abel (t u : ℝ) :
    (∑ i : Option YI, shape u i * (yCoeff t i / (4*Real.pi))) =
    ∑ i : Fin 15, (edge u (i.val+1) - edge u i.val) * (cumulative t i.val / (4*Real.pi)) := by
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [Fintype.sum_option,Fin.sum_univ_castSucc (n := 14),Fin.sum_univ_succ (n := 14)]
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last,edge_fin,
    show edge u 15 = 1 by rfl, show edge u 0 = 0 by rfl,zero_mul,zero_add,shape,
    cumulative_last,← cumulative_step,sub_div,mul_sub,Finset.sum_sub_distrib]
  ring

def upperY (h : Caps) (u : ℝ) :=
  ∑ i : Fin 15, (edge u (i.val+1) - edge u i.val) * val (h.amplitude i.val)

theorem yuk_cap (h : Caps) (hc : Dyad.pos c ≤ u) (hd : u ≤ Dyad.pos d)
    (hu : 0 ≤ u) : Has (yukCap h c d) (upperY h u) := by
  have hh := has_sum (n := 15)
    (F := fun i => ((yEdge c d (i+1)).sub (yEdge c d i)).scale (h.amplitude i))
    (fun i => ((edge_has hc hd hu (i.val+1)).sub (edge_has hc hd hu i.val)).scale (h.amplitude i.val))
  have hs := hh.down (Nat.cast_pos.mp upos)
  refine Eq.mp (congrArg (Has _) ?_) hs
  rw [Finset.sum_div]
  simp only [upperY,val,Int.cast_natCast,mul_div_assoc]

theorem amount_le (h : Caps) (b : ℕ) (hc : Dyad.pos c ≤ u) (hd : u ≤ Dyad.pos d)
    (hu : 0 ≤ u) :
    (val b*val b)*(upperY h u + val b * Dyad.pos d * h.g) ≤ val (amount h b c d) := by
  have hv : Has (point (↑(d*2^111:ℕ) : ℤ)) (Dyad.pos d) := by rw [radius_val]; exact point_has _
  have hb := point_has (↑b)
  exact ((hb.mul hb).mul ((yuk_cap h hc hd hu).add ((hb.mul hv).scale h.g))).2

theorem short_le (hs : short b d = true) (ht : t ≤ val b) (ht0 : 0 < t)
    (hu : u ≤ Dyad.pos d) (hu0 : 0 < u) : t ≤ 1/2^17 ∧ t*u ≤ 5/8192 := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at hs
  have h1 : (b:ℝ)*2^17 ≤ unit := by exact_mod_cast hs.1
  have h2 : (b:ℝ)*d ≤ 80*unit := by exact_mod_cast hs.2
  have hp := upos
  constructor
  · refine ht.trans ?_
    rw [val,Int.cast_natCast,div_le_div_iff₀ hp (by positivity),one_mul]; exact h1
  · refine (mul_le_mul ht hu hu0.le (ht0.le.trans ht)).trans ?_
    rw [val,Int.cast_natCast,Dyad.pos]
    field_simp
    linarith only [h2]

theorem full_upper (hw : w.ok = true) (hs : safe w a b = true)
    (hh : checkCaps w h = true) (hc : short b d = true)
    (ht : val a < t) (ht' : t ≤ val b) (hu : 0 < u) (hl : Dyad.pos c ≤ u) (hu' : u ≤ Dyad.pos d) :
    t*u*complexNonDirectKernel certificate t u ≤ val (amount h b c d) := by
  have hp : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  obtain ⟨hsmall,hnear⟩ := short_le hc ht' hp hu' hu
  obtain ⟨he,hy⟩ := caps_le hw (safe_delta hs ht.le ht').2 hh
  have ha (i : Fin 15) : 0 ≤ val (h.amplitude i.val) := div_nonneg (by positivity) upos.le
  have hm : (∑ i : Option YI, shape u i * (yCoeff t i / (4*Real.pi))) ≤ upperY h u := by
    rw [abel]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hy i) (sub_nonneg.mpr (edge_mono hu.le i))
  have hv : 0 ≤ upperY h u := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (edge_mono hu.le i)) (ha i)
  rw [complexNonDirectKernel,mul_comm t,mul_assoc,mul_add,mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left (e_le hp hsmall hu hnear) hu.le)
    (y_le hp hsmall hu)).trans ?_
  refine le_trans (b := t*t*(upperY h u + t*u*h.g)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ u*t^3 by positivity),
      mul_le_mul_of_nonneg_right hm (sq_nonneg t)]
  · refine le_trans ?_ (amount_le h b hl hu' hu.le)
    have hb := hp.le.trans ht'
    exact mul_le_mul (mul_self_le_mul_self hp.le ht') (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul ht' hu' hu.le hb) (by positivity))) (by positivity)
      (mul_self_nonneg _)

theorem piece_sound {p : Piece} (hw : w.ok = true) (hs : safe w a b = true)
    (hh : checkCaps w h = true) (hc : checkPiece w h a b c q p = true)
    (ht : val a < t) (ht' : t ≤ val b)
    (hu : Dyad.pos c < u) (hu' : u ≤ Dyad.pos p.1) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  obtain ⟨r,z,idx,right,v,xs⟩ := p
  simp only [checkPiece,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hshort,hv⟩,hp⟩,hl⟩,hx⟩ := hc
  have hu0 := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hu
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hk := full_upper hw hs hh hshort ht ht' hu0 hu.le hu'
  have hn := mul_nonneg (pow_nonneg ht0.le 6) (profile_nonneg (t*u))
  have he : u * complexResidual certificate spec.alpha profile t u =
      value t u (t*u*complexOffDiagKernel certificate 1 t u) - profile u - t^6 * profile (t*u) := by
    unfold complexResidual value
    field_simp
    ring
  rw [he,complexOffDiagKernel_eq_direct_add_nondirect,mul_add (t*u) (complexDirectCol certificate t u)]
  refine (sub_le_self _ hn).trans (le_trans (sub_le_sub ?_ le_rfl)
    (leg_aux hw hs ht ht' hu hu' hv hp hl hx))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hk) (by norm_num))) (mul_self_nonneg _)

end Stage7C.Full
