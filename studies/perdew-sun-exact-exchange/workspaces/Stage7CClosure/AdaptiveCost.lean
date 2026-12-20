import Stage7CClosure.AdaptivePrecise
import Stage7CClosure.AdaptivePrice
import Stage7CClosure.AdaptiveHigher

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored PerdewSunSchurPSD6 General
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {w : Table} {a b c d g h k : ℕ} {t u : ℝ}

theorem nat_val (i : ℕ) : val (↑(i*unit:ℕ):ℤ) = i := by
  rw [val,Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ upos.ne']

theorem rem_le (m : ℕ) (ht : 0 < t) (ht' : t ≤ val b) : pairLoss t m ≤ val (residualE b m).hi := by
  have hb := point_has (↑b)
  have hs := hb.mul hb
  have hh := ((hs.scale m).add ((hs.mul hs).scale 180000000000000000)).2
  simp only [Nat.cast_ofNat] at hh
  have h2 := pow_le_pow_left₀ ht.le ht' 2
  have h4 := pow_le_pow_left₀ (sq_nonneg t) h2 2
  unfold pairLoss residualE
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m),h4,hh]

theorem extra_le (h : extraOK b k g = true) (ht : 0 < t) (ht' : t ≤ val b) :
    pairLoss t 47000000000 + k ≤ g := by
  have hu := ((point_has (residualE b 47000000000).hi).add (point_has (↑(k*unit:ℕ)))).2
  rw [nat_val] at hu
  have H := rem_le 47000000000 ht ht'
  rw [Nat.cast_ofNat] at H
  exact (add_le_add H le_rfl).trans (hu.trans
    ((div_le_div_of_nonneg_right (Int.cast_le.mpr (of_decide_eq_true h)) upos.le).trans_eq (nat_val g)))

theorem offset_le (h : offsetOK b k g = true) (ht : 0 < t) (ht' : t ≤ val b) :
    pairLoss t 47000000000 + ((k:ℝ)+160) + t*541000000 ≤ g := by
  have hu := (((point_has (residualE b 47000000000).hi).add (point_has (↑((k+160)*unit:ℕ)))).add
    ((point_has (↑b)).scale 541000000)).2
  rw [nat_val,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat] at hu
  have H := rem_le 47000000000 ht ht'
  rw [Nat.cast_ofNat] at H
  exact (add_le_add (add_le_add H le_rfl) (mul_le_mul_of_nonneg_right ht'
    (by norm_num))).trans (hu.trans ((div_le_div_of_nonneg_right
      (Int.cast_le.mpr (of_decide_eq_true h)) upos.le).trans_eq (nat_val g)))

theorem domain (ht : val a < t) (ht' : t ≤ val b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) :
    Has ⟨lower a c,upper b d⟩ (t*u) := by
  have hl (v : ℕ) : 0 ≤ val v := div_nonneg (by positivity) upos.le
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  rw [radius_val] at hc hd
  exact ⟨((point_has _).mul (point_has _)).1.trans
    (mul_le_mul ht.le hc.le (hl _) ((hl _).trans ht.le)),
    (mul_le_mul ht' hd hu.le (hl _)).trans ((point_has _).mul (point_has _)).2⟩

def chargeOK (t u : ℝ) (g : ℕ) :=
  t*u*complexNonDirectKernel certificate t u ≤
    (∑ i : Option Full.YI, Full.shape u i * (Full.yCoeff t i / (4*Real.pi))) * t^2 + (g:ℝ)*(u*t^3)

theorem model_le {k y : ℕ} (hmax : t ≤ 1/5000) (ht : 0 < t) (hu : 0 < u) (he : Ebound t u k)
    (hy : Ybound t u y) (hc : pairLoss t 47000000000 + (↑(k+y:ℕ):ℝ) ≤ g) : chargeOK t u g := by
  unfold chargeOK
  rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
  refine (add_le_add (mul_le_mul_of_nonneg_left (combineE ht hmax (first_sum t u ht) he) hu.le) hy).trans ?_
  rw [Nat.cast_add] at hc
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ u*t^3 by positivity)]

theorem static_le {l r : ℕ} (hmax : t ≤ 1/5000) (ht : 0 < t) (hu : 0 < u) (ht' : t ≤ val b)
    (he : Ebound t u k) (hx : Has ⟨l,r⟩ (t*u)) (hc : checkY l r 160 = true)
    (hg : offsetOK b k g = true) : chargeOK t u g := by
  unfold chargeOK
  rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
  have hy := add_le_add (leadY hc ht hu hx) (extra_sum ht hu)
  have hk : Ybound t u (160+541000000*t) := by
    apply combineY ht hu
    push_cast at hy
    linarith only [hy]
  refine (add_le_add (mul_le_mul_of_nonneg_left (combineE ht hmax (first_sum t u ht) he) hu.le) hk).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (offset_le hg ht ht') (show 0 ≤ u*t^3 by positivity)]

theorem fine_le (h : fine a b c d g = true)
    (ht : val a < t) (ht' : t ≤ val b) (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d)
    (hm : t ≤ 1/5000) : chargeOK t u g := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have H := domain ht ht' hc hd
  have hi (n : ℕ) (h : upper b d ≤ (↑n:ℤ)) : t*u ≤ val n :=
    H.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h) upos.le)
  have hz : val ↑(0:ℕ) ≤ t*u := by simpa [val] using (mul_pos ht0 hu).le
  simp only [fine,Bool.and_eq_true,decide_eq_true_eq] at h
  have hf : FirstBound t u (slopeCost b d) := by
    rw [slopeCost]
    split
    · rename_i hh
      have hy : val ↑localBound ≤ 1/1000 := by norm_num [localBound,val,unit]
      rw [Nat.cast_ofNat]
      exact first_near ht0 hm hu ((hi _ hh).trans hy)
    · rw [Nat.cast_ofNat]
      exact first_sum t u ht0
  have he : Ebound t u (leadCost a b c d) := by
    rw [leadCost]
    split
    · rename_i hh
      exact leadE coefficients_ok origin ht0 ⟨hz,hi _ hh⟩
    split
    · rename_i hh
      exact leadE coefficients_ok gauss0 ht0 ⟨hz,hi _ hh⟩
    split
    · rename_i hh
      exact long ht0 ((div_le_div_of_nonneg_right (Int.cast_le.mpr hh) upos.le).trans H.1)
        (hi _ h.1.2)
    · exact wide ht0 hu (hi _ h.1.2)
  have hy := precise_le h.1.1 ht ht' hc hd
  have hr := (((point_has (residualE b (slopeCost b d)).hi).add
    (point_has (↑(leadCost a b c d*unit:ℕ)))).add (point_has (preciseY a b c d))).2
  rw [nat_val] at hr
  have hk := (add_le_add (add_le_add (rem_le (slopeCost b d) ht0 ht') le_rfl) le_rfl).trans
    (hr.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) upos.le).trans_eq (nat_val g)))
  unfold chargeOK
  rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
  refine (add_le_add (mul_le_mul_of_nonneg_left (combineE ht0 hm hf he) hu.le) hy).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ u*t^3 by positivity)]

theorem higher_le {s : Slice w} (h : higher s d = true)
    (ht : val s.win.a < t) (ht' : t ≤ val s.win.b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) : chargeOK t u s.g := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  let b := s.win.b
  let v := upper b d
  let k : ℕ := if v ≤ (↑large:ℤ) then 760 else 53900
  let y : ℤ := if 0 < s.x && v ≤ (↑s.x:ℤ) then (s.y*unit:ℤ)
    else (25700*unit:ℤ) + (↑b:ℤ)*541000000
  have hi (n : ℕ) (hn : v ≤ (n:ℤ)) : t*u ≤ val n :=
    (domain ht ht' hc hd).2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hn) upos.le)
  rw [higher,Bool.and_eq_true,decide_eq_true_eq] at h
  have htMax : t ≤ 1/900 := by
    refine ht'.trans ?_
    rw [val,Int.cast_natCast,div_le_div_iff₀ upos (by positivity),one_mul]
    exact_mod_cast h.1
  have hr : higherLoss t ≤ val (higherCost b).hi := by
    have hx := (point_has (↑b)).mul (point_has (↑b))
    have hz := ((hx.scale 47000000000).add ((hx.mul hx).scale 68000000000000000)).2
    simp only [Nat.cast_ofNat] at hz
    have h₂ : t^2 ≤ val b ^ 2 := pow_le_pow_left₀ ht0.le ht' 2
    have h₄ := pow_le_pow_left₀ (sq_nonneg t) h₂ 2
    refine le_trans ?_ hz
    unfold higherLoss
    linarith only [h₂,h₄]
  have he : Ebound t u k := by
    unfold k
    split
    · rename_i hv
      exact wide ht0 hu (hi _ hv)
    · simpa only [Ebound,Nat.cast_ofNat] using leading_bound ht0 u
  have hy : Ybound t u (val y) := by
    unfold y
    split
    · rename_i hy
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hy
      have hp := s.paid
      simp only [Bool.or_eq_true,beq_iff_eq] at hp
      rw [← Int.natCast_mul,nat_val]
      exact control_le (hp.resolve_left hy.1.ne') ht ht' hu (hi _ hy.2)
    · unfold Ybound
      refine (y_le_all ht0 hu).trans ?_
      have ha : val ((25700*unit:ℤ) + (↑b:ℤ)*541000000) =
          25700 + val b * 541000000 := by
        norm_num [val,unit]; ring
      rw [ha]
      have hb : t ≤ val b := ht'
      linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ u*t^3 by positivity)]
  have hq : (higherCost b).hi + (↑(k*unit:ℕ):ℤ) + y ≤ (↑(s.g*unit:ℕ):ℤ) := by
    unfold k
    push_cast
    exact of_decide_eq_true h.2
  have hz := (((point_has (higherCost b).hi).add (point_has (↑(k*unit:ℕ)))).add (point_has y)).2
  rw [nat_val] at hz
  have hg := hz.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hq) upos.le).trans_eq
    (nat_val s.g))
  have hh : k + higherLoss t + val y ≤ s.g := by linarith only [hg,hr]
  unfold chargeOK
  rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
  refine (add_le_add (mul_le_mul_of_nonneg_left (higher_hermite ht0 htMax he) hu.le) hy).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ u*t^3 by positivity)]

theorem cost_le {s : Slice w} (h : admissible s c d = true)
    (ht : val s.win.a < t) (ht' : t ≤ val s.win.b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) : chargeOK t u s.g := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have H := domain ht ht' hc hd
  have lo (n : ℕ) (h : (↑n:ℤ) ≤ lower s.win.a c) : val n ≤ t*u :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr h) upos.le).trans H.1
  have hi (n : ℕ) (h : upper s.win.b d ≤ (↑n:ℤ)) : t*u ≤ val n :=
    H.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h) upos.le)
  rw [admissible,Bool.or_eq_true] at h
  rcases h with h | h
  case inr => exact higher_le h ht ht' hc hd
  rw [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  rcases h with h|h
  · unfold chargeOK
    rw [complexNonDirectKernel,mul_comm t u,mul_assoc u t,mul_add t,mul_add u]
    refine (add_le_add (mul_le_mul_of_nonneg_left (e_le_all ht0 u) hu.le)
      (y_le_all ht0 hu)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (lift_le h ht0 ht') (show 0 ≤ u*t^3 by positivity)]
  have hmax : t ≤ 1/5000 := by
    refine ht'.trans ?_
    rw [val,Int.cast_natCast,div_le_div_iff₀ upos (by positivity),one_mul]
    exact_mod_cast h.1
  have h := h.2
  rcases h with h|h
  case inr =>
    unfold same at h
    split at h
    · contradiction
    · rename_i p hp
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact fine_le p.ok ht ht' hc hd hmax

  simp only [coarse,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨⟨hl,hr⟩,h⟩|⟨⟨hl,hr⟩,h⟩)|⟨⟨hx,hr⟩,h⟩
  · exact static_le hmax ht0 hu ht' (leadE coefficients_ok gauss1 ht0 ⟨lo _ hl,hi _ hr⟩)
      ⟨lo _ hl,hi _ (hr.trans (by decide +kernel : (↑nearHi:ℤ) ≤ ↑farHi))⟩ screen h
  · have he : Ebound t u 400 := by
      rcases le_total (t*u) (val nearHi) with hv|hv
      · exact leadE coefficients_ok gauss2 ht0 ⟨lo _ hl,hv⟩
      · exact leadE coefficients_ok gauss3 ht0 ⟨(div_le_div_of_nonneg_right
          (Int.cast_le.mpr (by decide +kernel :
            (↑(42*unit/1000:ℕ):ℤ) ≤ ↑nearHi)) upos.le).trans hv,hi _ hr⟩
    exact static_le hmax ht0 hu ht' he ⟨lo _ ((by decide +kernel :
      (↑nearLo:ℤ) ≤ ↑farLo).trans hl),hi _ hr⟩ screen h
  · have hp := s.paid
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    have hy := control_le (hp.resolve_left hx.ne') ht ht' hu (hi _ hr)
    rcases h with ⟨hu',h⟩|⟨hu',h⟩
    · have he : Ebound t u 230 := leadE coefficients_ok gauss0 ht0
        ⟨by simpa [val] using (mul_pos ht0 hu).le,hi _ hu'⟩
      exact model_le hmax ht0 hu he hy (extra_le h ht0 ht')
    · exact model_le hmax ht0 hu (wide ht0 hu (hi _ hu')) hy (extra_le h ht0 ht')

theorem fee_le {s : Slice w} (hw : w.ok = true) (hg : admissible s c d = true)
    (ht : val s.win.a < t) (ht' : t ≤ val s.win.b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) (hp : (h:ℝ)/2^96 ≤ profile (t*u)) :
    t*u*complexNonDirectKernel certificate t u - t^4*profile (t*u)/2 ≤
      val (Adaptive.fee s.win.a s.win.b c d h s.win.word s.g) := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu := lt_of_le_of_lt (by unfold Dyad.pos; positivity : 0 ≤ Dyad.pos c) hc
  have hm : (∑ i : Option Full.YI, Full.shape u i * (Full.yCoeff t i / (4*Real.pi))) ≤
      General.envelope s.win.word u := by
    rw [Full.abel]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Adaptive.amplitude_le hw ht ht' i)
        (sub_nonneg.mpr (Full.edge_mono hu.le i))
  have hT : Has ⟨s.win.a,s.win.b⟩ t := ⟨ht.le,ht'⟩
  have hD : Has (point (↑(d*2^111:ℕ) : ℤ)) (Dyad.pos d) := by rw [radius_val]; exact point_has _
  have hh : Has (point (↑(h*2^31:ℕ) : ℤ)) ((h:ℝ)/2^96/2) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]; ring
  have hj := hT.mul hT
  refine le_trans ?_ (hj.mul (((upper_has s.win.word hu hc hd).add ((hT.mul hD).scale s.g)).sub
    (hj.mul hh))).2
  refine (sub_le_sub (cost_le hg ht ht' hc hd) (le_refl _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg t),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (s.g:ℝ)*t^3 by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ t^4 by positivity)]

end Stage7C.Adaptive
