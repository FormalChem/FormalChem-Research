import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Reserve

namespace ZZCatacondensedUnimod.Bounds
open Fr

variable {a b r : EnclosureRow} {x y : CellPoint} {sl : Slab} {t T : Fr}

private theorem prob {o : ℝ} {l h : Fr} (nn : 0 ≤ l.val) (lo : l.val ≤ o) (hi : o ≤ h.val) :
    0 ≤ l.oddsToProb.val ∧ l.oddsToProb.val ≤ o/(1+o) ∧ o/(1+o) ≤ h.oddsToProb.val ∧
      h.oddsToProb.val ≤ 1 := by
  have hp := nn.trans (lo.trans hi)
  rw [val_prob nn,val_prob hp]
  exact ⟨by positivity,prob_mono nn lo,prob_mono (nn.trans lo) hi,
    (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem angular (ax : inside a x) (by' : inside b y)
    (ap : a.pHi ≤ 100000) (bp : b.pHi ≤ 100000) {e : ℝ} (tp : 0 ≤ t.val)
    (te : t.val ≤ e) (et : e ≤ T.val) :
    let o := e*(1-x.p)*(1-y.p)
    let p := oddsToProb (t * tick (100000-a.pHi) * tick (100000-b.pHi))
    let P := oddsToProb (T * tick (100000-a.pLo) * tick (100000-b.pLo))
    0 ≤ p.val ∧ p.val ≤ o/(1+o) ∧ o/(1+o) ≤ P.val ∧ P.val ≤ 1 := by
  dsimp only
  apply prob
  all_goals simp only [val_mul,val_tick,tick_sub,show ticks 100000 = 1 by norm_num [ticks]]
  all_goals
    have pa : ticks a.pHi ≤ 1 := by unfold ticks; rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast ap
    have pb : ticks b.pHi ≤ 1 := by unfold ticks; rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast bp
    have xp := ax.1.2.1.trans pa
    have yp := by'.1.2.1.trans pb
  · exact mul_nonneg (mul_nonneg tp (sub_nonneg.mpr pa)) (sub_nonneg.mpr pb)
  · exact mul_le_mul (mul_le_mul te (sub_le_sub_left ax.1.2.1 _) (sub_nonneg.mpr pa) (tp.trans te))
      (sub_le_sub_left by'.1.2.1 _) (sub_nonneg.mpr pb) (mul_nonneg (tp.trans te) (sub_nonneg.mpr xp))
  · have nn := (tp.trans te).trans et
    exact mul_le_mul (mul_le_mul et (sub_le_sub_left ax.1.1 _) (sub_nonneg.mpr xp) nn)
      (sub_le_sub_left by'.1.1 _) (sub_nonneg.mpr yp) (mul_nonneg nn (sub_nonneg.mpr (ax.1.1.trans xp)))

private theorem straight {l L J : ℕ} {e p u : ℝ} {pl ph : Fr}
    (tp : 0 ≤ t.val) (te : t.val ≤ e) (et : e ≤ T.val)
    (hl : L ≤ l) (hj : l ≤ J) (jc : J ≤ 16)
    (lp : pl.val ≤ p) (pu : p ≤ ph.val) (one : ph.val ≤ 1)
    (lb : straightU l e p ≤ u) (ub : u ≤ if l=16 then 1 else straightU l e p) :
    let low := oddsToProb (ofInt L*t*(1-ph))
    let high := if J = 16 then (1 : Fr) else oddsToProb (ofInt J*T*(1-pl))
    0 ≤ u ∧ u ≤ 1 ∧ low.val ≤ u ∧ u ≤ high.val := by
  have le := (tp.trans te).trans et
  have pe := sub_nonneg.mpr (pu.trans one)
  obtain ⟨nn,lo,hi,last⟩ := prob (l := ofInt L*t*(1-ph)) (h := ofInt J*T*(1-pl))
    (o := l*e*(1-p)) (by simp only [val_mul,val_sub,val_one,val_int,Int.cast_natCast]
                         exact mul_nonneg (by positivity) (sub_nonneg.mpr one))
    (by
      simp only [val_mul,val_sub,val_one,val_int,Int.cast_natCast]
      exact mul_le_mul (mul_le_mul (by exact_mod_cast hl) te tp (by positivity))
        (sub_le_sub_left pu _) (sub_nonneg.mpr one) (mul_nonneg (by positivity) (tp.trans te)))
    (by
      simp only [val_mul,val_sub,val_one,val_int,Int.cast_natCast]
      exact mul_le_mul (mul_le_mul (by exact_mod_cast hj) et (tp.trans te) (by positivity))
        (sub_le_sub_left lp _) pe (by positivity))
  have lu := lo.trans lb
  have upper : u ≤ 1 := by split at ub; exact ub; exact ub.trans (hi.trans last)
  refine ⟨nn.trans lu,upper,lu,?_⟩
  split
  · simpa only [val_one] using upper
  · rw [ite_eq_right (by omega : l ≠ 16)] at ub
    exact ub.trans hi

def labelsOK (sl : Slab) (a b r : EnclosureRow) (L : ℕ) : Bool :=
  decide (r.nodes = min sl.nodeCap (1+(a.nodes+b.nodes)) ∧
    r.large = (if sl.tail && decide (0 < L) then 1 else 0))

def witnessed (sl : Slab) (a b : EnclosureRow) (t T : Fr) (L J d j : ℕ) :=
  ∃ r, covered sl r ∧ labelsOK sl a b r L ∧ (evaluate sl a b t T L J d j).fits r

set_option maxHeartbeats 1600000 in
theorem local_step (ax : inside a x) (by' : inside b y)
    (ap : a.pHi ≤ 100000) (bp : b.pHi ≤ 100000) {e : ℝ} (tp : 0 ≤ t.val)
    (te : t.val ≤ e) (et : e ≤ T.val)
    {l L J d : ℕ} (hl : L ≤ l) (hj : l ≤ J) (jc : J ≤ 16) (flag : L = 0 → J = 0)
    (check : ∀ j ≤ d, witnessed sl a b t T L J d j) : step sl x y l e := by
  let o := e*(1-x.p)*(1-y.p)
  let p := o/(1+o)
  let pl := oddsToProb (t * tick (100000-a.pHi) * tick (100000-b.pHi))
  let ph := oddsToProb (T * tick (100000-a.pLo) * tick (100000-b.pLo))
  let dl := tick (100000-a.chiHi-b.chiHi)
  let dh := tick (100000-a.chiLo-b.chiLo)
  let δ := 1-(x.chi+y.chi)
  let c := low (pl*dl) (ph*dl)
  let C := high (pl*dh) (ph*dh)
  let u₀ := oddsToProb (ofInt L*t*(1-ph))
  let U₀ := if J = 16 then 1 else oddsToProb (ofInt J*T*(1-pl))
  obtain ⟨nn,lp,pu,one⟩ := angular ax by' ap bp tp te et
  have pn : 0 ≤ p := nn.trans lp
  have po : p ≤ 1 := pu.trans one
  have ld : dl.val ≤ δ := by
    simp only [dl,δ,val_tick,tick_sub,show ticks 100000 = 1 by norm_num [ticks]]
    linarith only [ax.1.2.2.2,by'.1.2.2.2]
  have du : δ ≤ dh.val := by
    simp only [dh,δ,val_tick,tick_sub,show ticks 100000 = 1 by norm_num [ticks]]
    linarith only [ax.1.2.2.1,by'.1.2.2.1]
  have lc : c.val ≤ p*δ := product_low lp pu pn ld
  have cu : p*δ ≤ C.val := product_high lp pu pn du
  dsimp only [step]
  intro u hl' hu'
  obtain ⟨un,uo,ll,uu⟩ := straight tp te et hl hj jc lp pu one hl' hu'
  obtain ⟨j,jd,lo,hi⟩ := interpolate_cover u₀ U₀ d ll uu
  let u₁ := interpolate u₀ U₀ d j
  let u₂ := interpolate u₀ U₀ d (j+1)
  obtain ⟨r,cv,mt,fit⟩ := check j jd
  simp only [labelsOK,decide_eq_true_eq] at mt
  simp only [Output.fits,evaluate,Bool.and_eq_true,le_iff,val_tick] at fit
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := fit
  have xl := mix_low lc lo hi uo
  have xh := mix_high cu lo hi uo
  have plow : (mix pl u₁).val ≤ p+(1-p)*u := by
    simp only [mix,val_add,val_mul,val_sub,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr (show pl.val ≤ p from lp)) (sub_nonneg.mpr uo),
      mul_nonneg (sub_nonneg.mpr (show pl.val ≤ 1 from lp.trans po))
        (sub_nonneg.mpr (show u₁.val ≤ u from lo))]
  have phigh : p+(1-p)*u ≤ (mix ph u₂).val := by
    simp only [mix,val_add,val_mul,val_sub,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr (show p ≤ ph.val from pu)) (sub_nonneg.mpr uo),
      mul_nonneg (sub_nonneg.mpr (show ph.val ≤ 1 from one))
        (sub_nonneg.mpr (show u ≤ u₂.val from hi))]
  obtain ⟨w,mem,n,h,f,g⟩ := cv _ _ ⟨a1.trans plow,phigh.trans a2,a3.trans xl,xh.trans a4⟩
  have ef : (0 < L) ↔ 0 < l := by omega
  have hf : ticks (a.fLo+b.fLo) ≤ ticks x.row.fLo+ticks y.row.fLo := by
    rw [tick_add]; exact add_le_add ax.2.2.2.1 by'.2.2.2.1
  refine ⟨w,mem,by rw [n,mt.1,ax.2.1,by'.2.1],by rw [h,mt.2]; simp only [ef],
    g.trans (a6.trans hf),?_⟩
  have pay := f.trans a5
  split
  next h =>
    rw [ite_eq_left h] at pay
    exact tail_bound ax by' hj xl pay
  next h =>
    rw [ite_eq_right h] at pay
    exact pay.trans (reserve_bound pn po un uo lp pu lo hi lc cu ld du ax by' sl.a)

end ZZCatacondensedUnimod.Bounds
