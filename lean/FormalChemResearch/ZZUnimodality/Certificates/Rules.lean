module

public import FormalChemResearch.ZZUnimodality.Certificates.Extrema

@[expose] public section
namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction
noncomputable section

def within (a : Bounds) (p x : ℝ) :=
  scaled a.pLo ≤ p ∧ p ≤ scaled a.pHi ∧ scaled a.chiLo ≤ x ∧ x ≤ scaled a.chiHi

def envelops (a : Bounds) (x : Sample) :=
  within a x.p x.chi ∧ x.row.nodes = a.nodes ∧ (x.row.large = 1 → a.large = 1) ∧
    scaled a.fLo ≤ scaled x.row.fLo ∧ scaled a.hLo ≤ scaled x.row.hLo

def containsRegion (sl : Sheet) (a : Bounds) :=
  ∀ p x, within a p x → ∃ r, member sl ⟨r,p,x⟩ ∧ r.nodes = a.nodes ∧ r.large = a.large ∧
    scaled r.fLo ≤ scaled a.fLo ∧ scaled r.hLo ≤ scaled a.hLo

def mergeCost (x y : Sample) (l : ℕ) (χ : ℝ) :=
  scaled y.row.fLo+scaled x.row.hLo+x.chi+χ-
    (10/7)*((if x.row.large=1 then 1/2 else cliqueCost 2)+(if l=16 then 1/2 else cliqueCost l))

def transition (sl : Sheet) (x y : Sample) (l : ℕ) (p δ u : ℝ) : Prop :=
  let c := p*δ
  let χ := c+(1-c)*u
  let A := scaled sl.a
  let F := scaled x.row.fLo+scaled y.row.fLo
  let H := scaled x.row.hLo+scaled y.row.hLo
  let R := (1-p)*F+p*(A+H)-p*(1-p)*δ^2
  ∃ r, member sl ⟨r,p+(1-p)*u,χ⟩ ∧ r.nodes = min sl.nodeCap (1+(x.row.nodes+y.row.nodes)) ∧
    r.large = (if sl.tail && decide (0 < l) then 1 else 0) ∧ scaled r.hLo ≤ F ∧
    (if sl.tail then
       scaled r.fLo ≤ F+χ-(10/7)*(if l=16 then 1/2 else cliqueCost (l+1)) ∨
       (x.row.nodes ≠ 0 ∧ scaled r.fLo ≤ mergeCost x y l χ) ∨
       (y.row.nodes ≠ 0 ∧ scaled r.fLo ≤ mergeCost y x l χ)
     else scaled r.fLo ≤ (1-u)*R+u*(A+F)-u*(1-u)*(1-c)^2)

def pointwise (sl : Sheet) (x y : Sample) (l : ℕ) (t : ℝ) :=
  let o := t*(1-x.p)*(1-y.p)
  let p := o/(1+o)
  ∀ u, straightPart l t p ≤ u → u ≤ (if l=16 then 1 else straightPart l t p) →
    transition sl x y l p (1-(x.chi+y.chi)) u

def rectangle (sl : Sheet) (xs ys : List Bounds) (t T : Fraction) (L J : ℕ) :=
  ∀ x y : Sample, x.row ∈ xs → y.row ∈ ys → within x.row x.p x.chi →
    within y.row y.p y.chi → ∀ l, L ≤ l → l ≤ J → ∀ e, t.val ≤ e → e ≤ T.val →
      pointwise sl x y l e

theorem swap {sl : Sheet} {xs ys : List Bounds} {t T : Fraction} {L J : ℕ}
    (h : rectangle sl xs ys t T L J) : rectangle sl ys xs t T L J := by
  intro y x hy hx ey ex l hl hu e he ht
  have a := h x y hx hy ex ey l hl hu e he ht
  unfold pointwise transition at a ⊢
  dsimp only at a ⊢
  rw [mul_right_comm e,add_comm y.chi, add_comm y.row.nodes,
    add_comm (scaled y.row.fLo),add_comm (scaled y.row.hLo)]
  intro u lo up
  obtain ⟨r,mem,m,f,c,s⟩ := a u lo up
  refine ⟨r,mem,m,f,c,?_⟩
  cases kind : sl.tail <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at s ⊢ <;> tauto

def vacant : Bounds := ⟨0,0,0,0,0,0,0,0,0,0⟩

end
end FormalChemResearch.ZZ.Interval
namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction

variable {a b : Bounds} {x y : Sample} {l J : ℕ} {z : Fraction} {χ : ℝ}

theorem tick_add (a b : ℤ) : scaled (a+b) = scaled a+scaled b := by simp [scaled,add_div]

theorem tick_sub (a b : ℤ) : scaled (a-b) = scaled a-scaled b := by simp [scaled,sub_div]

private theorem wt_mono {i j : ℕ} (h : i ≤ j) : cliqueCost i ≤ cliqueCost j := by
  unfold cliqueCost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (i:ℝ) ≤ j by exact_mod_cast h]

private theorem wt_half (i : ℕ) : cliqueCost i ≤ 1/2 := by
  unfold cliqueCost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem wt_bound (u : ℕ) (le : l ≤ J) :
    (if l=16 then 1/2 else cliqueCost (l+u)) ≤
      (if 16 ≤ J then (⟨1,2,by decide⟩ : Fraction) else
        ⟨↑(J+u),1+2*(J+u),by omega⟩).val := by
  split
  next e => rw [ite_eq_left (by omega : 16 ≤ J)]; norm_num [val]
  next =>
    split
    · simpa [val] using wt_half (l+u)
    · simpa [val,cliqueCost] using wt_mono (Nat.add_le_add_right le u)

private theorem discount_le (ax : envelops a x) (by' : envelops b y) (le : l ≤ J)
    (hz : z.val ≤ χ) : (mergedFloor a b J z).val ≤ mergeCost x y l χ := by
  have hq : (if x.row.large=1 then (1:ℝ)/2 else cliqueCost 2) ≤
      (if a.large = 1 then (⟨1,2,by decide⟩ : Fraction) else ⟨2,5,by decide⟩).val := by
    by_cases h : x.row.large = 1
    · norm_num [h,ax.2.2.1 h,val]
    · by_cases h1 : a.large = 1 <;> norm_num [h,h1,cliqueCost,val]
  have hl : (if l=16 then 1/2 else cliqueCost l) ≤ (cappedPrice J).val := wt_bound 0 le
  unfold mergedFloor mergeCost
  simp only [val_sub,val_add,val_mul,val_tick,tick_add]
  have he : (⟨10,7,by decide⟩ : Fraction).val = 10/7 := by norm_num [val]
  rw [he]
  linarith only [hz,hq,hl,ax.1.2.2.1,ax.2.2.2.2,by'.2.2.2.1]

theorem tail_bound (ax : envelops a x) (by' : envelops b y) (le : l ≤ J)
    (hz : z.val ≤ χ) {f : ℝ} (hf : f ≤ (tailLower a b J z).val) :
    f ≤ scaled x.row.fLo+scaled y.row.fLo+χ-(10/7)*(if l=16 then 1/2 else cliqueCost (l+1)) ∨
    (x.row.nodes ≠ 0 ∧ f ≤ mergeCost x y l χ) ∨ (y.row.nodes ≠ 0 ∧ f ≤ mergeCost y x l χ) := by
  unfold tailLower at hf
  dsimp only at hf
  have main : f ≤ (unitOf (a.fLo+b.fLo)+z-(⟨10,7,by decide⟩ : Fraction)*
      (if 16 ≤ J then ⟨1,2,by decide⟩ else ⟨↑(J+1),1+2*(J+1),by omega⟩)).val →
      f ≤ scaled x.row.fLo+scaled y.row.fLo+χ-(10/7)*(if l=16 then 1/2 else cliqueCost (l+1)) := by
    simp only [val_sub,val_add,val_mul,val_tick,tick_add]
    rw [show (⟨10,7,by decide⟩ : Fraction).val = 10/7 by norm_num [val]]
    intro h
    linarith only [h,ax.2.2.2.1,by'.2.2.2.1,hz,wt_bound 1 le]
  have left (h : a.nodes ≠ 0) (e : f ≤ (mergedFloor a b J z).val) :
      x.row.nodes ≠ 0 ∧ f ≤ mergeCost x y l χ :=
    ⟨ax.2.1 ▸ h,e.trans (discount_le ax by' le hz)⟩
  have right (h : b.nodes ≠ 0) (e : f ≤ (mergedFloor b a J z).val) :
      y.row.nodes ≠ 0 ∧ f ≤ mergeCost y x l χ :=
    ⟨by'.2.1 ▸ h,e.trans (discount_le by' ax le hz)⟩
  by_cases ha : a.nodes = 0 <;> by_cases hb : b.nodes = 0 <;>
    simp only [ha,hb,↓reduceIte,val_high,le_max_iff] at hf <;> tauto

theorem reserve_bound {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {pl ph ul uh c C dl dh : Fraction} {δ : ℝ} (hl : pl.val ≤ p) (hh : p ≤ ph.val)
    (hlu : ul.val ≤ u) (hhu : u ≤ uh.val) (hc : c.val ≤ p*δ) (hC : p*δ ≤ C.val)
    (hδ : dl.val ≤ δ) (hδ' : δ ≤ dh.val) (ax : envelops a x) (by' : envelops b y) (A : ℤ) :
    let F := scaled x.row.fLo+scaled y.row.fLo
    let H := scaled x.row.hLo+scaled y.row.hLo
    let R := (1-p)*F+p*(scaled A+H)-p*(1-p)*δ^2
    let f := unitOf (a.fLo+b.fLo)
    let r := minimumOn pl ph f (unitOf (A+a.hLo+b.hLo)) (high dl.sq dh.sq)
    (minimumOn ul uh r (unitOf A+f) (high (1-c).sq (1-C).sq)).val ≤
      (1-u)*R+u*(scaled A+F)-u*(1-u)*(1-p*δ)^2 := by
  dsimp only
  have eF : (unitOf (a.fLo+b.fLo)).val ≤ scaled x.row.fLo+scaled y.row.fLo := by
    rw [val_tick,tick_add]; exact add_le_add ax.2.2.2.1 by'.2.2.2.1
  have eH : (unitOf (A+a.hLo+b.hLo)).val ≤ scaled A+(scaled x.row.hLo+scaled y.row.hLo) := by
    rw [val_tick,tick_add,tick_add,add_assoc]
    exact add_le_add_right (add_le_add ax.2.2.2.2 by'.2.2.2.2) _
  have ep := sqBound hδ hδ'
  have eu : (1-p*δ)^2 ≤ (high (1-c).sq (1-C).sq).val := by
    rw [val_high,max_comm,← val_high]
    apply sqBound <;> simp only [val_sub,val_one] <;> linarith
  apply (lower_spec _ _ _ _ _ hlu hhu ((sq_nonneg _).trans eu)).trans
  refine sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu'))
    (mul_le_mul_of_nonneg_left ?_ hu)) (mul_le_mul_of_nonneg_left eu
      (mul_nonneg hu (sub_nonneg.mpr hu')))
  · apply (lower_spec _ _ _ _ _ hl hh ((sq_nonneg _).trans ep)).trans
    exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left eF (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left eH hp)) (mul_le_mul_of_nonneg_left ep
        (mul_nonneg hp (sub_nonneg.mpr hp')))
  · rw [val_add,val_tick]
    exact add_le_add_right eF _

end FormalChemResearch.ZZ.Interval

namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction

variable {a b r : Bounds} {x y : Sample} {sl : Sheet} {t T : Fraction}

private theorem prob {o : ℝ} {l h : Fraction} (nn : 0 ≤ l.val) (lo : l.val ≤ o) (hi : o ≤ h.val) :
    0 ≤ l.probability.val ∧ l.probability.val ≤ o/(1+o) ∧ o/(1+o) ≤ h.probability.val ∧
      h.probability.val ≤ 1 := by
  have hp := nn.trans (lo.trans hi)
  rw [val_prob nn,val_prob hp]
  exact ⟨by positivity,prob_mono nn lo,prob_mono (nn.trans lo) hi,
    (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem angular (ax : envelops a x) (by' : envelops b y)
    (ap : a.pHi ≤ 100000) (bp : b.pHi ≤ 100000) {e : ℝ} (tp : 0 ≤ t.val)
    (te : t.val ≤ e) (et : e ≤ T.val) :
    let o := e*(1-x.p)*(1-y.p)
    let p := probability (t * unitOf (100000-a.pHi) * unitOf (100000-b.pHi))
    let P := probability (T * unitOf (100000-a.pLo) * unitOf (100000-b.pLo))
    0 ≤ p.val ∧ p.val ≤ o/(1+o) ∧ o/(1+o) ≤ P.val ∧ P.val ≤ 1 := by
  dsimp only
  apply prob
  all_goals simp only [val_mul,val_tick,tick_sub,show scaled 100000 = 1 by norm_num [scaled]]
  all_goals
    have pa : scaled a.pHi ≤ 1 := by unfold scaled; rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast ap
    have pb : scaled b.pHi ≤ 1 := by unfold scaled; rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast bp
    have xp := ax.1.2.1.trans pa
    have yp := by'.1.2.1.trans pb
  · exact mul_nonneg (mul_nonneg tp (sub_nonneg.mpr pa)) (sub_nonneg.mpr pb)
  · exact mul_le_mul (mul_le_mul te (sub_le_sub_left ax.1.2.1 _) (sub_nonneg.mpr pa) (tp.trans te))
      (sub_le_sub_left by'.1.2.1 _) (sub_nonneg.mpr pb) (mul_nonneg (tp.trans te) (sub_nonneg.mpr xp))
  · have nn := (tp.trans te).trans et
    exact mul_le_mul (mul_le_mul et (sub_le_sub_left ax.1.1 _) (sub_nonneg.mpr xp) nn)
      (sub_le_sub_left by'.1.1 _) (sub_nonneg.mpr yp) (mul_nonneg nn (sub_nonneg.mpr (ax.1.1.trans xp)))

private theorem straight {l L J : ℕ} {e p u : ℝ} {pl ph : Fraction}
    (tp : 0 ≤ t.val) (te : t.val ≤ e) (et : e ≤ T.val)
    (hl : L ≤ l) (hj : l ≤ J) (jc : J ≤ 16)
    (lp : pl.val ≤ p) (pu : p ≤ ph.val) (one : ph.val ≤ 1)
    (lb : straightPart l e p ≤ u) (ub : u ≤ if l=16 then 1 else straightPart l e p) :
    let low := probability (ofInt L*t*(1-ph))
    let high := if J = 16 then (1 : Fraction) else probability (ofInt J*T*(1-pl))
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

def labelsOK (sl : Sheet) (a b r : Bounds) (L : ℕ) : Bool :=
  decide (r.nodes = min sl.nodeCap (1+(a.nodes+b.nodes)) ∧
    r.large = (if sl.tail && decide (0 < L) then 1 else 0))

def hasTarget (sl : Sheet) (a b : Bounds) (t T : Fraction) (L J d j : ℕ) :=
  ∃ r, containsRegion sl r ∧ labelsOK sl a b r L ∧ (estimate sl a b t T L J d j).fits r

set_option maxHeartbeats 1600000 in
theorem local_step (ax : envelops a x) (by' : envelops b y)
    (ap : a.pHi ≤ 100000) (bp : b.pHi ≤ 100000) {e : ℝ} (tp : 0 ≤ t.val)
    (te : t.val ≤ e) (et : e ≤ T.val)
    {l L J d : ℕ} (hl : L ≤ l) (hj : l ≤ J) (jc : J ≤ 16) (flag : L = 0 → J = 0)
    (check : ∀ j ≤ d, hasTarget sl a b t T L J d j) : pointwise sl x y l e := by
  let o := e*(1-x.p)*(1-y.p)
  let p := o/(1+o)
  let pl := probability (t * unitOf (100000-a.pHi) * unitOf (100000-b.pHi))
  let ph := probability (T * unitOf (100000-a.pLo) * unitOf (100000-b.pLo))
  let dl := unitOf (100000-a.chiHi-b.chiHi)
  let dh := unitOf (100000-a.chiLo-b.chiLo)
  let δ := 1-(x.chi+y.chi)
  let c := low (pl*dl) (ph*dl)
  let C := high (pl*dh) (ph*dh)
  let u₀ := probability (ofInt L*t*(1-ph))
  let U₀ := if J = 16 then 1 else probability (ofInt J*T*(1-pl))
  obtain ⟨nn,lp,pu,one⟩ := angular ax by' ap bp tp te et
  have pn : 0 ≤ p := nn.trans lp
  have po : p ≤ 1 := pu.trans one
  have ld : dl.val ≤ δ := by
    simp only [dl,δ,val_tick,tick_sub,show scaled 100000 = 1 by norm_num [scaled]]
    linarith only [ax.1.2.2.2,by'.1.2.2.2]
  have du : δ ≤ dh.val := by
    simp only [dh,δ,val_tick,tick_sub,show scaled 100000 = 1 by norm_num [scaled]]
    linarith only [ax.1.2.2.1,by'.1.2.2.1]
  have lc : c.val ≤ p*δ := product_low lp pu pn ld
  have cu : p*δ ≤ C.val := product_high lp pu pn du
  dsimp only [pointwise]
  intro u hl' hu'
  obtain ⟨un,uo,ll,uu⟩ := straight tp te et hl hj jc lp pu one hl' hu'
  obtain ⟨j,jd,lo,hi⟩ := interpolate_cover u₀ U₀ d ll uu
  let u₁ := interpolate u₀ U₀ d j
  let u₂ := interpolate u₀ U₀ d (j+1)
  obtain ⟨r,cv,mt,fit⟩ := check j jd
  simp only [labelsOK,decide_eq_true_eq] at mt
  simp only [Output.fits,estimate,Bool.and_eq_true,le_iff,val_tick] at fit
  obtain ⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩ := fit
  have xl := mix_low lc lo hi uo
  have xh := mix_high cu lo hi uo
  have plow : (blend pl u₁).val ≤ p+(1-p)*u := by
    simp only [blend,val_add,val_mul,val_sub,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr (show pl.val ≤ p from lp)) (sub_nonneg.mpr uo),
      mul_nonneg (sub_nonneg.mpr (show pl.val ≤ 1 from lp.trans po))
        (sub_nonneg.mpr (show u₁.val ≤ u from lo))]
  have phigh : p+(1-p)*u ≤ (blend ph u₂).val := by
    simp only [blend,val_add,val_mul,val_sub,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr (show p ≤ ph.val from pu)) (sub_nonneg.mpr uo),
      mul_nonneg (sub_nonneg.mpr (show ph.val ≤ 1 from one))
        (sub_nonneg.mpr (show u ≤ u₂.val from hi))]
  obtain ⟨w,mem,n,h,f,g⟩ := cv _ _ ⟨a1.trans plow,phigh.trans a2,a3.trans xl,xh.trans a4⟩
  have ef : (0 < L) ↔ 0 < l := by omega
  have hf : scaled (a.fLo+b.fLo) ≤ scaled x.row.fLo+scaled y.row.fLo := by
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

end FormalChemResearch.ZZ.Interval

namespace FormalChemResearch.ZZ.Interval
open FormalChemResearch.ZZ.Enclosure
open Fraction

def containsBox (a r : Bounds) : Bool :=
  decide (a.nodes = r.nodes ∧ (r.large = 1 → a.large = 1) ∧ a.pLo ≤ r.pLo ∧
    r.pHi ≤ a.pHi ∧ a.chiLo ≤ r.chiLo ∧ r.chiHi ≤ a.chiHi ∧ a.fLo ≤ r.fLo ∧ a.hLo ≤ r.hLo)

def inputOK (a : Bounds) (rs : List Bounds) :=
  decide (a.pHi ≤ 100000) && rs.all (containsBox a)

private theorem mono {a b : ℤ} (h : a ≤ b) : scaled a ≤ scaled b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem validity {a : Bounds} {rs : List Bounds} (v : inputOK a rs) :
    a.pHi ≤ 100000 ∧ ∀ x : Sample, x.row ∈ rs → within x.row x.p x.chi → envelops a x := by
  simp only [inputOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,containsBox] at v
  refine ⟨v.1,?_⟩
  rintro x h ⟨p,P,c,C⟩
  obtain ⟨n,b,lp,hp,lx,hx,f,g⟩ := v.2 _ h
  exact ⟨⟨(mono lp).trans p,P.trans (mono hp),(mono lx).trans c,C.trans (mono hx)⟩,
    n.symm,b,mono f,mono g⟩

def trackRange (sl : Sheet) (a b : Bounds) (l h : ℤ) (L J d j : ℕ) :=
  ∀ i, j ≤ i → i ≤ d → hasTarget sl a b (unitOf l) (unitOf h) L J d i

def accept (sl : Sheet) (a b r : Bounds) (l h : ℤ) (L J d j : ℕ) :=
  labelsOK sl a b r L && (estimate sl a b (unitOf l) (unitOf h) L J d j).fits r

theorem last (sl : Sheet) (a b r : Bounds) (l h : ℤ) (L J d : ℕ)
    (cv : containsRegion sl r) (ok : accept sl a b r l h L J d d) :
    trackRange sl a b l h L J d d := by
  intro i hi hh
  obtain rfl := le_antisymm hi hh
  exact ⟨r,cv,by simpa only [accept,Bool.and_eq_true] using ok⟩

theorem more (sl : Sheet) (a b r : Bounds) (l h : ℤ) (L J d j : ℕ)
    (cv : containsRegion sl r) (ok : accept sl a b r l h L J d j)
    (rest : trackRange sl a b l h L J d (j+1)) : trackRange sl a b l h L J d j := by
  intro i hi hh
  rcases hi.eq_or_lt with e|e
  · subst i; exact ⟨r,cv,by simpa only [accept,Bool.and_eq_true] using ok⟩
  · exact rest i e hh

def encloses (sl : Sheet) (xs ys : List Bounds) (l h : ℤ) (L J : ℕ) :=
  rectangle sl xs ys (unitOf l) (unitOf h) L J

def params (l : ℤ) (L J : ℕ) : Bool := decide (0 ≤ l ∧ J ≤ 16 ∧ (L = 0 → J = 0))

theorem box (sl : Sheet) (xs ys : List Bounds) (a b : Bounds)
    (l h : ℤ) (L J d : ℕ)
    (vx : inputOK a xs) (vy : inputOK b ys) (hp : params l L J)
    (w : trackRange sl a b l h L J d 0) : encloses sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  obtain ⟨pa,ex⟩ := validity vx
  obtain ⟨pb,ey⟩ := validity vy
  obtain ⟨pl,j,flag⟩ := of_decide_eq_true hp
  have nn : 0 ≤ (unitOf l).val := by rw [val_tick]; unfold scaled; positivity
  exact local_step (ex x mx hx) (ey y my hy) pa pb nn t T lo up j flag
    (fun i => w i (Nat.zero_le _))

theorem flipBox (sl : Sheet) (xs ys : List Bounds) (l h : ℤ) (L J : ℕ)
    (p : encloses sl xs ys l h L J) : encloses sl ys xs l h L J := swap p

theorem glue (sl : Sheet) (xs ys zs : List Bounds) (l h : ℤ) (L J : ℕ)
    (p : encloses sl xs zs l h L J) (q : encloses sl ys zs l h L J) :
    encloses sl (xs++ys) zs l h L J := by
  intro x y mx my
  rcases List.mem_append.mp mx with hx|hx
  · exact p x y hx my
  · exact q x y hx my

theorem bisectT (sl : Sheet) (xs ys : List Bounds) (l m h : ℤ) (L J : ℕ)
    (p : encloses sl xs ys l m L J) (q : encloses sl xs ys m h L J) :
    encloses sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  rcases le_total e (unitOf m).val with em|em
  · exact p x y mx my hx hy i lo up e t em
  · exact q x y mx my hx hy i lo up e em T

theorem bisectL (sl : Sheet) (xs ys : List Bounds) (l h : ℤ) (L M J : ℕ)
    (p : encloses sl xs ys l h L M) (q : encloses sl xs ys l h (M+1) J) :
    encloses sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  rcases le_or_gt i M with he|he
  · exact p x y mx my hx hy i lo he e t T
  · exact q x y mx my hx hy i he up e t T

def incl (sl : Sheet) (xs : List Bounds) := ∀ r ∈ xs, r ∈ sl.cells

theorem inclSelf (sl : Sheet) : incl sl sl.cells := fun _ h => h

theorem inclTail (sl : Sheet) (r : Bounds) (rs : List Bounds)
    (p : incl sl (r :: rs)) : incl sl rs := fun a ha => p a (List.mem_cons_of_mem _ ha)

theorem inclHead (sl : Sheet) (r : Bounds) (rs : List Bounds)
    (p : incl sl (r :: rs)) : containsRegion sl r :=
  fun _ _ h => ⟨r,⟨p r List.mem_cons_self,h⟩,rfl,rfl,le_rfl,le_rfl⟩

def joins (vert : Bool) (a b r : Bounds) : Bool :=
  decide (r.nodes = a.nodes ∧ r.nodes = b.nodes ∧ r.large = a.large ∧ r.large = b.large ∧
    a.fLo ≤ r.fLo ∧ b.fLo ≤ r.fLo ∧ a.hLo ≤ r.hLo ∧ b.hLo ≤ r.hLo ∧
    (if vert then
      a.pLo ≤ r.pLo ∧ b.pLo ≤ r.pLo ∧ r.pHi ≤ a.pHi ∧ r.pHi ≤ b.pHi ∧
      a.chiLo ≤ r.chiLo ∧ r.chiHi ≤ b.chiHi ∧ b.chiLo ≤ a.chiHi
    else
      a.chiLo ≤ r.chiLo ∧ b.chiLo ≤ r.chiLo ∧ r.chiHi ≤ a.chiHi ∧ r.chiHi ≤ b.chiHi ∧
      a.pLo ≤ r.pLo ∧ r.pHi ≤ b.pHi ∧ b.pLo ≤ a.pHi))

theorem joinBoxes (sl : Sheet) (vert : Bool) (a b r : Bounds)
    (pa : containsRegion sl a) (pb : containsRegion sl b) (ok : joins vert a b r) : containsRegion sl r := by
  intro p x hr
  obtain ⟨an,bn,al,bl,af,bf,ah,bh,geo⟩ := of_decide_eq_true ok
  have sides : within a p x ∨ within b p x := by
    obtain ⟨l,h,c,d⟩ := hr
    split at geo
    · obtain ⟨a1,a2,a3,a4,b1,b2,e⟩ := geo
      rcases le_total x (scaled a.chiHi) with g|g
      · exact Or.inl ⟨(mono a1).trans l,h.trans (mono a3),(mono b1).trans c,g⟩
      · exact Or.inr ⟨(mono a2).trans l,h.trans (mono a4),(mono e).trans g,d.trans (mono b2)⟩
    · obtain ⟨a1,a2,a3,a4,b1,b2,e⟩ := geo
      rcases le_total p (scaled a.pHi) with g|g
      · exact Or.inl ⟨(mono b1).trans l,g,(mono a1).trans c,d.trans (mono a3)⟩
      · exact Or.inr ⟨(mono e).trans g,h.trans (mono b2),(mono a2).trans c,d.trans (mono a4)⟩
  rcases sides with side|side
  · obtain ⟨v,mem,n,l,f,h⟩ := pa _ _ side
    exact ⟨v,mem,n.trans an.symm,l.trans al.symm,f.trans (mono af),h.trans (mono ah)⟩
  · obtain ⟨v,mem,n,l,f,h⟩ := pb _ _ side
    exact ⟨v,mem,n.trans bn.symm,l.trans bl.symm,f.trans (mono bf),h.trans (mono bh)⟩

end FormalChemResearch.ZZ.Interval
