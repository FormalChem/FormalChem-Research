import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Transition

namespace ZZCatacondensedUnimod.Bounds
open Fr

variable {a b : EnclosureRow} {x y : CellPoint} {l J : ℕ} {z : Fr} {χ : ℝ}

theorem tick_add (a b : ℤ) : ticks (a+b) = ticks a+ticks b := by simp [ticks,add_div]

theorem tick_sub (a b : ℤ) : ticks (a-b) = ticks a-ticks b := by simp [ticks,sub_div]

private theorem wt_mono {i j : ℕ} (h : i ≤ j) : weight i ≤ weight j := by
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (i:ℝ) ≤ j by exact_mod_cast h]

private theorem wt_half (i : ℕ) : weight i ≤ 1/2 := by
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem wt_bound (u : ℕ) (le : l ≤ J) :
    (if l=16 then 1/2 else weight (l+u)) ≤
      (if 16 ≤ J then (⟨1,2,by decide⟩ : Fr) else
        ⟨↑(J+u),1+2*(J+u),by omega⟩).val := by
  split
  next e => rw [ite_eq_left (by omega : 16 ≤ J)]; norm_num [val]
  next =>
    split
    · simpa [val] using wt_half (l+u)
    · simpa [val,weight] using wt_mono (Nat.add_le_add_right le u)

private theorem discount_le (ax : inside a x) (by' : inside b y) (le : l ≤ J)
    (hz : z.val ≤ χ) : (discount a b J z).val ≤ altCost x y l χ := by
  have hq : (if x.row.large=1 then (1:ℝ)/2 else weight 2) ≤
      (if a.large = 1 then (⟨1,2,by decide⟩ : Fr) else ⟨2,5,by decide⟩).val := by
    by_cases h : x.row.large = 1
    · norm_num [h,ax.2.2.1 h,val]
    · by_cases h1 : a.large = 1 <;> norm_num [h,h1,weight,val]
  have hl : (if l=16 then 1/2 else weight l) ≤ (price J).val := wt_bound 0 le
  unfold discount altCost
  simp only [val_sub,val_add,val_mul,val_tick,tick_add]
  have he : (⟨10,7,by decide⟩ : Fr).val = 10/7 := by norm_num [val]
  rw [he]
  linarith only [hz,hq,hl,ax.1.2.2.1,ax.2.2.2.2,by'.2.2.2.1]

theorem tail_bound (ax : inside a x) (by' : inside b y) (le : l ≤ J)
    (hz : z.val ≤ χ) {f : ℝ} (hf : f ≤ (tailLower a b J z).val) :
    f ≤ ticks x.row.fLo+ticks y.row.fLo+χ-(10/7)*(if l=16 then 1/2 else weight (l+1)) ∨
    (x.row.nodes ≠ 0 ∧ f ≤ altCost x y l χ) ∨ (y.row.nodes ≠ 0 ∧ f ≤ altCost y x l χ) := by
  unfold tailLower at hf
  dsimp only at hf
  have main : f ≤ (tick (a.fLo+b.fLo)+z-(⟨10,7,by decide⟩ : Fr)*
      (if 16 ≤ J then ⟨1,2,by decide⟩ else ⟨↑(J+1),1+2*(J+1),by omega⟩)).val →
      f ≤ ticks x.row.fLo+ticks y.row.fLo+χ-(10/7)*(if l=16 then 1/2 else weight (l+1)) := by
    simp only [val_sub,val_add,val_mul,val_tick,tick_add]
    rw [show (⟨10,7,by decide⟩ : Fr).val = 10/7 by norm_num [val]]
    intro h
    linarith only [h,ax.2.2.2.1,by'.2.2.2.1,hz,wt_bound 1 le]
  have left (h : a.nodes ≠ 0) (e : f ≤ (discount a b J z).val) :
      x.row.nodes ≠ 0 ∧ f ≤ altCost x y l χ :=
    ⟨ax.2.1 ▸ h,e.trans (discount_le ax by' le hz)⟩
  have right (h : b.nodes ≠ 0) (e : f ≤ (discount b a J z).val) :
      y.row.nodes ≠ 0 ∧ f ≤ altCost y x l χ :=
    ⟨by'.2.1 ▸ h,e.trans (discount_le by' ax le hz)⟩
  by_cases ha : a.nodes = 0 <;> by_cases hb : b.nodes = 0 <;>
    simp only [ha,hb,↓reduceIte,val_high,le_max_iff] at hf <;> tauto

theorem reserve_bound {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {pl ph ul uh c C dl dh : Fr} {δ : ℝ} (hl : pl.val ≤ p) (hh : p ≤ ph.val)
    (hlu : ul.val ≤ u) (hhu : u ≤ uh.val) (hc : c.val ≤ p*δ) (hC : p*δ ≤ C.val)
    (hδ : dl.val ≤ δ) (hδ' : δ ≤ dh.val) (ax : inside a x) (by' : inside b y) (A : ℤ) :
    let F := ticks x.row.fLo+ticks y.row.fLo
    let H := ticks x.row.hLo+ticks y.row.hLo
    let R := (1-p)*F+p*(ticks A+H)-p*(1-p)*δ^2
    let f := tick (a.fLo+b.fLo)
    let r := lower pl ph f (tick (A+a.hLo+b.hLo)) (high dl.sq dh.sq)
    (lower ul uh r (tick A+f) (high (1-c).sq (1-C).sq)).val ≤
      (1-u)*R+u*(ticks A+F)-u*(1-u)*(1-p*δ)^2 := by
  dsimp only
  have eF : (tick (a.fLo+b.fLo)).val ≤ ticks x.row.fLo+ticks y.row.fLo := by
    rw [val_tick,tick_add]; exact add_le_add ax.2.2.2.1 by'.2.2.2.1
  have eH : (tick (A+a.hLo+b.hLo)).val ≤ ticks A+(ticks x.row.hLo+ticks y.row.hLo) := by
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

end ZZCatacondensedUnimod.Bounds
