module

public import FormalChemResearch.ZZUnimodality.Certificates.RealBounds
public import FormalChemResearch.ZZUnimodality.Analysis.Branches
public import FormalChemResearch.ZZUnimodality.Analysis.Activity

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis
open FormalChemResearch.ZZ.Enclosure FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ.Tilt
noncomputable section

structure Complete : Prop where
  verified : ∀ sheet ∈ sheets, Closed sheet ∧ ∀ row ∈ sheet.cells, 0 < row.fLo
  bands : ∀ {t A : ℝ}, inBand t A → ∃ s ∈ sheets, s.tail = false ∧
    scaled s.lo ≤ t ∧ t ≤ scaled s.hi ∧ scaled s.a ≤ A
  tail : ∃ s ∈ sheets, s.tail = true ∧ scaled s.lo ≤ 10/3 ∧ 10/3 ≤ scaled s.hi

private def full (sl : Sheet) (t : ℝ) (s : Shape) :=
  if sl.tail then treeSlack t s else margin t (scaled sl.a) (allSets s)
private def avoid (sl : Sheet) (t : ℝ) (s : Shape) :=
  if sl.tail then cutSlack t s else margin t (scaled sl.a) (unexposed s)
private def agrees (sl : Sheet) (t : ℝ) (s : Shape) (r : Bounds) : Prop :=
  member sl ⟨r,occupation t s,meanGain t s⟩ ∧
    r.large = (if sl.tail && decide (1 < s.boundary.card) then 1 else 0) ∧
    scaled r.fLo ≤ full sl t s ∧ scaled r.hLo ≤ avoid sl t s

private theorem map_sum_mono {α : Type*} (cs : List α) (f g : α → ℝ) (h : ∀ c ∈ cs, f c ≤ g c) :
    (cs.map f).sum ≤ (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_le_add (h _ List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem c ha))

private theorem weight_le_half (n : ℕ) : cliqueCost n ≤ 1/2 := by
  unfold cliqueCost; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private theorem large_cost {s : Shape} {r : Bounds}
    (flag : r.large = (if 1 < s.boundary.card then 1 else 0)) :
    cliqueCost (s.boundary.card+1) ≤ (if r.large=1 then 1/2 else cliqueCost 2) := by
  have p : 0 < s.boundary.card := by
    cases s with
    | leaf | angular | fork => simp [Shape.boundary]
    | straight c => simp [Shape.boundary,Finset.card_insertNone]
  split
  · exact weight_le_half _
  next h =>
    have sz : s.boundary.card = 1 := by split at flag <;> omega
    rw [sz]

private theorem bucket_costs (L : ℕ) :
    let j := min L 16
    cliqueCost (L+1) ≤ (if j=16 then 1/2 else cliqueCost (j+1)) ∧
    cliqueCost L ≤ (if j=16 then 1/2 else cliqueCost j) := by
  dsimp only
  by_cases big : 16 ≤ L
  · simp only [min_eq_right big,ite_true]; exact ⟨weight_le_half _,weight_le_half _⟩
  · simp [min_eq_left (by omega : L ≤ 16),show L ≠ 16 by omega]

private theorem mix_bucket {t p : ℝ} (ht : 0 < t) (hp : p < 1) (L : ℕ) :
    let j := min L 16
    straightPart j t p ≤ straightPart L t p ∧
    straightPart L t p ≤ (if j=16 then 1 else straightPart j t p) ∧
    0 ≤ straightPart L t p ∧ straightPart L t p ≤ 1 := by
  dsimp only
  have nonneg (n : ℕ) : 0 ≤ (n:ℝ)*t*(1-p) := mul_nonneg (by positivity) (sub_nonneg.mpr hp.le)
  have bound : straightPart L t p ≤ 1 := by
    unfold straightPart; rw [div_le_iff₀ (by linarith [nonneg L])]; linarith
  refine ⟨?_,?_,div_nonneg (nonneg L) (by linarith [nonneg L]),bound⟩
  · unfold straightPart
    rw [div_le_div_iff₀ (by linarith [nonneg (min L 16)]) (by linarith [nonneg L])]
    have le : ((min L 16:ℕ):ℝ) ≤ L := by exact_mod_cast min_le_left L 16
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ht.le) (sub_nonneg.mpr hp.le)]
  · split
    · exact bound
    next h => rw [min_eq_left (by omega : L ≤ 16)]

private def childPoint (t : ℝ) (row : Shape → Bounds) (c : Shape) : Sample :=
  ⟨row c,occupation t c,meanGain t c⟩

private theorem tail_transfer {sl : Sheet} (kind : sl.tail = true) {t : ℝ} (ht : 0 < t)
    {s cs} (h : AngularNode s cs) (L : ℕ) (row : Shape → Bounds)
    (child : ∀ c ∈ cs, agrees sl t c (row c)) (r : Bounds)
    (hh : scaled r.hLo ≤ fullFloor (cs.map (childPoint t row)))
    (ff :
      let pts := cs.map (childPoint t row)
      let χ := meanGain t (extendBy s L)
      let j := min L 16
      scaled r.fLo ≤ fullFloor pts+χ-(10/7)*(if j=16 then 1/2 else cliqueCost (j+1)) ∨
      ∃ l a rem, pts = l++a::rem ∧ scaled r.fLo ≤ fullFloor (l++rem)+scaled a.row.hLo+a.chi+χ-
        (10/7)*((if a.row.large=1 then 1/2 else cliqueCost 2)+(if j=16 then 1/2 else cliqueCost j))) :
    scaled r.fLo ≤ full sl t (extendBy s L) ∧ scaled r.hLo ≤ avoid sl t (extendBy s L) := by
  obtain ⟨away,direct,alt⟩ := tail_merge h ht L
  obtain ⟨wc,wr⟩ := bucket_costs L
  let f c := scaled (row c).fLo
  have charge c (hc : c ∈ cs) : f c ≤ treeSlack t c := by simpa [f,full,kind] using (child c hc).2.2.1
  have lower := map_sum_mono cs f (treeSlack t) charge
  simp only [fullFloor,List.map_map,Function.comp_def,childPoint] at hh
  change scaled r.hLo ≤ (cs.map f).sum at hh
  simp only [full,avoid,kind,ite_true]
  refine ⟨?_, hh.trans (lower.trans_eq away.symm)⟩
  rcases ff with direct' | ⟨l,a,rem,split,other⟩
  · simp only [fullFloor,List.map_map,Function.comp_def,childPoint] at direct'
    change scaled r.fLo ≤ (cs.map f).sum+_ - _ at direct'
    linarith only [direct,direct',lower,wc]
  · obtain ⟨xs,ys,hcs,hxs,hys⟩ := List.map_eq_append_iff.mp split
    obtain ⟨c,rs,hys',hc,hrem⟩ := List.map_eq_cons_iff.mp hys
    subst ys; subst cs; subst a; subst l; subst rem
    have mem : c ∈ xs++c::rs := by simp
    have small := large_cost (s := c) (r := row c) (by simpa [kind] using (child c mem).2.1)
    have ch := (child c mem).2.2.2
    simp only [avoid,kind,ite_true] at ch
    have lb := map_sum_mono (xs++rs) f (treeSlack t) (fun u hu => charge u (by
      rcases List.mem_append.mp hu with q|q
      · exact List.mem_append_left _ q
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ q)))
    have ub := alt c mem
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ub lb
    simp only [fullFloor,List.map_append,List.sum_append,List.map_map,Function.comp_def,childPoint] at other
    dsimp [f] at lb
    linarith only [other,ch,lb,wr,small,ub]

private theorem variance_transfer {sl : Sheet} (kind : sl.tail = false) {t : ℝ} (ht : 0 < t)
    {s cs} (h : AngularNode s cs) (L : ℕ) (row : Shape → Bounds)
    (child : ∀ c ∈ cs, agrees sl t c (row c)) (r : Bounds) :
    let A := scaled sl.a
    let p := occupation t s
    let u := straightPart L t p
    let pts := cs.map (childPoint t row)
    let δ := delta pts
    let F := fullFloor pts
    let H := exposedFloor pts
    let R := (1-p)*F+p*(A+H)-p*(1-p)*δ^2
    0 ≤ p → p < 1 → 0 ≤ u → u ≤ 1 → scaled r.hLo ≤ F →
    scaled r.fLo ≤ (1-u)*R+u*(A+F)-u*(1-u)*(1-meanGain t s)^2 →
    scaled r.fLo ≤ full sl t (extendBy s L) ∧ scaled r.hLo ≤ avoid sl t (extendBy s L) := by
  dsimp only
  intro pp pl up ul hh ff
  let F c := margin t (scaled sl.a) (allSets c)
  let H c := margin t (scaled sl.a) (unexposed c)
  have hf := map_sum_mono cs (fun c => scaled (row c).fLo) F (fun c hc => by
    simpa [full,kind,F] using (child c hc).2.2.1)
  have hg := map_sum_mono cs (fun c => scaled (row c).hLo) H (fun c hc => by
    simpa [avoid,kind,H] using (child c hc).2.2.2)
  obtain ⟨oe,_,_,_,ea,ra⟩ := angular_state s cs (node_profile h) ht (scaled sl.a)
  rw [← oe] at ra
  obtain ⟨_,_,_,_,es,rs⟩ := straight_state s L ht (scaled sl.a)
  rw [grow_eq_iterate]
  simp only [full,avoid,kind,Bool.false_eq_true,ite_false,es,rs,ea]
  simp only [fullFloor,List.map_map,Function.comp_def,childPoint] at hh
  change scaled r.hLo ≤ (cs.map (fun c => scaled (row c).fLo)).sum at hh
  refine ⟨?_,hh.trans hf⟩
  let p := occupation t s
  let u := straightPart L t p
  let d := delta (cs.map (childPoint t row))
  have raw : (1-p)*fullFloor (cs.map (childPoint t row))+p*(scaled sl.a+exposedFloor (cs.map (childPoint t row)))-
      p*(1-p)*d^2 ≤ margin t (scaled sl.a) (allSets s) := by
    rw [ra]
    simp only [d,delta,fullFloor,exposedFloor,childPoint,List.map_map,Function.comp_def]
    apply sub_le_sub_right
    exact add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr pl.le))
      (mul_le_mul_of_nonneg_left (add_le_add_right hg _) pp)
  apply ff.trans
  simp only [fullFloor,childPoint,List.map_map,Function.comp_def] at raw ⊢
  apply sub_le_sub_right
  exact add_le_add (mul_le_mul_of_nonneg_left raw (sub_nonneg.mpr ul))
    (mul_le_mul_of_nonneg_left (add_le_add_right hf _) up)

private theorem occupancy_bounds (s : Shape) {t : ℝ} (ht : 0 < t) :
    0 ≤ occupation t s ∧ occupation t s < 1 := by
  obtain ⟨vp,tp⟩ := exposed_positive s ht
  have nn : 0 ≤ partition t (s.transfer Polynomial.X).2 := by
    rw [partition_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg ht.le _)
  unfold occupation
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_one tp]
    unfold allSets unexposed
    rw [map_add]; linarith
  · linarith only [div_pos vp tp]

private theorem enclosure_state (sl : Sheet) (closed : Closed sl) {t : ℝ}
    (ht : 0 < t) (lo : scaled sl.lo ≤ t) (hi : t ≤ scaled sl.hi) (s : Shape) :
    ∃ r, agrees sl t s r := by
  classical
  apply angular_induction (P := fun c => ∃ r, agrees sl t c r) _ s
  intro s cs node ih L
  let row (c : Shape) := if hc : c ∈ cs then (ih c hc).choose else default
  have child c (hc : c ∈ cs) : agrees sl t c (row c) := by
    simp only [row,dite_eq_left hc]; exact (ih c hc).choose_spec
  let pts := cs.map (childPoint t row)
  let p := occupation t s
  let u := straightPart L t p
  let j : Fin 17 := ⟨min L 16,by omega⟩
  obtain ⟨op,xc,_,_,_,_⟩ := angular_state s cs (node_profile node) ht (scaled sl.a)
  have pe : angularPart pts t = p := by simpa [angularPart,odds,pts,childPoint,List.map_map,Function.comp_def,p] using op.symm
  have ce : angularPart pts t * delta pts = meanGain t s := by simpa [angularPart,odds,delta,pts,childPoint,List.map_map,Function.comp_def] using xc.symm
  have sz := (node_costs node L).1
  obtain ⟨lb,ub,un,uu⟩ := mix_bucket ht (occupancy_bounds s ht).2 L
  obtain ⟨pnew,cnew,_,_,_,_⟩ := straight_state s L ht (scaled sl.a)
  rw [← grow_eq_iterate] at pnew cnew
  change occupation t (extendBy s L) = p+(1-p)*u at pnew
  change meanGain t (extendBy s L) = meanGain t s+(1-meanGain t s)*u at cnew
  have short : pts.length ≤ 2 := by
    simp only [pts,List.length_map]; cases node <;> simp
  have old : ∀ v ∈ pts, member sl v := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact (child c hc).1
  have step := closed t lo hi pts short old j u
  dsimp only [Next] at step
  obtain ⟨r,cell,_,flag,hh,ff⟩ := step (pe ▸ lb) (pe ▸ ub)
  rw [ce,pe,← pnew,← cnew] at cell
  have fl : r.large = (if sl.tail && decide (1 < (extendBy s L).boundary.card) then 1 else 0) := by
    rw [sz,flag]
    have eq : (0 < j.val) ↔ 1 < L+1 := by dsimp [j]; omega
    by_cases h : 0 < j.val
    · simp [h,eq.mp h]
    · simp [h,mt eq.mpr h]
  refine ⟨r,cell,fl,?_⟩
  cases kind : sl.tail with
  | true =>
    simp only [kind,ite_true,ce,← cnew] at ff
    exact tail_transfer kind ht node L row child r hh ff
  | false =>
    simp only [kind,Bool.false_eq_true,ite_false] at ff
    rw [ce,pe] at ff
    exact variance_transfer kind ht node L row child r (occupancy_bounds s ht).1
      (occupancy_bounds s ht).2 un uu hh ff

theorem certified_variance (cert : Complete) (s : Shape) :
    BandBounds (allSets s) := by
  intro t A ha
  obtain ⟨closed,cover,_⟩ := cert
  obtain ⟨sl,mem,kind,lo,hi,cap⟩ := cover ha
  have ht := (band_bounds ha).1
  obtain ⟨r,ok⟩ := enclosure_state sl (closed sl mem).1 ht lo hi s
  have pos := (closed sl mem).2 r ok.1.1
  have lower := ok.2.2.1
  simp only [full,kind,Bool.false_eq_true,ite_false,margin] at lower
  have pos' : 0 < scaled r.fLo := by unfold scaled; exact div_pos (by exact_mod_cast pos) (by norm_num)
  have nn : 0 ≤ expectation t (allSets s) := by
    unfold expectation; rw [first_sum]
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.le _)) (by positivity)) (exposed_positive s ht).2.le
  linarith only [lower,pos',mul_le_mul_of_nonneg_right cap nn]

theorem certified_tail_price (cert : Complete) (s : Shape) :
    treeCost s < (7/10)*expectation (10/3) (allSets s) := by
  obtain ⟨closed,_,sl,mem,kind,lo,hi⟩ := cert
  obtain ⟨r,ok⟩ := enclosure_state sl (closed sl mem).1 (by norm_num : 0 < (10:ℝ)/3) lo hi s
  have pos := (closed sl mem).2 r ok.1.1
  have lower := ok.2.2.1
  simp only [full,kind,ite_true,treeSlack] at lower
  have pos' : 0 < scaled r.fLo := by unfold scaled; exact div_pos (by exact_mod_cast pos) (by norm_num)
  linarith

end
end FormalChemResearch.ZZ.Analysis
