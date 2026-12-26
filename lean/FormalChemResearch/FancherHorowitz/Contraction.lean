module

public import FormalChemResearch.FancherHorowitz.Exchange

/- Exchange arguments adapted from the archived SI-1 proof. The recursion
works on arbitrary vertex types, including the quotient by a circuit. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Exchange
open Finset Function
noncomputable section
variable {V : Type*} [DecidableEq V] {P : V → V → V} {p q : V → V} {x y r s e : V}
namespace Circuit
variable (C : Circuit V)

abbrev QuotientV := Option (Subtype fun v => v ∉ C.c)

def proj (v : V) : C.QuotientV :=
  if mem : v ∈ C.c then none else some ⟨v,mem⟩

def rep (v : C.QuotientV) : V := v.elim C.ne.choose Subtype.val

@[simp] theorem proj_in (h : x ∈ C.c) : C.proj x = none := by simp [proj, h]
theorem proj_out (h : x ∉ C.c) : C.proj x = some ⟨x,h⟩ := by simp [proj, h]
@[simp] theorem proj_rep (i : C.QuotientV) : C.proj (C.rep i) = i := by
  cases i with
  | none => exact C.proj_in C.ne.choose_spec
  | some x => exact C.proj_out x.property

theorem rep_proj (h : x ∉ C.c) : C.rep (C.proj x) = x := by rw [C.proj_out h]; rfl

theorem same (h : C.proj x = C.proj y) : x = y ∨ (x ∈ C.c ∧ y ∈ C.c) := by
  by_cases hx : x ∈ C.c <;> by_cases hy : y ∈ C.c
  · exact .inr ⟨hx,hy⟩
  · rw [C.proj_in hx, C.proj_out hy] at h; contradiction
  · rw [C.proj_out hx, C.proj_in hy] at h; contradiction
  exact .inl (by rw [← C.rep_proj hx, h, C.rep_proj hy])

open scoped Classical in
def gap (row : V → V) := if h : ∃ e, CutAt C row e then h.choose else C.ne.choose

def pack (row : V → V) : C.QuotientV → C.QuotientV
  | some v => C.proj (row v.val)
  | none => C.proj (row (C.gap row))

def shrink (rows : V → V → V) := fun i => C.pack (rows (C.rep i))

theorem pack_out (p : V → V) (hx : x ∉ C.c) :
    C.pack p (C.proj x) = C.proj (p x) := by rw [C.proj_out hx]; rfl

theorem card [Fintype V] : Fintype.card C.QuotientV = Fintype.card V - C.c.card + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun v => v ∈ C.c), Fintype.card_coe]

end Circuit
variable {C : Circuit V}

theorem CutAt.gap (b : CutAt C p e) : C.gap p = e := by
  have h : ∃ v, CutAt C p v := ⟨_,b⟩
  rw [Circuit.gap, dite_eq_left h]
  by_contra he
  exact h.choose_spec.miss (b.rest _ h.choose_spec.mem he)

theorem CutAt.pack_in (b : CutAt C p e) : C.pack p none = C.proj (p e) := by
  rw [Circuit.pack, b.gap]

theorem CutAt.pack_step (b : CutAt C p e) (v : V) :
    C.proj (p v) = C.proj v ∨ C.pack p (C.proj v) = C.proj (p v) := by
  by_cases hv : v ∈ C.c
  · rw [C.proj_in hv]
    by_cases h : v = e
    · subst v; exact .inr b.pack_in
    exact .inl (by rw [b.rest _ hv h, C.proj_in (C.closed _ hv)])
  exact .inr (C.pack_out _ hv)

theorem CutAt.contract (b : CutAt C p e) (ht : RootMap r p) :
    RootMap (C.proj r) (C.pack p) := by
  constructor
  · by_cases hr : r ∈ C.c
    · rw [C.proj_in hr, b.pack_in, ← b.root ht hr, ht.fixed, C.proj_in hr]
    rw [C.pack_out _ hr, ht.fixed]
  intro i
  rw [← C.proj_rep i]
  apply (ht.path _).back (A := fun v => Reach (C.pack p) (C.proj v) (C.proj r)) .refl
  intro v hv
  rcases b.pack_step v with h|h
  · rwa [h] at hv
  exact Reach.step.trans (h.symm ▸ hv)

theorem CutAt.expand (b : CutAt C p e) (hr : p r = r)
    (ht : RootMap (C.proj r) (C.pack p)) : RootMap r p := by
  let A (i : C.QuotientV) := ∀ v, C.proj v = i → Reach p v r
  have base : A (C.proj r) := by
    intro v hv
    rcases C.same hv with h|⟨h,h'⟩
    · subst v; exact .refl
    have he : r = e := by
      by_contra hn
      exact C.moves _ h' ((b.rest _ h' hn).symm.trans hr)
    rw [he]; exact b.path h
  refine ⟨hr, fun v => (ht.path (C.proj v)).back (A := A) base ?_ v rfl⟩
  rintro _ h x rfl
  by_cases hx : x ∈ C.c
  · rw [C.proj_in hx, b.pack_in] at h
    exact (b.path hx).trans (Reach.step.trans (h _ rfl))
  exact Reach.step.trans (h _ (C.pack_out _ hx).symm)

theorem shrink_rows (ht : RootedRows P) (hm : EdmondsModule P C) : RootedRows (C.shrink P) := by
  intro i
  obtain ⟨e,b⟩ := hm (C.rep i)
  have h := b.contract (ht _)
  rw [C.proj_rep] at h
  exact h

theorem shrink_proj [Fintype V] (ht : RootedRows P) (hp : PairRigid P)
    (hm : EdmondsModule P C) (r : V) :
    C.shrink P (C.proj r) = C.pack (P r) := by
  unfold Circuit.shrink
  by_cases hr : r ∈ C.c
  · let s := C.rep (C.proj r)
    have hs : s ∈ C.c := by unfold s; rw [C.proj_in hr]; exact C.ne.choose_spec
    funext i
    cases i with
    | none =>
      obtain ⟨e,b⟩ := hm r
      obtain ⟨d,g⟩ := hm s
      change C.pack (P s) none = _
      rw [g.pack_in, b.pack_in, ← g.root (ht s) hs, ← b.root (ht r) hr,
        (ht s).fixed, (ht r).fixed, C.proj_in hr, C.proj_in hs]
    | some x =>
      exact congrArg C.proj (edmondsModule_roots_agree_outside ht hp hm hs hr x.property)
  rw [C.rep_proj hr]

variable [Fintype V]

def Circuit.pull (ring : Circuit V) (columns : Finset ring.QuotientV) :=
  Finset.univ.filter (fun i => ring.proj i ∈ columns)

@[simp] theorem Circuit.mem_pull {S : Finset C.QuotientV} : x ∈ C.pull S ↔ C.proj x ∈ S := by
  simp [Circuit.pull]

/-- Pulling a column set back along projection exchanges either the entire
cycle or none of it. Packing commutes with that exchange. -/
theorem pack_mix (hm : EdmondsModule P C) (r s : V) (S : Finset C.QuotientV) :
    (∃ e, CutAt C (mix (C.pull S) (P r) (P s)) e) ∧
    C.pack (mix (C.pull S) (P r) (P s)) = mix S (C.pack (P r)) (C.pack (P s)) := by
  let p := mix (C.pull S) (P r) (P s)
  let t := if none ∈ S then s else r
  obtain ⟨e,b⟩ := hm t
  have he (v) (hv : v ∈ C.c) : p v = P t v := by
    by_cases hn : none ∈ S <;> simp [p, mix, C.proj_in hv, t, hn]
  have g : CutAt C p e :=
    ⟨b.mem, by rw [he _ b.mem]; exact b.miss,
      fun v hv hn => (he _ hv).trans (b.rest _ hv hn)⟩
  refine ⟨⟨_,g⟩, ?_⟩
  change C.pack p = _
  funext i
  cases i with
  | none =>
    rw [g.pack_in, he _ b.mem, ← b.pack_in]
    by_cases hn : none ∈ S <;> simp [mix, t, hn]
  | some v =>
    by_cases hv : some v ∈ S <;> simp [Circuit.pack, p, mix, C.proj_out v.property, hv]

theorem expand_mix (ht : RootedRows P) (hm : EdmondsModule P C)
    {i j : C.QuotientV} {S : Finset C.QuotientV} (hi : i ∉ S)
    (h : RootMap i (mix S (C.shrink P i) (C.shrink P j))) :
    RootMap (C.rep i) (mix (C.pull S) (P (C.rep i)) (P (C.rep j))) := by
  obtain ⟨⟨_,b⟩, he⟩ := pack_mix hm (C.rep i) (C.rep j) S
  apply b.expand (by simp [mix, hi, (ht _).fixed])
  rw [C.proj_rep, he]
  exact h

theorem pack_agree (hm : EdmondsModule P C) {S : Finset C.QuotientV}
    (h : ∀ x ∈ C.pull S, P r x = P s x) (i) (hi : i ∈ S) :
    C.pack (P r) i = C.pack (P s) i := by
  have eq : mix (C.pull S) (P s) (P r) = P s := by
    funext v
    by_cases hv : v ∈ C.pull S
    · simp [mix, hv, h _ hv]
    simp [mix, hv]
  have he := (pack_mix hm s r S).2
  rw [eq] at he
  simpa [mix, hi] using (congrFun he i).symm

theorem shrink_csf (ht : RootedRows P) (hm : EdmondsModule P C) (hc : SwapFree P) :
    SwapFree (C.shrink P) := by
  intro I _ a ha e ho S hs h i
  have hg := hc I (C.rep ∘ a) ((show LeftInverse C.proj C.rep from C.proj_rep).injective.comp ha)
    e ho (C.pull S) (by intro j; simp [hs]) (fun j => expand_mix ht hm (hs _) (h j))
  exact pack_agree hm (hg i)

theorem shrink_pair (ht : RootedRows P) (hm : EdmondsModule P C) (hp : PairRigid P) :
    PairRigid (C.shrink P) := by
  intro i j S hi hj h g
  exact pack_agree hm (hp _ _ (C.pull S) (by simp [hi]) (by simp [hj])
    (expand_mix ht hm hi h) (expand_mix ht hm hj g))

end

open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Circuit V}
  {x y z w r : V} {p : V → V}

omit [DecidableEq V] in
theorem Used.ne (h : Used P x y) (ht : RootedRows P) : x ≠ y := by
  obtain ⟨r,hr,rfl⟩ := h
  exact fun e => hr ((ht r).only e.symm)

theorem cycle_arc (ht : RootedRows P) (hm : EdmondsModule P C) (hx : x ∈ C.c) :
    Used P x (C.f x) := by
  obtain ⟨e,b⟩ := hm (C.f x)
  have h := b.root (ht _) (C.closed _ hx)
  subst e
  exact ⟨_, (C.moves _ hx).symm, b.rest _ hx (C.moves _ hx).symm⟩

theorem proj_injective (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (ha : Used P x y) (hb : Used P z w) (hn : C.proj x ≠ C.proj y)
    (h : C.proj x = C.proj z) (g : C.proj y = C.proj w) : x = z ∧ y = w := by
  rcases C.same h with rfl|⟨hx,hz⟩
  · refine ⟨rfl, ?_⟩
    rcases C.same g with he|⟨hy,hw⟩
    · exact he
    exact edmondsModule_unique_in ht hp hm
      (fun hx => hn (by rw [C.proj_in hx, C.proj_in hy])) hy hw ha hb
  have hy : y ∉ C.c := fun hy => hn (by rw [C.proj_in hx, C.proj_in hy])
  have he := (C.same g).resolve_right (fun t => hy t.1)
  subst w
  exact ⟨edmondsModule_unique_out ht hp hm hy hx hz ha hb, rfl⟩

variable [Fintype V]

theorem proj_arc (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (ha : Used P x y) (hn : C.proj x ≠ C.proj y) :
    Used (C.shrink P) (C.proj x) (C.proj y) := by
  obtain ⟨r,_,rfl⟩ := ha
  obtain ⟨_,b⟩ := hm r
  have he := (b.pack_step x).resolve_left hn.symm
  rw [← shrink_proj ht hp hm] at he
  refine ⟨_, ?_, he⟩
  intro h
  rw [h, (shrink_rows ht hm _).fixed] at he
  exact hn (h.trans he)

omit [Fintype V] in
theorem preimage_arc (ht : RootedRows P) (hm : EdmondsModule P C)
    {i j : C.QuotientV} (ha : Used (C.shrink P) i j) :
    ∃ x y, Used P x y ∧ C.proj x = i ∧ C.proj y = j := by
  have hn := ha.ne (shrink_rows ht hm)
  obtain ⟨r,_,rfl⟩ := ha
  suffices ∃ x, C.proj x = i ∧ C.proj (P (C.rep r) x) = C.shrink P r i by
    obtain ⟨x,hx,hy⟩ := this
    refine ⟨x,_,⟨C.rep r,?_,rfl⟩,hx,hy⟩
    intro h
    rw [h, (ht _).fixed] at hy
    exact hn (hx.symm.trans ((congrArg C.proj h).trans hy))
  cases i with
  | none =>
    obtain ⟨e,b⟩ := hm (C.rep r)
    exact ⟨e, C.proj_in b.mem, b.pack_in.symm⟩
  | some x => exact ⟨x.val, C.proj_out x.property, rfl⟩

open scoped Classical in

def support (rows : V → V → V) : Finset (V × V) :=
  univ.filter (fun edge => Used rows edge.fst edge.snd)

omit [DecidableEq V] in
@[simp] theorem mem_support {a : V × V} : a ∈ support P ↔ Used P a.1 a.2 := by
  classical
  simp [support]

/-- Projection restricts to a bijection on the non-cycle support arcs. -/
theorem support_arc_bijOn (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C) :
    Set.BijOn (fun a : V × V => (C.proj a.1, C.proj a.2))
      (↑((support P).filter fun a => C.proj a.1 ≠ C.proj a.2))
      (↑(support (C.shrink P))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_support.mpr (proj_arc ht hp hm (mem_support.mp ha) h)
  · intro a ha b hb h
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := proj_injective ht hp hm (mem_support.mp ha)
      (mem_support.mp (mem_filter.mp hb).1) hn (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Prod.ext h₁ h₂
  · intro b hb
    have ha := mem_support.mp hb
    obtain ⟨x,y,h,hx,hy⟩ := preimage_arc ht hm ha
    exact ⟨(x,y), mem_filter.mpr ⟨mem_support.mpr h, fun e =>
      ha.ne (shrink_rows ht hm) (hx.symm.trans (e.trans hy))⟩, Prod.ext hx hy⟩

theorem support_card_contract (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C) :
    (support P).card = (support (C.shrink P)).card + C.c.card := by
  let d (a : V × V) := C.proj a.1 ≠ C.proj a.2
  rw [← card_filter_add_card_filter_not (s := support P) d]
  congr 1
  · have h := support_arc_bijOn ht hp hm
    exact card_nbij _ h.1 h.2.1 h.2.2
  · symm
    apply card_bij (fun v _ => (v, C.f v))
    · intro v hv
      refine mem_filter.mpr ⟨mem_support.mpr (cycle_arc ht hm hv), ?_⟩
      simp [d, C.proj_in hv, C.proj_in (C.closed _ hv)]
    · intro v _ w _ h
      exact congrArg Prod.fst h
    rintro ⟨x,y⟩ ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h : Used P x y := mem_support.mp ha
    obtain ⟨hx,hy⟩ := (C.same (not_not.mp he)).resolve_left (h.ne ht)
    exact ⟨x,hx, Prod.ext rfl ((edmondsModule_chordless_and_no_reentry ht hm).1
      _ hx _ hy h).symm⟩

end

end FormalChemResearch.FancherHorowitz.Exchange
