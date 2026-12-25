module

public import FormalChemResearch.FancherHorowitz.Interfaces

/- Exchange arguments adapted from the archived SI-1 proof. The recursion
works on arbitrary vertex types, including the quotient by a circuit. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Exchange
open Function Finset
universe u
variable {V : Type u} {p q : V → V} {r x y z : V}

def Reach (p : V → V) (x y : V) := ∃ k, p^[k] x = y

theorem Reach.refl : Reach p x x := ⟨0, rfl⟩
theorem Reach.step : Reach p x (p x) := ⟨1, rfl⟩
theorem Reach.trans (h : Reach p x y) (g : Reach p y z) : Reach p x z := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  exact ⟨j+i, iterate_add_apply ..⟩

theorem Reach.tail (h : Reach p x y) (hne : x ≠ y) : Reach p (p x) y := by
  obtain ⟨_|n, hn⟩ := h
  · exact (hne hn).elim
  exact ⟨n, hn⟩

theorem Reach.back (h : Reach p x y) {A : V → Prop} (hy : A y)
    (hs : ∀ v, A (p v) → A v) : A x := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing x with
  | zero => exact hy
  | succ n ih => exact hs _ (ih hy)

theorem Reach.forward (h : Reach p x y) {A : V → Prop} (hx : A x)
    (hs : ∀ v, A v → A (p v)) : A y := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hs _ ih

structure RootMap (root : V) (parent : V → V) : Prop where
  fixed : parent root = root
  path (v : V) : Reach parent v root

theorem RootMap.only (h : RootMap r p) (he : p x = x) : x = r := by
  obtain ⟨n, hn⟩ := h.path x
  exact (iterate_fixed he n).symm.trans hn

theorem RootMap.anti (h : RootMap r p) (a : Reach p x y) (b : Reach p y x) : x = y := by
  by_contra he
  have t := (a.tail he).trans b
  have hrev : Reach p r x := by
    apply (h.path x).forward (A := fun z => Reach p z x) .refl
    intro z hz
    by_cases e : z = x
    · subst z; exact t
    exact hz.tail e
  obtain ⟨k, hk⟩ := hrev
  have ex := (iterate_fixed h.fixed k).symm.trans hk
  obtain ⟨j, hj⟩ := a
  rw [← ex, iterate_fixed h.fixed] at hj
  exact he (ex.symm.trans hj)

def RootedRows (rows : V → V → V) : Prop := ∀ root, RootMap root (rows root)

variable [DecidableEq V]

def mix (columns : Finset V) (old new : V → V) : V → V :=
  fun v => if v ∈ columns then new v else old v

/-- A cyclic redistribution of the selected columns among distinct roots
must leave every entry unchanged whenever it preserves rootedness. -/
def SwapFree (R : V → V → V) : Prop :=
  ∀ (J : Type u) [Fintype J] (roots : J → V), roots.Injective →
    ∀ σ : Equiv.Perm J, (∀ i j, Reach σ i j) →
    ∀ columns : Finset V, (∀ i, roots i ∉ columns) →
    (∀ i, RootMap (roots (σ i)) (mix columns (R (roots (σ i))) (R (roots i)))) →
    ∀ i, ∀ v ∈ columns, R (roots i) v = R (roots (σ i)) v

def PairRigid (R : V → V → V) : Prop :=
  ∀ i j (cols : Finset V), i ∉ cols → j ∉ cols →
    RootMap i (mix cols (R i) (R j)) → RootMap j (mix cols (R j) (R i)) →
    ∀ v ∈ cols, R i v = R j v

variable {P : V → V → V}
theorem SwapFree.pair (h : SwapFree P) : PairRigid P := by
  intro r s S hr hs h₁ h₂ x hx
  by_cases he : r = s
  · rw [he]
  let a : ULift.{u} Bool → V := fun b => if b.down then s else r
  let e : Equiv.Perm (ULift.{u} Bool) :=
    ⟨fun b => ⟨!b.down⟩, fun b => ⟨!b.down⟩, by rintro ⟨_|_⟩ <;> rfl, by rintro ⟨_|_⟩ <;> rfl⟩
  have ha : Injective a := by
    rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [a, he, Ne.symm he]
  have hc : ∀ i j, Reach e i j := by
    rintro ⟨_|_⟩ ⟨_|_⟩
    · exact .refl
    · exact .step
    · exact .step
    · exact .refl
  exact h _ a ha e hc S (by rintro ⟨_|_⟩; exact hr; exact hs)
    (by rintro ⟨_|_⟩; exact h₂; exact h₁) ⟨false⟩ x hx

def Used (R : V → V → V) (a b : V) := ∃ root, a ≠ root ∧ R root a = b

def Prefers (R : V → V → V) (a first alt : V) :=
  first ≠ alt ∧ Used R a alt ∧
    ∃ root, a ≠ root ∧ R root a = first ∧ ¬ Reach (R root) alt a

def Acyclic (rel : V → V → Prop) : Prop :=
  ∀ nodes : Finset V, nodes.Nonempty → ∃ source ∈ nodes, ∀ j ∈ nodes, ¬ rel j source

structure Circuit (V : Type u) [DecidableEq V] where
  c : Finset V
  f : V → V
  ne : Finset.Nonempty c
  closed (i : V) : i ∈ c → f i ∈ c
  moves (i : V) : i ∈ c → f i ≠ i
  orbit (i : V) : i ∈ c → ∀ j ∈ c, Reach f i j

theorem findCycle (S : Finset V) (hs : S.Nonempty) (f : V → V)
    (hf : ∀ v ∈ S, f v ∈ S) (hm : ∀ v ∈ S, f v ≠ v) :
    ∃ C : Circuit V, C.c ⊆ S ∧ C.f = f := by
  classical
  let A := S.powerset.filter fun t => t.Nonempty ∧ ∀ v ∈ t, f v ∈ t
  obtain ⟨c, hc, hmin⟩ := exists_min_image A card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hs, hf⟩⟩
  obtain ⟨hsub, hn, hcl⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp hsub
  refine ⟨⟨c, f, hn, hcl, fun v hv => hm v (sub hv), ?_⟩, sub, rfl⟩
  intro a ha b hb
  let t := c.filter (Reach f a)
  have htc : t ⊆ c := filter_subset ..
  have ht : t ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (htc.trans sub),
      ⟨a, mem_filter.mpr ⟨ha, .refl⟩⟩, ?_⟩
    intro v hv
    obtain ⟨hv, hr⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hcl v hv, hr.trans .step⟩
  have he := eq_of_subset_of_card_le htc (hmin t ht)
  exact (mem_filter.mp (show b ∈ t from he.symm ▸ hb)).2

theorem Circuit.size (C : Circuit V) : 2 ≤ C.c.card := by
  obtain ⟨v, hv⟩ := C.ne
  exact one_lt_card.mpr ⟨_, C.closed _ hv, v, hv, C.moves _ hv⟩

theorem Circuit.index (C : Circuit V) :
    ∃ e : Equiv.Perm C.c, (∀ i, (e i).val = C.f i) ∧ ∀ i j, Reach e i j := by
  let g : C.c → C.c := fun i => ⟨C.f i, C.closed i i.property⟩
  have ho (i j : C.c) : Reach g i j := by
    obtain ⟨k, hk⟩ := C.orbit i i.property j j.property
    refine ⟨k, Subtype.ext ?_⟩
    have h : ∀ n, (g^[n] i).val = C.f^[n] i.val := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg C.f ih
    exact (h k).trans hk
  have sur : Surjective g := by
    intro i
    obtain ⟨k, hk⟩ := ho (g i) i
    exact ⟨g^[k] i, by rw [← iterate_succ_apply' g k i, iterate_succ_apply, hk]⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr sur, sur⟩, fun _ => rfl, ho⟩

theorem replace_one (hp : RootMap r p) (hx : x ≠ r) (hy : ¬ Reach p (q x) x) :
    RootMap r (mix {x} p q) := by
  let A := fun v => Reach (mix {x} p q) v r
  have step (v) (hne : v ≠ x) (hv : A (p v)) : A v := by
    apply Reach.step.trans
    simpa [mix, hne, A] using hv
  have hq : A (q x) := by
    apply (hp.path (q x)).back (A := fun v => ¬ Reach p v x → A v) (fun _ => .refl) _ hy
    intro v h h'
    exact step v (fun e => h' (e ▸ Reach.refl)) (h fun g => h' (Reach.step.trans g))
  have ax : A x := Reach.step.trans (by simpa [mix, A] using hq)
  refine ⟨by simp [mix, hx.symm, hp.fixed], fun v => (hp.path v).back (A := A) .refl ?_⟩
  intro w hw
  by_cases e : w = x
  · exact e.symm ▸ ax
  exact step w e hw

theorem csf_pref_acyclic (ht : RootedRows P) (hc : SwapFree P) (x : V) :
    Acyclic (Prefers P x) := by
  classical
  intro S hs
  by_contra! hn
  have aux (v : V) : ∃ w, v ∈ S → w ∈ S ∧ Prefers P x w v := by
    by_cases h : v ∈ S
    · obtain ⟨w, hw, hr⟩ := hn v h
      exact ⟨w, fun _ => ⟨hw, hr⟩⟩
    exact ⟨v, fun h' => (h h').elim⟩
  choose f hf using aux
  obtain ⟨C, hsub, hcf⟩ := findCycle S hs f (fun v h => (hf v h).1)
    (fun v h => (hf v h).2.1)
  obtain ⟨e, he, hor⟩ := C.index
  have w (i : C.c) : ∃ r, x ≠ r ∧ P r x = (e i).val ∧ ¬ Reach (P r) i.val x := by
    rw [he, hcf]
    exact (hf _ (hsub i.property)).2.2.2
  choose a ha hp hn using w
  have inj : Injective a := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hp, ← hp, h]
  have h := hc _ a inj e hor {x} (fun i => by simp [(ha i).symm])
    (fun i => replace_one (ht _) (ha _) (by rw [hp]; exact hn _))
  obtain ⟨v, hv⟩ := C.ne
  let i : C.c := ⟨v, hv⟩
  have eq := h i x (mem_singleton_self _)
  rw [hp, hp, he (e i)] at eq
  exact C.moves _ (e i).property eq.symm

section

variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Circuit V}
  {r s x y z w e : V} {p q : V → V}

structure CutAt (ring : Circuit V) (parent : V → V) (exit : V) : Prop where
  mem : exit ∈ ring.c
  miss : parent exit ≠ ring.f exit
  rest (i : V) : i ∈ ring.c → i ≠ exit → parent i = ring.f i

def EdmondsModule (R : V → V → V) (ring : Circuit V) : Prop :=
  ∀ i, ∃ exit, CutAt ring (R i) exit

theorem RootMap.missing (ht : RootMap r p) (C : Circuit V) : ∃ e ∈ C.c, p e ≠ C.f e := by
  by_contra! h
  obtain ⟨x, hx⟩ := C.ne
  have hr := (ht.path x).forward (A := fun v => v ∈ C.c) hx
    (fun v hv => by rw [h _ hv]; exact C.closed _ hv)
  exact C.moves _ hr ((h _ hr).symm.trans ht.fixed)

/- From a missing tail v, propagate "reaches v in the tree" once around the
cycle. Two missing tails would then be mutually reachable. -/
theorem Circuit.module_of_maximal (ht : RootedRows P)
    (h : ∀ x ∈ C.c, ∀ r, P r x ≠ C.f x → Reach (P r) (C.f x) x) :
    EdmondsModule P C := by
  intro r
  have all (v) (hv : v ∈ C.c) (hm : P r v ≠ C.f v) (u) (hu : u ∈ C.c) :
      Reach (P r) u v := by
    apply (C.orbit v hv u hu).forward (A := fun b => b ∈ C.c ∧ Reach (P r) b v)
      ⟨hv, .refl⟩ _ |>.2
    rintro b ⟨hb, hr⟩
    refine ⟨C.closed _ hb, ?_⟩
    by_cases he : P r b = C.f b
    · rw [← he]
      exact hr.tail (by rintro rfl; exact hm he)
    exact (h _ hb _ he).trans hr
  obtain ⟨v, hv, hm⟩ := (ht r).missing C
  refine ⟨v, hv, hm, fun u hu hne => ?_⟩
  by_contra hm'
  exact hne ((ht r).anti (all v hv hm u hu) (all u hu hm' v hv))

theorem pref_acyclic_exists_edmondsModule [Fintype V] (ht : RootedRows P)
    (h : ∀ x, Acyclic (Prefers P x)) (hn : 2 ≤ Fintype.card V) :
    ∃ C : Circuit V, EdmondsModule P C := by
  classical
  have hu : 1 < (univ : Finset V).card := by rw [card_univ]; exact hn
  obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp hu
  have aux (x : V) : ∃ y, Used P x y ∧ ∀ z, Used P x z → ¬ Prefers P x z y := by
    obtain ⟨r, hr⟩ : ∃ r, x ≠ r := by
      by_cases e : x = a
      · exact ⟨b, e.symm ▸ hab⟩
      exact ⟨a, e⟩
    obtain ⟨y, hy, hm⟩ := h x (univ.filter (Used P x))
      ⟨P r x, mem_filter.mpr ⟨mem_univ _, r, hr, rfl⟩⟩
    exact ⟨y, (mem_filter.mp hy).2, fun z hz => hm z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  choose f hf hg using aux
  have hne (x) : f x ≠ x := by
    obtain ⟨r, hr, he⟩ := hf x
    exact fun eq => hr ((ht r).only (he.trans eq))
  obtain ⟨C, _, he⟩ := findCycle univ ⟨a, mem_univ _⟩ f (fun _ _ => mem_univ _)
    (fun x _ => hne x)
  refine ⟨C, Circuit.module_of_maximal ht ?_⟩
  rw [he]
  intro x _ r hm
  by_cases e : x = r
  · subst x; exact (ht r).path _
  by_contra hn'
  exact hg x _ ⟨r, e, rfl⟩ ⟨hm, hf x, r, e, rfl, hn'⟩

theorem CutAt.back (b : CutAt C p e) {A : V → Prop} (he : A e)
    (hs : ∀ v ∈ C.c, A (p v) → A v) (hx : x ∈ C.c) : A x := by
  apply (C.orbit x hx e b.mem).back (A := fun v => v ∈ C.c → A v) (fun _ => he) _ hx
  intro v h hv
  by_cases he' : v = e
  · exact he'.symm ▸ he
  apply hs _ hv
  rw [b.rest _ hv he']
  exact h (C.closed _ hv)

theorem CutAt.path (b : CutAt C p e) (hx : x ∈ C.c) : Reach p x e :=
  b.back (A := fun v => Reach p v e) .refl (fun _ _ h => Reach.step.trans h) hx

theorem CutAt.root (b : CutAt C p e) (ht : RootMap r p) (hr : r ∈ C.c) : r = e := by
  by_contra h
  exact C.moves _ hr ((b.rest _ hr h).symm.trans ht.fixed)

theorem CutAt.exit (b : CutAt C p e) (ht : RootMap r p) (hne : e ≠ r) : p e ∉ C.c :=
  fun h => hne (ht.only (ht.anti (b.path h) .step))

theorem CutAt.leaves (b : CutAt C p e) (hx : x ∈ C.c) (hy : p x ∉ C.c) :
    x = e := by
  by_contra h
  exact hy (by rw [b.rest _ hx h]; exact C.closed _ hx)

theorem CutAt.noReturn (b : CutAt C p e) (ht : RootMap r p)
    (hx : x ∈ C.c) (hy : y ∉ C.c) (hxy : Reach p x y) (hz : z ∈ C.c) :
    ¬ Reach p y z := by
  have h : y ∈ C.c ∨ Reach p e y := by
    apply hxy.forward (A := fun v => v ∈ C.c ∨ Reach p e v) (.inl hx)
    intro v hv
    rcases hv with hv | hv
    · by_cases he : v = e
      · subst v; exact .inr .step
      exact .inl (by rw [b.rest _ hv he]; exact C.closed _ hv)
    exact .inr (hv.trans .step)
  intro h'
  exact hy ((ht.anti (h.resolve_left hy) (h'.trans (b.path hz))) ▸ b.mem)

theorem edmondsModule_chordless_and_no_reentry (ht : RootedRows P) (hm : EdmondsModule P C) :
    (∀ x ∈ C.c, ∀ y ∈ C.c, Used P x y → y = C.f x) ∧
    ∀ r x, x ∈ C.c → ∀ y, y ∉ C.c → Reach (P r) x y →
      ∀ z ∈ C.c, ¬ Reach (P r) y z := by
  constructor
  · rintro x hx _ hy ⟨r, hr, rfl⟩
    obtain ⟨e, b⟩ := hm r
    apply b.rest _ hx
    rintro rfl
    exact b.exit (ht r) hr hy
  intro r x hx y hy h z hz
  obtain ⟨e, b⟩ := hm r
  exact b.noReturn (ht r) hx hy h hz

theorem RootMap.change (hp : RootMap r p) (hq : q r = r)
    (h : ∀ v, q v ≠ p v → Reach q v r) : RootMap r q := by
  refine ⟨hq, fun v => (hp.path v).back (A := fun w => Reach q w r) .refl ?_⟩
  intro w hw
  by_cases he : q w = p w
  · exact Reach.step.trans (he.symm ▸ hw)
  exact h _ he

theorem mix_inside [Fintype V] (ht : RootedRows P) (hm : EdmondsModule P C)
    (hr : r ∈ C.c) (hs : s ∈ C.c) :
    RootMap r (mix C.cᶜ (P r) (P s)) := by
  obtain ⟨e, b⟩ := hm r
  let q := mix C.cᶜ (P r) (P s)
  have h (x) (hx : x ∈ C.c) : Reach q x r := by
    apply b.back (A := fun v => Reach q v r) (by rw [← b.root (ht r) hr]; exact .refl) _ hx
    intro v hv hp
    exact Reach.step.trans (by simpa [q, mix, hv] using hp)
  refine ⟨by simp [mix, hr, (ht r).fixed], fun x =>
    ((ht s).path x).back (A := fun v => Reach q v r) (h s hs) ?_⟩
  intro v hv
  by_cases he : v ∈ C.c
  · exact h _ he
  exact Reach.step.trans (by simpa [q, mix, he] using hv)

theorem edmondsModule_roots_agree_outside [Fintype V] (ht : RootedRows P) (hp : PairRigid P)
    (hm : EdmondsModule P C) (hr : r ∈ C.c) (hs : s ∈ C.c) (hx : x ∉ C.c) :
    P r x = P s x :=
  hp r s C.cᶜ (by simp [hr]) (by simp [hs]) (mix_inside ht hm hr hs)
    (mix_inside ht hm hs hr) x (mem_compl.mpr hx)

theorem edmondsModule_unique_in (ht : RootedRows P) (hp : PairRigid P)
    (hm : EdmondsModule P C) (hw : w ∉ C.c) (hx : x ∈ C.c) (hy : y ∈ C.c)
    (ha : Used P w x) (hb : Used P w y) : x = y := by
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨s, hs, rfl⟩ := hb
  obtain ⟨_, b⟩ := hm r
  obtain ⟨_, d⟩ := hm s
  exact hp r s {w} (by simp [hr.symm]) (by simp [hs.symm])
    (replace_one (ht r) hr fun h => b.noReturn (ht r) hy hw h hx .step)
    (replace_one (ht s) hs fun h => d.noReturn (ht s) hx hw h hy .step)
    w (mem_singleton_self _)

theorem mix_exit (ht : RootedRows P) (hm : EdmondsModule P C) (hw : w ∉ C.c)
    (hx : x ∈ C.c) (hy : y ∈ C.c) (ha : P r x = w) (hb : P s y = w) :
    r ∉ C.c ∧ RootMap r (mix C.c (P r) (P s)) := by
  obtain ⟨e, b⟩ := hm r
  obtain ⟨d, g⟩ := hm s
  have ex := b.leaves hx (ha.symm ▸ hw)
  have ey := g.leaves hy (hb.symm ▸ hw)
  subst e d
  have hr : r ∉ C.c := by
    intro h
    have eq := b.root (ht r) h
    subst x
    exact hw (ha ▸ (ht r).fixed.symm ▸ h)
  let q := mix C.c (P r) (P s)
  have reach : Reach q w r := by
    apply ((ht r).path w).back (A := fun v => Reach (P r) w v → Reach q v r)
      (fun _ => .refl) _ .refl
    intro v hv hv'
    have hn : v ∉ C.c := fun hv'' =>
      b.noReturn (ht r) hx hw (ha ▸ Reach.step) hv'' hv'
    exact Reach.step.trans (by simpa [q, mix, hn] using hv (hv'.trans .step))
  refine ⟨hr, (ht r).change (by simp [mix, hr, (ht r).fixed]) ?_⟩
  intro v h
  have hv : v ∈ C.c := by by_contra hn; exact h (by simp [mix, hn])
  apply g.back (A := fun a => Reach q a r) _ _ hv
  · exact Reach.step.trans (by simpa [q, mix, hy, hb] using reach)
  intro a ha' h'
  exact Reach.step.trans (by simpa [q, mix, ha'] using h')

theorem edmondsModule_unique_out (ht : RootedRows P) (hp : PairRigid P)
    (hm : EdmondsModule P C) (hw : w ∉ C.c) (hx : x ∈ C.c) (hy : y ∈ C.c)
    (ha : Used P x w) (hb : Used P y w) : x = y := by
  obtain ⟨r, _, ha⟩ := ha
  obtain ⟨s, _, hb⟩ := hb
  obtain ⟨hr, h⟩ := mix_exit ht hm hw hx hy ha hb
  obtain ⟨hs, g⟩ := mix_exit ht hm hw hy hx hb ha
  obtain ⟨_, b⟩ := hm s
  have eq := (hp r s _ hr hs h g x hx).symm.trans ha
  exact (b.leaves hx (eq.symm ▸ hw)).trans (b.leaves hy (hb.symm ▸ hw)).symm

end

end FormalChemResearch.FancherHorowitz.Exchange
