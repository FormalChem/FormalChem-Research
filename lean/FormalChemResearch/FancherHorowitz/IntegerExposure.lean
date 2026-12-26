module

public import FormalChemResearch.FancherHorowitz.Contraction

/- Exchange arguments adapted from the archived SI-1 proof. The recursion
works on arbitrary vertex types, including the quotient by a circuit. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Exchange
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Circuit V}
  {p q : V → V} {r e d x : V}

def Supported (rows : V → V → V) (parent : V → V) : Prop :=
  ∀ a, a = parent a ∨ Used rows a (parent a)

omit [DecidableEq V] in
theorem rows_fit (ht : RootedRows P) (r : V) : Supported P (P r) := by
  intro v
  by_cases h : v = r
  · subst v; exact .inl (ht r).fixed.symm
  exact .inr ⟨_,h,rfl⟩

omit [DecidableEq V] in
theorem Supported.external (hf : Supported P p) (ht : RootMap r p)
    (he : e ≠ r) : Used P e (p e) :=
  (hf e).resolve_left fun h => he (ht.only h.symm)

theorem pack_injective (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (t : RootMap r p) (u : RootMap r q) (a : Supported P p) (g : Supported P q)
    (b : CutAt C p e) (c : CutAt C q d) (h : C.pack p = C.pack q) : p = q := by
  have he : e = d ∧ p e = q d := by
    by_cases hr : r ∈ C.c
    · rw [← b.root t hr, ← c.root u hr, t.fixed, u.fixed]; exact ⟨rfl,rfl⟩
    have er : e ≠ r := fun h => hr (h ▸ b.mem)
    have dr : d ≠ r := fun h => hr (h ▸ c.mem)
    exact proj_injective ht hp hm (a.external t er) (g.external u dr)
      (by rw [C.proj_in b.mem, C.proj_out (b.exit t er)]; simp)
      (by rw [C.proj_in b.mem, C.proj_in c.mem])
      (b.pack_in.symm.trans ((congrFun h none).trans c.pack_in))
  obtain ⟨rfl,he⟩ := he
  funext v
  by_cases hv : v ∈ C.c
  · by_cases hve : v = e
    · subst v; exact he
    rw [b.rest _ hv hve, c.rest _ hv hve]
  by_cases hvr : v = r
  · subst v; rw [t.fixed, u.fixed]
  have ha := (a v).resolve_left (fun h => hvr (t.only h.symm))
  have hg := (g v).resolve_left (fun h => hvr (u.only h.symm))
  have hn : C.proj v ≠ C.proj (p v) := fun h =>
    ha.ne ht ((C.same h).resolve_right fun h => hv h.1)
  exact (proj_injective ht hp hm ha hg hn rfl
    ((C.pack_out p hv).symm.trans ((congrFun h _).trans (C.pack_out q hv)))).2

def Circuit.hits (ring : Circuit V) (parent : V → V) :=
  Finset.filter (fun v => parent v = ring.f v) ring.c

theorem CutAt.count (b : CutAt C p e) : (C.hits p).card = C.c.card - 1 := by
  have eq : C.hits p = C.c.erase e := by
    ext v
    simp only [Circuit.hits, mem_filter, mem_erase]
    exact ⟨fun h => ⟨fun he => b.miss (he ▸ h.2),h.1⟩,
      fun h => ⟨h.2,b.rest _ h.2 h.1⟩⟩
  rw [eq, card_erase_of_mem b.mem]

theorem RootMap.count (t : RootMap r p) (C : Circuit V) :
    (C.hits p).card < C.c.card - 1 ∨ ∃ e, CutAt C p e := by
  obtain ⟨e,he,hm⟩ := t.missing C
  by_cases h : (C.hits p).card < C.c.card - 1
  · exact .inl h
  have sub : C.hits p ⊆ C.c.erase e := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨by rintro rfl; exact hm hv',hv⟩
  have heq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem he]; exact le_of_not_gt h)
  exact .inr ⟨e,he,hm,fun v hv hne => (mem_filter.mp
    (show v ∈ C.hits p by rw [heq]; exact mem_erase.mpr ⟨hne,hv⟩)).2⟩

theorem edmondsModule_iff_count (ht : RootedRows P) :
    EdmondsModule P C ↔ ∀ r, (C.hits (P r)).card = C.c.card - 1 := by
  constructor
  · intro h r
    obtain ⟨_,b⟩ := h r
    exact b.count
  intro h r
  exact ((ht r).count C).resolve_left (not_lt_of_ge (h r).ge)

variable [Fintype V]

theorem pack_fits (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (hf : Supported P p) : Supported (C.shrink P) (C.pack p) := by
  have step (v : V) : C.proj v = C.proj (p v) ∨
      Used (C.shrink P) (C.proj v) (C.proj (p v)) := by
    by_cases he : C.proj v = C.proj (p v)
    · exact .inl he
    exact .inr (proj_arc ht hp hm ((hf v).resolve_left (fun h => he (congrArg C.proj h))) he)
  rintro (_|v)
  · have hmem : C.gap p ∈ C.c := by
      unfold Circuit.gap
      split
      next h => exact h.choose_spec.mem
      next => exact C.ne.choose_spec
    have h := step (C.gap p)
    rw [C.proj_in hmem] at h
    exact h
  · have h := step v.val
    rw [C.proj_out v.property] at h
    exact h

def total (price : V → V → ℤ) (row : V → V) : ℤ :=
  Finset.sum univ (fun a => price a (row a))

def Exposure (R : V → V → V) (price : V → V → ℤ) : Prop :=
  (∀ a, price a a = 0) ∧ ∀ i row, RootMap i row → row ≠ R i →
    total price row < total price (R i)

def LocalExposure (R : V → V → V) (price : V → V → ℤ) : Prop :=
  (∀ a, price a a = 0) ∧ ∀ i row, RootMap i row → Supported R row → row ≠ R i →
    total price row < total price (R i)

omit [DecidableEq V] in
theorem Exposure.onSupport {L : V → V → ℤ} (h : Exposure P L) : LocalExposure P L :=
  ⟨h.1, fun r p t _ => h.2 r p t⟩

def bound (R : V → V → V) (price : V → V → ℤ) : ℤ :=
  Int.ofNat ((support R).sup fun e => Int.natAbs (price e.fst e.snd))

def scale (R : V → V → V) (ring : Circuit V) (price : ring.QuotientV → ring.QuotientV → ℤ) :=
  (2 : ℤ) * Fintype.card V * bound (ring.shrink R) price + 1

def leftover (R : V → V → V) (ring : Circuit V) (price : ring.QuotientV → ring.QuotientV → ℤ) :=
  fun a b => if Used R a b then price (ring.proj a) (ring.proj b) else 0

def lift (R : V → V → V) (ring : Circuit V) (price : ring.QuotientV → ring.QuotientV → ℤ) :=
  fun a b =>
    ((if a ∈ ring.c ∧ b = ring.f a then 1 else 0) -
      (if ¬ (a = b ∨ Used R a b) then 1 else 0)) * scale R ring price +
      leftover R ring price a b

theorem lift_on_cycle (ht : RootedRows P) (hm : EdmondsModule P C)
    (L : C.QuotientV → C.QuotientV → ℤ) (hdiag : ∀ i, L i i = 0) (hx : x ∈ C.c) :
    lift P C L x (C.f x) = scale P C L := by
  have ha := cycle_arc ht hm hx
  simp [lift, hx, ha, leftover, C.proj_in (C.closed _ hx), hdiag]

theorem lift_external {y : V} (ha : Used P x y) (hn : C.proj x ≠ C.proj y)
    (L : C.QuotientV → C.QuotientV → ℤ) : lift P C L x y = L (C.proj x) (C.proj y) := by
  have h : ¬ (x ∈ C.c ∧ y = C.f x) := by
    rintro ⟨hx,rfl⟩
    exact hn (by rw [C.proj_in hx, C.proj_in (C.closed _ hx)])
  simp [lift, ha, h, leftover]

def bad (R : V → V → V) (row : V → V) :=
  Finset.filter (fun a => ¬(a = row a ∨ Used R a (row a))) univ

theorem lift_total (P : V → V → V) (C : Circuit V) (L : C.QuotientV → C.QuotientV → ℤ) (p : V → V) :
    total (lift P C L) p =
      ((C.hits p).card - ((bad P p).card : ℤ)) * scale P C L + total (leftover P C L) p := by
  unfold total lift
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_boole, sum_boole]
  have h : (univ.filter fun x => x ∈ C.c ∧ p x = C.f x) = C.hits p := by
    ext; simp [Circuit.hits]
  rw [h]; rfl

theorem no_bad (hf : Supported P p) : (bad P p).card = 0 := by
  simp [bad, hf _]

variable {L : C.QuotientV → C.QuotientV → ℤ}

theorem leftover_total (hL : LocalExposure (C.shrink P) L) (a : Supported P p) (b : CutAt C p e) :
    total (leftover P C L) p = total L (C.pack p) := by
  have eq (v : V) : leftover P C L v (p v) = L (C.proj v) (C.proj (p v)) := by
    by_cases h : Used P v (p v)
    · simp [leftover,h]
    rw [leftover, ite_eq_right h, ← (a v).resolve_right h, hL.1]
  unfold total
  rw [← sum_add_sum_compl C.c, Fintype.sum_option]
  congr 1
  · rw [sum_eq_single_of_mem e b.mem, eq, C.proj_in b.mem, b.pack_in]
    intro v hv hn
    rw [eq, b.rest _ hv hn, C.proj_in hv, C.proj_in (C.closed _ hv), hL.1]
  · rw [sum_subtype C.cᶜ (p := fun x => x ∉ C.c) (by simp)]
    apply sum_congr rfl
    intro v _
    rw [eq, C.proj_out v.property]
    rfl

theorem leftover_bound (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (hL : LocalExposure (C.shrink P) L) (p : V → V) :
    let B := (Fintype.card V : ℤ) * bound (C.shrink P) L
    (-B) ≤ total (leftover P C L) p ∧ total (leftover P C L) p ≤ B := by
  let k := bound (C.shrink P) L
  have hk : 0 ≤ k := Int.natCast_nonneg _
  have aux (v : V) : -k ≤ leftover P C L v (p v) ∧ leftover P C L v (p v) ≤ k := by
    unfold leftover
    split
    next ha =>
      by_cases he : C.proj v = C.proj (p v)
      · rw [he, hL.1]; omega
      have h := (mem_support (a := (C.proj v, C.proj (p v)))).mpr (proj_arc ht hp hm ha he)
      have hn := Finset.le_sup (f := fun a : C.QuotientV × C.QuotientV => (L a.1 a.2).natAbs) h
      change (L (C.proj v) (C.proj (p v))).natAbs ≤ _ at hn
      apply abs_le.mp
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hn
    next => omega
  have hl := sum_le_sum (s := univ) fun v _ => (aux v).1
  have hu := sum_le_sum (s := univ) fun v _ => (aux v).2
  rw [sum_const, card_univ, nsmul_eq_mul, mul_neg] at hl
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  exact ⟨hl,hu⟩

theorem lift_wins (ht : RootedRows P) (hp : PairRigid P) (hm : EdmondsModule P C)
    (hL : LocalExposure (C.shrink P) L) : Exposure P (lift P C L) := by
  constructor
  · intro v
    have h : ¬ (v ∈ C.c ∧ v = C.f v) := fun t => C.moves _ t.1 t.2.symm
    have hn : ¬ Used P v v := fun h => h.ne ht rfl
    simp [lift, h, hn, leftover]
  intro r p t hne
  obtain ⟨e,b⟩ := hm r
  have a := rows_fit ht r
  rw [lift_total, lift_total, b.count, no_bad a]
  have gap (hl : ((C.hits p).card : ℤ) - (bad P p).card <
      ((C.c.card - 1 : ℕ) : ℤ) - (↑(0 : ℕ) : ℤ)) :
      ((C.hits p).card - ((bad P p).card : ℤ)) * scale P C L + total (leftover P C L) p <
      (((C.c.card - 1 : ℕ) : ℤ) - (↑(0 : ℕ) : ℤ)) * scale P C L + total (leftover P C L) (P r) := by
    have hu := (leftover_bound ht hp hm hL p).2
    have hd := (leftover_bound ht hp hm hL (P r)).1
    have hs : scale P C L = (Fintype.card V : ℤ) * bound (C.shrink P) L +
        (Fintype.card V : ℤ) * bound (C.shrink P) L + 1 := by
      rw [scale, mul_assoc, two_mul]
    have hz : 0 ≤ (Fintype.card V : ℤ) * bound (C.shrink P) L :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hl)
      (show 0 ≤ scale P C L by omega)
    rw [add_mul, one_mul] at h
    omega
  rcases t.count C with h|⟨d,c⟩
  · exact gap (by omega)
  by_cases hf : Supported P p
  · rw [c.count, no_bad hf, leftover_total hL hf c, leftover_total hL a b]
    apply add_lt_add_right
    have hne' : C.pack p ≠ C.shrink P (C.proj r) := by
      rw [shrink_proj ht hp hm]
      exact fun h => hne (pack_injective ht hp hm t (ht _) hf a c b h)
    have h := hL.2 _ _ (c.contract t) (pack_fits ht hp hm hf) hne'
    rw [shrink_proj ht hp hm] at h
    exact h
  · have hbad : 0 < (bad P p).card := by
      obtain ⟨v,hv⟩ := not_forall.mp hf
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    exact gap (by rw [c.count]; omega)

end

open Finset Function
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {P : V → V → V}

theorem csf_induction (ht : RootedRows P) (hc : SwapFree P) :
    (∃ L, Exposure P L) ∧ (support P).card ≤ 2 * Fintype.card V - 2 := by
  induction hnV : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨C,hm⟩ := pref_acyclic_exists_edmondsModule ht (csf_pref_acyclic ht hc)
        (by omega)
      have hsize := C.size
      have hle := card_le_univ C.c
      have he := C.card
      obtain ⟨⟨L,hL⟩,hcard⟩ := ih (Fintype.card C.QuotientV) (by omega)
        (shrink_rows ht hm) (shrink_csf ht hm hc) rfl
      refine ⟨⟨_,lift_wins ht hc.pair hm hL.onSupport⟩,?_⟩
      rw [support_card_contract ht hc.pair hm]
      omega
    · have hsub (x y : V) : x = y := by
        by_contra h
        have h' := (one_lt_card (s := (univ : Finset V))).mpr
          ⟨x,mem_univ _,y,mem_univ _,h⟩
        rw [card_univ] at h'
        omega
      refine ⟨⟨fun _ _ => 0,fun _ => rfl,fun _ _ _ h =>
        (h (funext fun _ => hsub _ _)).elim⟩, ?_⟩
      have he : support P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun a ha => (mem_support.mp ha).ne ht (hsub _ _)
      simp [he]

variable {H : V → V → Prop}

def Allowed (rel : V → V → Prop) (root : V) (row : V → V) : Prop :=
  RootMap root row ∧ ∀ i, i ≠ root → rel i (row i)

def Admissible (rel : V → V → Prop) (R : V → V → V) : Prop := ∀ i, Allowed rel i (R i)

def frequencies (R : V → V → V) (edge : V × V) : ℕ :=
  Finset.card (Finset.filter (fun i => decide (edge.fst ≠ i ∧ R i edge.fst = edge.snd)) univ)

def Rigid (rel : V → V → Prop) (R : V → V → V) : Prop :=
  ∀ other, Admissible rel other → frequencies other = frequencies R → other = R

def productScore (rate : V → V → ℝ) (root : V) (row : V → V) :=
  Finset.prod (univ.erase root) (fun i => rate i (row i))

def ProductMax (rel : V → V → Prop) (R : V → V → V) : Prop :=
  ∃ rate : V → V → ℝ, (∀ a b, rel a b → 0 < rate a b) ∧
    ∀ root row, Allowed rel root row → row ≠ R root →
      productScore rate root row < productScore rate root (R root)

theorem unique_csf (h : Admissible H P) (hu : Rigid H P) : SwapFree P := by
  classical
  intro I _ a ha e _ S hs hm i x hx
  let b := Equiv.ofInjective a ha
  let f := Equiv.Perm.extendDomain e.symm b
  have fe (j) : f (a (e j)) = a j := by
    have he := Equiv.Perm.extendDomain_apply_image e.symm b (e j)
    rw [Equiv.symm_apply_apply] at he
    exact he
  have fo (v) (hv : v ∉ Set.range a) : f v = v :=
    Equiv.Perm.extendDomain_apply_not_subtype e.symm b hv
  have fs (v) (hv : v ∈ S) : f v = v := fo v (by rintro ⟨j,rfl⟩; exact hs j hv)
  let R := fun r => mix S (P r) (P (f r))
  have hr : Admissible H R := by
    intro r
    constructor
    · by_cases hv : r ∈ Set.range a
      · obtain ⟨j,rfl⟩ := hv
        obtain ⟨k,rfl⟩ := e.surjective j
        unfold R
        rw [fe]
        exact hm k
      simpa [R, fo _ hv, show mix S (P r) (P r) = P r by ext; simp [mix]] using (h r).1
    intro v hv
    by_cases hv' : v ∈ S
    · have hn : v ≠ f r := fun he => hv (f.injective ((fs v hv').trans he))
      simpa [R, mix, hv'] using (h (f r)).2 v hn
    simpa [R, mix, hv'] using (h r).2 v hv
  have heq : frequencies R = frequencies P := by
    funext ⟨v,w⟩
    unfold frequencies
    by_cases hv : v ∈ S
    · have aux (r) : v ≠ f r ↔ v ≠ r := by
        rw [← fs v hv, f.injective.ne_iff, fs v hv]
      apply card_bij (fun r _ => f r)
      · intro r hr'
        simpa [R,mix,hv,aux] using hr'
      · exact fun _ _ _ _ h => f.injective h
      intro r hr'
      obtain ⟨j,rfl⟩ := f.surjective r
      exact ⟨j,by simpa [R,mix,hv,aux] using hr',rfl⟩
    simp [R,mix,hv]
  have eq := congrFun (congrFun (hu R hr heq) (a (e i))) x
  simpa [R, mix, hx, fe] using eq

theorem wins_dominant (ht : RootedRows P) {L : V → V → ℤ} (hw : Exposure P L) : ProductMax H P := by
  let W := fun x y => Real.exp (L x y)
  have eq (r p) (h : RootMap r p) : productScore W r p = Real.exp (total L p) := by
    rw [total, ← add_sum_erase _ _ (mem_univ r), h.fixed, hw.1, zero_add,
      Int.cast_sum, Real.exp_sum]
    rfl
  refine ⟨W,fun _ _ _ => Real.exp_pos _,fun r p hp hn => ?_⟩
  rw [eq r p hp.1, eq r (P r) (ht r), Real.exp_lt_exp, Int.cast_lt]
  exact hw.2 r p hp.1 hn

theorem product_counts (W : V → V → ℝ) (P : V → V → V) :
    (∏ r, productScore W r (P r)) = ∏ a : V × V, W a.1 a.2 ^ frequencies P a := by
  let f (r : V) (a : V × V) :=
    if decide (a.1 ≠ r ∧ P r a.1 = a.2) then W a.1 a.2 else 1
  have eq (r) : productScore W r (P r) = ∏ a, f r a := by
    rw [Fintype.prod_prod_type, productScore]
    have he : univ.erase r = univ.filter fun v => v ≠ r := by ext; simp
    rw [he, prod_filter]
    apply prod_congr rfl
    intro v _
    by_cases h : v = r <;> simp [f,h]
  simp_rw [eq]
  rw [prod_comm]
  exact prod_congr rfl fun a _ => by simp only [f, frequencies, ← prod_filter, prod_const]

theorem dominant_unique (hd : ProductMax H P) : Rigid H P := by
  obtain ⟨W, hw, hd⟩ := hd
  intro R hr he
  by_contra hn
  obtain ⟨r,hne⟩ := not_forall.mp (mt funext hn)
  have hlt : (∏ i, productScore W i (R i)) < ∏ i, productScore W i (P i) := by
    refine prod_lt_prod₀ (fun i _ => prod_pos fun v hv =>
      hw _ _ ((hr i).2 v (mem_erase.mp hv).1)) ?_ ⟨r,mem_univ _,hd _ _ (hr _) hne⟩
    intro i _
    by_cases h' : R i = P i
    · rw [h']
    exact (hd _ _ (hr _) h').le
  rw [product_counts, product_counts, he] at hlt
  exact lt_irrefl _ hlt

/-- The graph need not be assumed strongly connected. The given family
supplies a path to every root. -/
theorem all_n_si1 (h : Admissible H P) :
    (Rigid H P ↔ ProductMax H P) ∧ (Rigid H P ↔ SwapFree P) ∧
    (Rigid H P → (support P).card ≤ 2 * Fintype.card V - 2) := by
  have ht : RootedRows P := fun r => (h r).1
  have hd (hc : SwapFree P) : ProductMax H P := by
    obtain ⟨L,hw⟩ := (csf_induction ht hc).1
    exact wins_dominant ht hw
  exact ⟨⟨fun hu => hd (unique_csf h hu),dominant_unique⟩,
    ⟨unique_csf h, fun hc => dominant_unique (hd hc)⟩,
    fun hu => (csf_induction ht (unique_csf h hu)).2⟩

end

end FormalChemResearch.FancherHorowitz.Exchange
