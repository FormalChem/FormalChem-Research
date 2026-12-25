/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: integer weight certificates.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Arcs

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
open Finset
noncomputable section
open scoped Classical
variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Cycle V}
  {p q : V → V} {r e d x : V}

def Fits (P : V → V → V) (p : V → V) := ∀ x, x = p x ∨ Arc P x (p x)

omit [DecidableEq V] in
theorem rows_fit (ht : RowsTree P) (r : V) : Fits P (P r) := by
  intro v
  by_cases h : v = r
  · subst v; exact .inl (ht r).fixed.symm
  exact .inr ⟨_,h,rfl⟩

omit [DecidableEq V] in
theorem Fits.external (hf : Fits P p) (ht : Tree r p)
    (he : e ≠ r) : Arc P e (p e) :=
  (hf e).resolve_left fun h => he (ht.only h.symm)

theorem pack_injective (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (t : Tree r p) (u : Tree r q) (a : Fits P p) (g : Fits P q)
    (b : Break C p e) (c : Break C q d) (h : C.pack p = C.pack q) : p = q := by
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

def Cycle.hits (C : Cycle V) (p : V → V) := C.c.filter fun x => p x = C.f x

theorem Break.count (b : Break C p e) : (C.hits p).card = C.c.card - 1 := by
  have eq : C.hits p = C.c.erase e := by
    ext v
    simp only [Cycle.hits, mem_filter, mem_erase]
    exact ⟨fun h => ⟨fun he => b.miss (he ▸ h.2),h.1⟩,
      fun h => ⟨h.2,b.rest _ h.2 h.1⟩⟩
  rw [eq, card_erase_of_mem b.mem]

theorem Tree.count (t : Tree r p) (C : Cycle V) :
    (C.hits p).card < C.c.card - 1 ∨ ∃ e, Break C p e := by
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

theorem edmondsModule_iff_count (ht : RowsTree P) :
    EdmondsModule P C ↔ ∀ r, (C.hits (P r)).card = C.c.card - 1 := by
  constructor
  · intro h r
    obtain ⟨_,b⟩ := h r
    exact b.count
  intro h r
  exact ((ht r).count C).resolve_left (not_lt_of_ge (h r).ge)

variable [Fintype V]

theorem pack_fits (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (hf : Fits P p) : Fits (C.shrink P) (C.pack p) := by
  have step (v : V) : C.proj v = C.proj (p v) ∨
      Arc (C.shrink P) (C.proj v) (C.proj (p v)) := by
    by_cases he : C.proj v = C.proj (p v)
    · exact .inl he
    exact .inr (proj_arc ht hp hm ((hf v).resolve_left (fun h => he (congrArg C.proj h))) he)
  rintro (_|v)
  · have hmem : C.gap p ∈ C.c := by
      unfold Cycle.gap
      split
      next h => exact h.choose_spec.mem
      next => exact C.ne.choose_spec
    have h := step (C.gap p)
    rw [C.proj_in hmem] at h
    exact h
  · have h := step v.val
    rw [C.proj_out v.property] at h
    exact h

def total (L : V → V → ℤ) (p : V → V) := ∑ x, L x (p x)

def Wins (P : V → V → V) (L : V → V → ℤ) :=
  (∀ x, L x x = 0) ∧ ∀ r p, Tree r p → p ≠ P r → total L p < total L (P r)

/-- An integer weight on the support, extended by zero on the diagonal.
Values on all other unused arcs are immaterial. -/
def WinsOnSupport (P : V → V → V) (L : V → V → ℤ) :=
  (∀ x, L x x = 0) ∧ ∀ r p, Tree r p → Fits P p → p ≠ P r → total L p < total L (P r)

omit [DecidableEq V] in
theorem Wins.onSupport {L : V → V → ℤ} (h : Wins P L) : WinsOnSupport P L :=
  ⟨h.1, fun r p t _ => h.2 r p t⟩

def bound (P : V → V → V) (L : V → V → ℤ) : ℤ :=
  ((support P).sup fun a => (L a.1 a.2).natAbs : ℕ)

def scale (P : V → V → V) (C : Cycle V) (L : C.Q → C.Q → ℤ) : ℤ :=
  2 * Fintype.card V * bound (C.shrink P) L + 1

def leftover (P : V → V → V) (C : Cycle V) (L : C.Q → C.Q → ℤ) (x y : V) : ℤ :=
  if Arc P x y then L (C.proj x) (C.proj y) else 0

def lift (P : V → V → V) (C : Cycle V) (L : C.Q → C.Q → ℤ) (x y : V) : ℤ :=
  ((if x ∈ C.c ∧ y = C.f x then 1 else 0) -
    (if ¬ (x = y ∨ Arc P x y) then 1 else 0)) * scale P C L + leftover P C L x y

theorem lift_on_cycle (ht : RowsTree P) (hm : EdmondsModule P C)
    (L : C.Q → C.Q → ℤ) (hdiag : ∀ i, L i i = 0) (hx : x ∈ C.c) :
    lift P C L x (C.f x) = scale P C L := by
  have ha := cycle_arc ht hm hx
  simp [lift, hx, ha, leftover, C.proj_in (C.closed _ hx), hdiag]

theorem lift_external {y : V} (ha : Arc P x y) (hn : C.proj x ≠ C.proj y)
    (L : C.Q → C.Q → ℤ) : lift P C L x y = L (C.proj x) (C.proj y) := by
  have h : ¬ (x ∈ C.c ∧ y = C.f x) := by
    rintro ⟨hx,rfl⟩
    exact hn (by rw [C.proj_in hx, C.proj_in (C.closed _ hx)])
  simp [lift, ha, h, leftover]

def bad (P : V → V → V) (p : V → V) := univ.filter fun x => ¬ (x = p x ∨ Arc P x (p x))

theorem lift_total (P : V → V → V) (C : Cycle V) (L : C.Q → C.Q → ℤ) (p : V → V) :
    total (lift P C L) p =
      ((C.hits p).card - ((bad P p).card : ℤ)) * scale P C L + total (leftover P C L) p := by
  unfold total lift
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_boole, sum_boole]
  have h : (univ.filter fun x => x ∈ C.c ∧ p x = C.f x) = C.hits p := by
    ext; simp [Cycle.hits]
  rw [h]; rfl

theorem no_bad (hf : Fits P p) : (bad P p).card = 0 := by
  simp [bad, hf _]

variable {L : C.Q → C.Q → ℤ}

theorem leftover_total (hL : WinsOnSupport (C.shrink P) L) (a : Fits P p) (b : Break C p e) :
    total (leftover P C L) p = total L (C.pack p) := by
  have eq (v : V) : leftover P C L v (p v) = L (C.proj v) (C.proj (p v)) := by
    by_cases h : Arc P v (p v)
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


theorem leftover_bound (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (hL : WinsOnSupport (C.shrink P) L) (p : V → V) :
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
      have hn := Finset.le_sup (f := fun a : C.Q × C.Q => (L a.1 a.2).natAbs) h
      change (L (C.proj v) (C.proj (p v))).natAbs ≤ _ at hn
      apply abs_le.mp
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hn
    next => omega
  have hl := sum_le_sum (s := univ) fun v _ => (aux v).1
  have hu := sum_le_sum (s := univ) fun v _ => (aux v).2
  rw [sum_const, card_univ, nsmul_eq_mul, mul_neg] at hl
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  exact ⟨hl,hu⟩

theorem lift_wins (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (hL : WinsOnSupport (C.shrink P) L) : Wins P (lift P C L) := by
  constructor
  · intro v
    have h : ¬ (v ∈ C.c ∧ v = C.f v) := fun t => C.moves _ t.1 t.2.symm
    have hn : ¬ Arc P v v := fun h => h.ne ht rfl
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
  by_cases hf : Fits P p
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
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
