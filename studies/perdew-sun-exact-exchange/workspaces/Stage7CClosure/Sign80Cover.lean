import Stage7CClosure.Sign80Panel
import Stage7CClosure.SignRemainder

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def needed (l r cut lo a b c d : ℕ) : List Cell → List S6Box
  | [] => []
  | x::xs =>
    let rest := needed l r cut x.hi (a >>> 144) (b >>> 144) (c >>> 144) (d >>> 144) xs
    if limb a 144 0 != 0 || limb b 144 0 != 0 || limb c 144 0 != 0 ||
        limb d 144 0 != 0 || cut ≤ lo then rest
    else box (scale l) (scale r) lo x :: rest

theorem locate {l r cut lo a b c d : ℕ} {cs : List Cell} {z : S6Box}
    (hz : z ∈ boxes (scale l) (scale r) lo cs) :
    z ∈ select true l r lo a cs ∨ z ∈ select true l r lo b cs ∨
    z ∈ select true l r lo c cs ∨ z ∈ select true l r lo d cs ∨
    radius cut ≤ z.uc ∨ z ∈ needed l r cut lo a b c d cs := by
  induction cs generalizing a b c d lo with
  | nil => simp [boxes] at hz
  | cons x xs ih =>
    rw [boxes,List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [needed]
      split
      · rename_i he
        simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at he
        rcases he with (((ha|hb)|hc)|hd)|he
        · exact .inl (Factored.select_head ha)
        · exact .inr (.inl (Factored.select_head hb))
        · exact .inr (.inr (.inl (Factored.select_head hc)))
        · exact .inr (.inr (.inr (.inl (Factored.select_head hd))))
        · right; right; right; right; left
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (by positivity : (0:ℚ) ≤ 2^17)
      · right; right; right; right; right; exact List.mem_cons_self
    · rcases ih (a := a >>> 144) (b := b >>> 144) (c := c >>> 144) (d := d >>> 144) hz
        with ha|hb|hc|hd|he|hr
      · exact .inl (Factored.select_tail ha)
      · exact .inr (.inl (Factored.select_tail hb))
      · exact .inr (.inr (.inl (Factored.select_tail hc)))
      · exact .inr (.inr (.inr (.inl (Factored.select_tail hd))))
      · exact .inr (.inr (.inr (.inr (.inl he))))
      · right; right; right; right; right
        rw [needed]
        split
        · exact hr
        · exact List.mem_cons_of_mem _ hr

def code (r : Sign.Region) := match r.localProof with
  | none => 0
  | some q => q.code

def outstanding (r : Sign.Region) :=
  let p := r.plan
  let s := p.1.1.1
  needed s.left s.right r.cut 0 p.1.1.2 p.1.2.code p.2.code (code r) s.cells

theorem local_eq (r : Sign.Region) : selected true (r.plan.1.1.1,code r) = Sign.localCells r := by
  rw [code,Sign.localCells]
  cases r.localProof
  · suffices ∀ lo cs, select true r.plan.1.1.1.left r.plan.1.1.1.right lo 0 cs = [] from this 0 _
    intro lo cs
    induction cs generalizing lo with
    | nil => rfl
    | cons x xs ih =>
      rw [select]
      exact ih x.hi
  · rfl

def Solved (r : Sign.Region) (prior : List S6Box) : Prop :=
  (∀ z ∈ prior, LeafBound z) → Sign.Complete r.plan

theorem complete_with {r : Sign.Region} (hr : r.check = true)
    (hnew : band r.plan.1.1.1 ∈ spec.bands → ∀ z ∈ (band r.plan.1.1.1).boxes,
      z ∈ outstanding r → LeafNonpos z) : Sign.Complete r.plan := by
  intro hp z hz
  have hb := plan_band hp
  have h₁ : r.plan.1 ∈ refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  have h₂ : r.plan.1.1 ∈ checkedRows := rows_eq ▸ List.mem_map_of_mem h₁
  rcases locate (l := r.plan.1.1.1.left) (r := r.plan.1.1.1.right) (cut := r.cut) (lo := 0)
    (a := r.plan.1.1.2) (b := r.plan.1.2.code) (c := r.plan.2.code) (d := code r)
    (cs := r.plan.1.1.1.cells) hz with h|h|h|h|h|h
  · exact (certified_interior _ h₂ z h).nonpos hb hz
  · exact (refined_interior _ h₁ z h).nonpos hb hz
  · exact (signed_interior _ hp z h).nonpos hb hz
  · exact Sign.local_sign (r := r) z ((local_eq r) ▸ (show z ∈ selected true (r.plan.1.1.1,code r) from h))
  · exact Sign.exterior_leaf hp hr hz h
  · change z ∈ outstanding r at h
    exact hnew hb z hz h

theorem complete {r : Sign.Region} {prior : List S6Box} {ds : List Data}
    {is : List (ℕ × ℕ)} (hr : r.check = true)
    (he : outstanding r = prior ++ ds.map (fun d => d.box r.plan.1.1.1.left r.plan.1.1.1.right))
    (hs : Mass.strip r.plan.1.1.1 = true)
    (hc : side r.plan.1.1.1.left r.plan.1.1.1.right ds is = true)
    (hv : ∀ i : Fin 17, ValidRow r.plan.1.1.1.left r.plan.1.1.1.right ds i.val) :
    Solved r prior := by
  intro hh
  apply complete_with hr
  intro hb z hz h
  rw [he,List.mem_append] at h
  rcases h with h|h
  · exact (hh z h).nonpos hb hz
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  exact signed_panel hb hs hc hv hd hz

end Stage7C.Sign80.Packed
