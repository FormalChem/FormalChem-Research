import TailCollect
import TailRow

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code Tile
set_option maxHeartbeats 2000000

abbrev Bands := List (ℕ × List ℤ)
abbrev Lines := List (ℕ × Bands)

def scan (ys : List ℕ) (i : ℕ) (l : Lines) : Bands :=
  l.map fun p => (p.1,project ys (column p.2 i))

def pick (j : ℕ) (l : Bands) : Stream := l.map fun p => (p.1,p.2[j]?.getD 0)

def fitsY (B : ℕ) (ys : List ℕ) (l : Table) :=
  l.all fun m => m.2.all fun y => ys.contains (rate B (toRate 14 y.1))

def Link (B : ℕ) (xs : List ℕ) (t : Table) (l : Lines) :=
  List.Forall₂ (fun m p => m.1 = p.1 ∧ Segment B xs m.2 p.2) t l

theorem scan_bound {f : Format} {r : Record} {t : Table} {l : Lines} {i j : ℕ}
    (hs : small t = true) (hg : ValidGrid f r = true)
    (hf : fitsY f.base (r.ys.map (rate f.base)) t = true)
    (hl : Link f.base (r.xs.map (rate f.base)) t l)
    (hi : i < r.xs.length) (hj : j < r.ys.length) (M a b c : ℝ) :
    Represents f.base M a b c (10+i+j) (weight t * (52^10 * 1024^i * 1024^j))
      (pick j (scan (r.ys.map (rate f.base)) i l))
      (t.map fun m => sliceVal M r.xs r.ys i j m.2 * gap ⟨51+M,a,b,c⟩ m.1).sum := by
  simp only [ValidGrid,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨hx,hy⟩,ho⟩,hp⟩,_⟩,_⟩,_⟩ := hg
  unfold Link at hl
  induction hl with
  | nil => exact Represents.empty
  | @cons m p t l hm _ ih =>
    simp only [small,List.all_cons,Bool.and_eq_true] at hs
    simp only [fitsY,List.all_cons,Bool.and_eq_true] at hf
    have ht := ih hs.2 hf.2
    obtain ⟨h1,h2⟩ := hs.1
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h2
    rcases p with ⟨k,g⟩
    obtain ⟨rfl,hx',rfl⟩ := hm
    have hv := slice_bound f.base M r.xs r.ys i j m.2 hx hy ho hi hx' h2
    have hf' : fits (r.ys.map (rate f.base))
        (column (bands f.base (r.xs.map (rate f.base)) m.2) i) = true := by
      simpa only [fits,column,bands,List.all_map,Function.comp_def] using hf.1
    have he := project_at hp hf' (i:=j) (by simpa using hj)
    have hw : weight (m::t) = sliceMass m.2 + weight t := by
      simp only [weight,sliceMass,lineMass,List.map_cons,List.sum_cons]
    rw [hw,add_mul]
    simp only [scan,pick,List.map_cons,he,Option.getD_some,List.sum_cons]
    exact (Represents.one (of_decide_eq_true h1) hv).append ht

def budget (i j : ℕ) := 2^39 * (52^10 * 1024^i * 1024^j)

def verifyAt (f : Format) (ds : List Donor) (i : ℕ) (s : Bands)
    (j : ℕ) (e : Powers) (p : Plan) :=
  let t := deductions ds i j
  let h := (budget i j + mass f t) * 52^5
  chargeOK f (10+i+j) t && e.s ≤ 1 && e.v ≤ 1 && e.w ≤ 1 &&
    2*h < f.base &&
    runPlan f.width h p (10+i+j+6)
      (scaledRaw f.base e (pick j s ++ encodeCharge f t))

def Positive (q : Chart) (k : BoundaryIndex) (r : Record) (i j : ℕ) (e : Powers) :=
  ∀ M : ℝ, 0 ≤ M → On (fun a b c =>
    let x := (51+M)^e.s*a
    let y := (51+M)^e.v*b
    let z := (51+M)^e.w*c
    0 ≤ residual (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k (51+M) x y z)) r.moves M x y z i j)

theorem verified {q : Chart} {k : BoundaryIndex} {f : Format} {r : Record}
    {t : Table} {l : Lines} {i j : ℕ} {e : Powers} {p : Plan}
    (h : matchesRow t q (number k) = true) (hw : weight t < 2^39)
    (hg : ValidGrid f r = true) (hf : fitsY f.base (r.ys.map (rate f.base)) t = true)
    (hl : Link f.base (r.xs.map (rate f.base)) t l)
    (hi : i < r.xs.length) (hj : j < r.ys.length)
    (hr : verifyAt f r.moves i (scan (r.ys.map (rate f.base)) i l) j e p = true) :
    Positive q k r i j e := by
  intro M hM a b c ha hb hc x y z
  have hs : small t = true := by
    simp only [matchesRow,Bool.and_eq_true] at h
    exact h.1.1.2
  simp only [verifyAt,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨ht,he⟩,hu⟩,hv⟩,hb⟩,hr⟩ := hr
  have hs' := scan_bound hs hg hf hl hi hj M x y z
  have hj' : Represents f.base M x y z (10+i+j) (budget i j)
      (pick j (scan (r.ys.map (rate f.base)) i l))
      (pivot (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
        (atomList (source q k (51+M) x y z)) i j) := by
    rw [pivot_eq h]
    obtain ⟨v,hv,eq⟩ := hs'
    exact ⟨v,fun m => (hv m).weaken le_rfl (Nat.mul_le_mul_right _ hw.le),eq⟩
  have ht' := hj'.append (charge_bound ht)
  rw [deductions,value_neg,moves_val,← sub_eq_add_neg] at ht'
  exact ht'.nonneg (e:=e) (width:=f.width) ⟨he,hu,hv⟩ hb hr hM ha ‹0 ≤ b› hc

end RefinedBMV.Phase7H.Newton.Sweep
