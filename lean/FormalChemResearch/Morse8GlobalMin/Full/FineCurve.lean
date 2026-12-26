module

public import FormalChemResearch.Morse8GlobalMin.Full.GramLine

@[expose] public section


/-! Lower envelopes for the virial-adjusted pair cost. A knot (k,z)
certifies z/10^5 at slope k/10^4. The seven-point knots are checked
only up to the shorter cutoff. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1400000

def broadLimit : ℤ := 1604000000000
def sevenLimit : ℤ := 1496630000000
def fineBox : Region := ⟨⟨0,broadLimit⟩,⟨0,0⟩,⟨0,0⟩⟩

def sharedKnots : List Knot :=
  [(-4200,-142039),(-3400,-134227),(-2600,-126599),(-1800,-119128),
   (-1000,-111796),(-400,-106380),(0,-102805),(1000,-93984),(2000,-85317),
   (3000,-76790),(4000,-68390),(5000,-60108),(6000,-51936),(8000,-35889),
   (10000,-20204),(15000,17666),(20000,53931)]

def leftKnots (u : ℤ) : List Knot :=
  if u = sevenLimit then [(-20000,-480163),(-5488,-155108),(-5487,-155092)]
  else [(-20000,-538008),(-4871,-148767),(-4870,-148749)]

def limitsList := [broadLimit,sevenLimit]

def fineCheck (b : Region) : Bool :=
  let v := (GramTilt b.r).lo
  let q := b.r*b.r
  let good := fun k : Knot =>
    k.2*100000000000 ≤ 10000*v + min (k.1*q.lo) (k.1*q.hi)
  b.r.good && decide ((∀ k ∈ sharedKnots, good k) ∧
    ∀ u ∈ limitsList, b.r.lo ≤ u → ∀ k ∈ leftKnots u, good k)

theorem fine_curve (cover : fineBox.covered fineCheck) {s : ℝ} (hl : 0 ≤ s)
    {u : ℤ} (hum : u ∈ limitsList) (hu : s ≤ fp u)
    (k : Knot) (hk : k ∈ leftKnots u ++ sharedKnots) :
    (k.2:ℝ)/100000 ≤ tilted (3/10) s + (k.1:ℝ)/10000*s^2 := by
  have ha : u ≤ broadLimit := by
    simp [limitsList] at hum
    rcases hum with rfl|rfl <;> decide
  obtain ⟨b,ok,h,_,_⟩ := cover s 0 0 (by
    refine ⟨⟨by simpa [fineBox,fp] using hl,hu.trans (fp_mono ha)⟩,?_,?_⟩ <;>
      norm_num [fineBox,Fixed.has,fp])
  obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp ok
  have hb : b.r.lo ≤ u := by
    have hh := h.1.trans hu
    rw [fp,fp,div_le_div_iff_of_pos_right (by norm_num [unitZ] : (0:ℝ) < unitZ)] at hh
    exact_mod_cast hh
  have hs := of_decide_eq_true hc
  have hz := (List.mem_append.mp hk).elim (hs.2 u hum hb k) (hs.1 k)
  have h₅ := (Int.cast_le (R := ℝ)).mpr hz
  push_cast at h₅
  have hv := (gram_tilt_has h hg).1
  have hq := h.mul h
  unfold fp at hv
  unfold Fixed.has fp at hq
  norm_num [unitZ] at hv hq
  rcases le_total (0:ℝ) k.1 with hp|hp
  · linarith only [hv,h₅,mul_le_mul_of_nonneg_left hq.1 hp,
      min_le_left ((k.1:ℝ)*(b.r*b.r).lo) ((k.1:ℝ)*(b.r*b.r).hi)]
  · linarith only [hv,h₅,mul_le_mul_of_nonpos_left hq.2 hp,
      min_le_right ((k.1:ℝ)*(b.r*b.r).lo) ((k.1:ℝ)*(b.r*b.r).hi)]

noncomputable def bracket (c : ℤ) (a : Knot) : List Knot → Knot × Knot
  | [] => (a,a)
  | b::bs => if c ≤ b.1*gramDen then (a,b) else bracket c b bs

noncomputable def lineEnds (c u : ℤ) : Knot × Knot :=
  match leftKnots u ++ sharedKnots with
  | [] => ((0,0),(0,0))
  | a::as => bracket c a as

noncomputable def lineValid (c u : ℤ) : Bool :=
  let (a,b) := lineEnds c u
  let ks := leftKnots u ++ sharedKnots
  decide (u ∈ limitsList ∧ a ∈ ks ∧ b ∈ ks ∧ a.1 < b.1 ∧ a.1*gramDen ≤ c ∧ c ≤ b.1*gramDen)

noncomputable def lineValue (c u : ℤ) : ℤ := fit c (lineEnds c u).1 (lineEnds c u).2

theorem line_bound {c u : ℤ} (ok : lineValid c u = true)
    {r : ℝ} (hc : fineBox.covered fineCheck) (hl : 0 ≤ r) (hu : r ≤ fp u) :
    (lineValue c u:ℝ) ≤ 100000*(gramDen:ℝ)*tilted (3/10) r + 10*((c:ℝ)*r^2) := by
  let a := (lineEnds c u).1
  let b := (lineEnds c u).2
  obtain ⟨hm,ha,hb,hd,ha',hb'⟩ := of_decide_eq_true ok
  have h₁ := fine_curve hc hl hm hu a ha
  have h₂ := fine_curve hc hl hm hu b hb
  have hw : (0:ℝ) ≤ b.1*(gramDen:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast hb')
  have hz : (0:ℝ) ≤ (c:ℝ)-a.1*(gramDen:ℝ) := sub_nonneg.mpr (by exact_mod_cast ha')
  have hv : lineValue c u*(b.1-a.1) ≤ a.2*(b.1*gramDen-c) + b.2*(c-a.1*gramDen) :=
    Int.ediv_mul_le _ (sub_pos.mpr hd).ne'
  have hv' := (Int.cast_le (R := ℝ)).mpr hv
  push_cast at hv'
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (show (a.1:ℝ) < b.1 by exact_mod_cast hd))
  linarith only [hv',mul_le_mul_of_nonneg_right h₁ hw,mul_le_mul_of_nonneg_right h₂ hz]

end Morse8
