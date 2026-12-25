module

public import FormalChemResearch.Morse8GlobalMin.Full.QuadraticProof

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

/- A dyadic radius interval often occurs on many edges in different cells.
Store its coefficient-independent arithmetic once, with a kernel proof
that it agrees with the centered enclosure. -/
structure QuadSample where
  value : Fixed
  q : Fixed
  z : Fixed
  dv : Fixed
  sum : Fixed
  qq : Fixed
  g : Fixed
  dg : Fixed
  gz : Fixed
  delta : Fixed

def sampleAt (b : Fixed) : QuadSample :=
  let m := midFixed b
  let u := expSlope b
  let g := b.forceRatio
  let z := m.forceRatio
  ⟨m.v,m*m,z,u*(b.u+m.u-twoZ),b+m,b*b+m*m,g,(u*(b.u+m.u-oneZ)-z)*b⁻¹,g+z,b-m⟩

def QuadSample.eval (s : QuadSample) (p : QuadCurve) :=
  s.value + s.q*(fixed p.linear + fixed p.square*s.q) +
    s.z*(fixed p.force + fixed p.variance*s.z + fixed p.mixed*s.q) +
  s.delta * (s.dv + s.sum*(fixed p.linear + fixed p.square*s.qq + fixed p.mixed*s.g) +
    s.dg*(fixed p.force + fixed p.variance*s.gz + fixed p.mixed*s.q))

def QuadSample.ready (b : Fixed) : Bool :=
  b.good && (midFixed b).good && decide (0 < b.lo ∧ b.lo ≤ b.hi ∧
    -8000000000000 ≤ b.forceRatio.lo ∧ b.forceRatio.hi ≤ 8000000000000)

structure QuadSegment where
  box : Fixed
  sample : QuadSample
  ready : QuadSample.ready box = true
  correct : sample = sampleAt box

-- Only structural recursion is used. Omit the runtime tag implementation.
set_option genCtorIdx false in
inductive RadiusCuts where
  | leaf : QuadSegment → RadiusCuts
  | branch : ℤ → RadiusCuts → RadiusCuts → RadiusCuts

noncomputable def RadiusCuts.erase : RadiusCuts → Cut
  | .leaf _ => .done
  | .branch c l r => .cut 0 c l.erase r.erase

noncomputable def RadiusCuts.check (p : QuadCurve) (low a b : ℤ) : RadiusCuts → Bool
  | .leaf d => decide (d.box.lo = a ∧ d.box.hi = b ∧ low ≤ (d.sample.eval p).lo)
  | .branch c l r => l.check p low a c && r.check p low c b

theorem RadiusCuts.sound (p : QuadCurve) (low : ℤ) (t : RadiusCuts) (b : Region)
    (h : t.check p low b.r.lo b.r.hi = true) :
    t.erase.valid (fun r => p.check low r.r) b = true := by
  induction t generalizing b with
  | leaf d =>
    obtain ⟨hl,hh,hd⟩ := of_decide_eq_true h
    have hb : d.box = b.r := by
      rw [← (show Fixed.mk d.box.lo d.box.hi = d.box by rfl),hl,hh]
    change p.check low b.r = true
    rw [← hb]
    rw [d.correct] at hd
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp d.ready
    obtain ⟨ha,hb,hc,he⟩ := of_decide_eq_true hr
    exact Bool.and_eq_true_iff.mpr ⟨hg,decide_eq_true ⟨ha,hb,hc,he,hd⟩⟩
  | branch c l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨il (b.left 0 c) hl, ir (b.right 0 c) hr⟩

variable {N : ℕ}

noncomputable def QuadProof.sampled (d : QuadProof N) (box : EdgePair N → Fixed) (ts : EdgePair N → RadiusCuts) :=
  decide (∀ e ∈ unorderedPairs N, (box e).lo ≥ 0 ∧ (box e).hi ≤ 2700000000000 ∧
    (ts e).check (d.curve e) (d.lower e) (box e).lo (box e).hi = true)

theorem QuadProof.of_sampled (d : QuadProof N) {box : EdgePair N → Fixed} (ts : EdgePair N → RadiusCuts)
    (h : d.sampled box ts = true) : d.covers box (fun e => (ts e).erase) = true := by
  refine decide_eq_true fun e he => ?_
  obtain ⟨hl,hu,hc⟩ := of_decide_eq_true h e he
  exact ⟨hl,hu,RadiusCuts.sound _ _ _ _ hc⟩

end Morse8
