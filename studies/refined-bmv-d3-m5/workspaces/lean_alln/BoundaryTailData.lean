import BoundaryTerms

namespace RefinedBMV.AllNCubic
open BoundaryTable

def leadTerm : SparseTerm := ⟨⟨2,0,6,0⟩,72⟩

def lossQ (t : SparseTerm) : Rat :=
  ((t.pow.rate:Rat)-2)/3+(1/36:Rat)*min 0 ((t.pow.step:Rat)-((6-t.pow.gap:Nat):Rat))

def rhoQ (t : SparseTerm) : Rat := 1-lossQ t/(61/3)

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k)*falling n k

def capQ (t : SparseTerm) : Rat :=
  let d := t.pow.gap
  (1/36:Rat)^t.pow.eps * (rhoQ t)^(400-max d 6) *
      ((61/3:Rat)^(6-d)/(61/3-6/36:Rat)^(d-6)) *
      (if d ≤ 6 then ((falling (400-d) (6-d):Nat):Rat)⁻¹ else (falling 394 (d-6):Rat))

def charge (t : SparseTerm) : Int :=
  if t.coeff < 0 then ((1000000:Rat)*(-t.coeff:Rat)*capQ t).ceil else 0

def tailOK (t : SparseTerm) : Bool :=
  t.pow.eps ≤ t.pow.gap && t.pow.gap ≤ 400 &&
  (21-(t.pow.rate:Rat)/3-((t.pow.step:Rat)+t.pow.gap)/36 > 0) &&
  (t.coeff ≥ 0 || (0 ≤ lossQ t && 0 ≤ rhoQ t &&
      (t.pow.gap ≤ 6 || rhoQ t*395 ≤ 401-(t.pow.gap:Rat))))

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem tail_guards : squareTerms.all tailOK = true := by decide +kernel
theorem lead_present : leadTerm ∈ squareTerms := by decide +kernel
theorem charge_block0 : (squareTermsBlock0.map charge).sum = 69041897 := by decide +kernel
theorem charge_block1 : (squareTermsBlock1.map charge).sum = 33116 := by decide +kernel
theorem charge_block2 : (squareTermsBlock2.map charge).sum = 43 := by decide +kernel
theorem charge_block3 : (squareTermsBlock3.map charge).sum = 79 := by decide +kernel
theorem charge_block4 : (squareTermsBlock4.map charge).sum = 26 := by decide +kernel
theorem charge_block5 : (squareTermsBlock5.map charge).sum = 17 := by decide +kernel
theorem charge_block6 : (squareTermsBlock6.map charge).sum = 18 := by decide +kernel
theorem charge_block7 : (squareTermsBlock7.map charge).sum = 18 := by decide +kernel
theorem charge_block8 : (squareTermsBlock8.map charge).sum = 26 := by decide +kernel
theorem charge_block9 : (squareTermsBlock9.map charge).sum = 18 := by decide +kernel
theorem charge_block10 : (squareTermsBlock10.map charge).sum = 18 := by decide +kernel
theorem charge_block11 : (squareTermsBlock11.map charge).sum = 18 := by decide +kernel
theorem charge_block12 : (squareTermsBlock12.map charge).sum = 24 := by decide +kernel
theorem charge_block13 : (squareTermsBlock13.map charge).sum = 18 := by decide +kernel
theorem charge_block14 : (squareTermsBlock14.map charge).sum = 16 := by decide +kernel
theorem charge_block15 : (squareTermsBlock15.map charge).sum = 16 := by decide +kernel
theorem charge_block16 : (squareTermsBlock16.map charge).sum = 13 := by decide +kernel
theorem charge_block17 : (squareTermsBlock17.map charge).sum = 17 := by decide +kernel
theorem charge_block18 : (squareTermsBlock18.map charge).sum = 17 := by decide +kernel
theorem charge_block19 : (squareTermsBlock19.map charge).sum = 17 := by decide +kernel
theorem charge_block20 : (squareTermsBlock20.map charge).sum = 7 := by decide +kernel
theorem charge_block21 : (squareTermsBlock21.map charge).sum = 15 := by decide +kernel
theorem charge_block22 : (squareTermsBlock22.map charge).sum = 17 := by decide +kernel
theorem charge_block23 : (squareTermsBlock23.map charge).sum = 13 := by decide +kernel
theorem charge_block24 : (squareTermsBlock24.map charge).sum = 25 := by decide +kernel
theorem charge_block25 : (squareTermsBlock25.map charge).sum = 9 := by decide +kernel
theorem charge_block26 : (squareTermsBlock26.map charge).sum = 17 := by decide +kernel
theorem charge_block27 : (squareTermsBlock27.map charge).sum = 7 := by decide +kernel
theorem charge_block28 : (squareTermsBlock28.map charge).sum = 18 := by decide +kernel
theorem charge_block29 : (squareTermsBlock29.map charge).sum = 32 := by decide +kernel
theorem charge_block30 : (squareTermsBlock30.map charge).sum = 32 := by decide +kernel
theorem charge_block31 : (squareTermsBlock31.map charge).sum = 32 := by decide +kernel
theorem charge_block32 : (squareTermsBlock32.map charge).sum = 32 := by decide +kernel
theorem charge_block33 : (squareTermsBlock33.map charge).sum = 32 := by decide +kernel
theorem charge_block34 : (squareTermsBlock34.map charge).sum = 32 := by decide +kernel
theorem charge_block35 : (squareTermsBlock35.map charge).sum = 32 := by decide +kernel
theorem charge_block36 : (squareTermsBlock36.map charge).sum = 23 := by decide +kernel
end RefinedBMV.AllNCubic
