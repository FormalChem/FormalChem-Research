module

public import FormalChemResearch.CoupledCluster.SD.Quadric

@[expose] public section


namespace FormalChemResearch.CCSD.Four

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def S4 (a : Exc 4 4 1) : ℤ := if a.fst = a.snd then 3 else 0
def D0 (b : B) : ℤ :=
  if b.fst = b.snd then if b.fst.val = {2,3} then -2 else 1 else 0

def D4 (b : B) : ℤ :=
  if b.fst = b.snd then 3
  else if b.fst.val = {0,1} ∧ b.snd.val = {2,3} then 3
  else if b.fst.val = {2,3} ∧ b.snd.val = {0,1} then 18 else 0

def sq4 (b : B) : ℤ := if b.fst = b.snd then 18 else 0

def dir4 (b : B) : ℤ := if b.fst.val = {0,1} ∧ b.snd.val = {2,3} then 1 else 0
def dir0 (b : B) : ℤ := if b.fst.val = {0,1} ∧ b.snd.val = {0,1} then 1 else 0

theorem S4_square : ∀ b, wedge rfl S4 S4 b = sq4 b := by decide +kernel
theorem zeroD0 : wedge rfl D0 D0 top4 = 0 := by decide +kernel
theorem zeroT4 : ∀ z, wedge rfl S4 (fun b => sq4 b - 6 * D4 b) z = 0 := by decide +kernel
theorem zeroQ4 : wedge rfl D4 (fun b => 2 * D4 b - sq4 b) top4 = 0 := by decide +kernel

theorem ker4 : ∀ z, wedge rfl S4 dir4 z = 0 := by decide +kernel
theorem dQ4 : wedge rfl dir4 (fun b => 4 * D4 b - sq4 b) top4 = 72 := by decide +kernel
theorem dQ0 : wedge rfl dir0 D0 top4 = -2 := by decide +kernel

end FormalChemResearch.CCSD.Four
