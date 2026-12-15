import Conjectures.CoupledCluster.Stage11CCSD.Quadric

namespace W4_CoupledCluster.Stage11CCSD.Four

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def S4 (a : Exc 4 4 1) : ℤ := if a.1 = a.2 then 3 else 0
def D0 (b : B) : ℤ :=
  if b.1 = b.2 then if b.1.val = {2,3} then -2 else 1 else 0

def D4 (b : B) : ℤ :=
  if b.1 = b.2 then 3
  else if b.1.val = {0,1} ∧ b.2.val = {2,3} then 3
  else if b.1.val = {2,3} ∧ b.2.val = {0,1} then 18 else 0

def sq4 (b : B) : ℤ := if b.1 = b.2 then 18 else 0

def dir4 (b : B) : ℤ := if b.1.val = {0,1} ∧ b.2.val = {2,3} then 1 else 0
def dir0 (b : B) : ℤ := if b.1.val = {0,1} ∧ b.2.val = {0,1} then 1 else 0

theorem S4_square : ∀ b, wedge rfl S4 S4 b = sq4 b := by decide +kernel
theorem zeroD0 : wedge rfl D0 D0 top4 = 0 := by decide +kernel
theorem zeroT4 : ∀ z, wedge rfl S4 (fun b => sq4 b - 6 * D4 b) z = 0 := by decide +kernel
theorem zeroQ4 : wedge rfl D4 (fun b => 2 * D4 b - sq4 b) top4 = 0 := by decide +kernel

theorem ker4 : ∀ z, wedge rfl S4 dir4 z = 0 := by decide +kernel
theorem dQ4 : wedge rfl dir4 (fun b => 4 * D4 b - sq4 b) top4 = 72 := by decide +kernel
theorem dQ0 : wedge rfl dir0 D0 top4 = -2 := by decide +kernel

end W4_CoupledCluster.Stage11CCSD.Four
