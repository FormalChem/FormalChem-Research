import Conjectures.CoupledCluster.CCN2RHFBranchData

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed
noncomputable section

-- Block 1 (B1u) is solved first. Its enclosure becomes an input to block 0 (Ag).
def acc (b : Pair) : ℕ := if b = 1 then 30 else 200
def scale : ℕ := 1000000000000
def radius (b : Pair) : ℝ := (acc b : ℝ) / scale
def outer : ℝ := 11/10000

def near (s b i : Pair) (e : ℕ) : TM :=
  {(TM.row (curve s b i)) with e := ↑(e * D / scale + 1)}

def input (s b : Pair) (dir : Option Pair) (a i : Pair) : Jet :=
  if a = b then
    ⟨near s b i (if dir.isSome then 1100000000 else 0),
      if dir = some i then TM.exact D else TM.exact 0⟩
  else if b = 1 then Jet.fixed (TM.exact 0) else Jet.fixed (near s a i (acc a))

def prec (s b i j : Pair) : TM := TM.exact (preZ s b i j)

def testModel (s b i : Pair) (dir : Option Pair) :=
  let v := fun j => (equation b j).jet s (input s b dir) (hint s)
  let f := fun j => (prec s b i j).mul (if dir.isSome then (v j).slope else (v j).val)
  let a := (f 0).add (f 1)
  if dir = some i then (TM.exact D).sub a else a.neg

def bounded (t : TM) (m n : ℕ) : Bool :=
  N2TM.forceTM (store t) fun v => v.ok && decide ((v.m + v.e)*n ≤ (m:ℤ)*D)

def verify (s b i : Pair) (dir : Option Pair) : Bool :=
  if dir.isSome then bounded (testModel s b i dir) 1 4
  else bounded (testModel s b i dir) (acc b) (3*scale)

theorem bounded_sound {t : TM} {x y : ℝ} {m n : ℕ} (hx : |x| ≤ 1)
    (ht : t.Mem x y) (h : bounded t m n = true) (hn : 0 < n) : |y| ≤ (m:ℝ) / n := by
  simp only [bounded, N2TM.forceTM_eq, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  have ha := TM.bound hx (stored ht) h.1
  have hb : (((store t).m : ℝ) + (store t).e) * n ≤ (m:ℝ) * D := by exact_mod_cast h.2
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [abs_mul,abs_of_pos hd] at ha
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hb

end
end W4_CoupledCluster.CCN2RHFBranch
