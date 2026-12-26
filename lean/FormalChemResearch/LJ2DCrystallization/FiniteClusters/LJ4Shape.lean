module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

-- Constant, squared distances, upper triangular products, pair energies and virials.
def point (X : Config 2 4) : List ℝ :=
  [1, (sqDist X 0 1), (sqDist X 0 2), (sqDist X 0 3), (sqDist X 1 2), (sqDist X 1 3), (sqDist X 2 3), (sqDist X 0 1)*(sqDist X 0 1), (sqDist X 0 1)*(sqDist X 0 2), (sqDist X 0 1)*(sqDist X 0 3), (sqDist X 0 1)*(sqDist X 1 2), (sqDist X 0 1)*(sqDist X 1 3), (sqDist X 0 1)*(sqDist X 2 3), (sqDist X 0 2)*(sqDist X 0 2), (sqDist X 0 2)*(sqDist X 0 3), (sqDist X 0 2)*(sqDist X 1 2), (sqDist X 0 2)*(sqDist X 1 3), (sqDist X 0 2)*(sqDist X 2 3), (sqDist X 0 3)*(sqDist X 0 3), (sqDist X 0 3)*(sqDist X 1 2), (sqDist X 0 3)*(sqDist X 1 3), (sqDist X 0 3)*(sqDist X 2 3), (sqDist X 1 2)*(sqDist X 1 2), (sqDist X 1 2)*(sqDist X 1 3), (sqDist X 1 2)*(sqDist X 2 3), (sqDist X 1 3)*(sqDist X 1 3), (sqDist X 1 3)*(sqDist X 2 3), (sqDist X 2 3)*(sqDist X 2 3), ljPair (sqDist X 0 1), ljPair (sqDist X 0 2), ljPair (sqDist X 0 3), ljPair (sqDist X 1 2), ljPair (sqDist X 1 3), ljPair (sqDist X 2 3), tau (sqDist X 0 1), tau (sqDist X 0 2), tau (sqDist X 0 3), tau (sqDist X 1 2), tau (sqDist X 1 3), tau (sqDist X 2 3)]

structure Box where
  a0 : ℤ
  b0 : ℤ
  a1 : ℤ
  b1 : ℤ
  a2 : ℤ
  b2 : ℤ
  a3 : ℤ
  b3 : ℤ
  a4 : ℤ
  b4 : ℤ
  a5 : ℤ
  b5 : ℤ

structure State (X : Config 2 4) (B : Box) : Prop where
  p0 : 0 < (sqDist X 0 1)
  e0 : ljPair (sqDist X 0 1) < -1/10
  h0 : Inside B.a0 B.b0 (sqDist X 0 1)
  l0 : 0 ≤ B.a0
  p1 : 0 < (sqDist X 0 2)
  e1 : ljPair (sqDist X 0 2) < -1/10
  h1 : Inside B.a1 B.b1 (sqDist X 0 2)
  l1 : 0 ≤ B.a1
  p2 : 0 < (sqDist X 0 3)
  e2 : ljPair (sqDist X 0 3) < -1/10
  h2 : Inside B.a2 B.b2 (sqDist X 0 3)
  l2 : 0 ≤ B.a2
  p3 : 0 < (sqDist X 1 2)
  e3 : ljPair (sqDist X 1 2) < -1/10
  h3 : Inside B.a3 B.b3 (sqDist X 1 2)
  l3 : 0 ≤ B.a3
  p4 : 0 < (sqDist X 1 3)
  e4 : ljPair (sqDist X 1 3) < -1/10
  h4 : Inside B.a4 B.b4 (sqDist X 1 3)
  l4 : 0 ≤ B.a4
  p5 : 0 < (sqDist X 2 3)
  e5 : ljPair (sqDist X 2 3) < -1/10
  h5 : Inside B.a5 B.b5 (sqDist X 2 3)
  l5 : 0 ≤ B.a5
  o01 : (sqDist X 0 2) ≤ (sqDist X 0 1)
  o02 : (sqDist X 0 3) ≤ (sqDist X 0 1)
  o03 : (sqDist X 1 2) ≤ (sqDist X 0 1)
  o04 : (sqDist X 1 3) ≤ (sqDist X 0 1)
  o05 : (sqDist X 2 3) ≤ (sqDist X 0 1)
  o12 : (sqDist X 0 3) ≤ (sqDist X 0 2)
  o13 : (sqDist X 1 2) ≤ (sqDist X 0 2)
  o14 : (sqDist X 1 3) ≤ (sqDist X 0 2)
  energy : ljPair (sqDist X 0 1) + ljPair (sqDist X 0 2) + ljPair (sqDist X 0 3) + ljPair (sqDist X 1 2) + ljPair (sqDist X 1 3) + ljPair (sqDist X 2 3) ≤ -101468417169/20000000000
  virial : tau (sqDist X 0 1) + tau (sqDist X 0 2) + tau (sqDist X 0 3) + tau (sqDist X 1 2) + tau (sqDist X 1 3) + tau (sqDist X 2 3) = 0

variable {X : Config 2 4} {B : Box}

def unit0 : Row := [1]
theorem at0 (X : Config 2 4) : dot unit0 (point X) = 1 := by simp [point,unit0,dot]

def unit1 : Row := [0, 1]
theorem at1 (X : Config 2 4) : dot unit1 (point X) = (sqDist X 0 1) := by simp [point,unit1,dot]

def unit2 : Row := [0, 0, 1]
theorem at2 (X : Config 2 4) : dot unit2 (point X) = (sqDist X 0 2) := by simp [point,unit2,dot]

def unit3 : Row := [0, 0, 0, 1]
theorem at3 (X : Config 2 4) : dot unit3 (point X) = (sqDist X 0 3) := by simp [point,unit3,dot]

def unit4 : Row := [0, 0, 0, 0, 1]
theorem at4 (X : Config 2 4) : dot unit4 (point X) = (sqDist X 1 2) := by simp [point,unit4,dot]

def unit5 : Row := [0, 0, 0, 0, 0, 1]
theorem at5 (X : Config 2 4) : dot unit5 (point X) = (sqDist X 1 3) := by simp [point,unit5,dot]

def unit6 : Row := [0, 0, 0, 0, 0, 0, 1]
theorem at6 (X : Config 2 4) : dot unit6 (point X) = (sqDist X 2 3) := by simp [point,unit6,dot]

def unit7 : Row := [0, 0, 0, 0, 0, 0, 0, 1]
theorem at7 (X : Config 2 4) : dot unit7 (point X) = (sqDist X 0 1)*(sqDist X 0 1) := by simp [point,unit7,dot]

def unit8 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at8 (X : Config 2 4) : dot unit8 (point X) = (sqDist X 0 1)*(sqDist X 0 2) := by simp [point,unit8,dot]

def unit9 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at9 (X : Config 2 4) : dot unit9 (point X) = (sqDist X 0 1)*(sqDist X 0 3) := by simp [point,unit9,dot]

def unit10 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at10 (X : Config 2 4) : dot unit10 (point X) = (sqDist X 0 1)*(sqDist X 1 2) := by simp [point,unit10,dot]

def unit11 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at11 (X : Config 2 4) : dot unit11 (point X) = (sqDist X 0 1)*(sqDist X 1 3) := by simp [point,unit11,dot]

def unit12 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at12 (X : Config 2 4) : dot unit12 (point X) = (sqDist X 0 1)*(sqDist X 2 3) := by simp [point,unit12,dot]

def unit13 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at13 (X : Config 2 4) : dot unit13 (point X) = (sqDist X 0 2)*(sqDist X 0 2) := by simp [point,unit13,dot]

def unit14 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at14 (X : Config 2 4) : dot unit14 (point X) = (sqDist X 0 2)*(sqDist X 0 3) := by simp [point,unit14,dot]

def unit15 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at15 (X : Config 2 4) : dot unit15 (point X) = (sqDist X 0 2)*(sqDist X 1 2) := by simp [point,unit15,dot]

def unit16 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at16 (X : Config 2 4) : dot unit16 (point X) = (sqDist X 0 2)*(sqDist X 1 3) := by simp [point,unit16,dot]

def unit17 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at17 (X : Config 2 4) : dot unit17 (point X) = (sqDist X 0 2)*(sqDist X 2 3) := by simp [point,unit17,dot]

def unit18 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at18 (X : Config 2 4) : dot unit18 (point X) = (sqDist X 0 3)*(sqDist X 0 3) := by simp [point,unit18,dot]

def unit19 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at19 (X : Config 2 4) : dot unit19 (point X) = (sqDist X 0 3)*(sqDist X 1 2) := by simp [point,unit19,dot]

def unit20 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at20 (X : Config 2 4) : dot unit20 (point X) = (sqDist X 0 3)*(sqDist X 1 3) := by simp [point,unit20,dot]

def unit21 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at21 (X : Config 2 4) : dot unit21 (point X) = (sqDist X 0 3)*(sqDist X 2 3) := by simp [point,unit21,dot]

def unit22 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at22 (X : Config 2 4) : dot unit22 (point X) = (sqDist X 1 2)*(sqDist X 1 2) := by simp [point,unit22,dot]

def unit23 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at23 (X : Config 2 4) : dot unit23 (point X) = (sqDist X 1 2)*(sqDist X 1 3) := by simp [point,unit23,dot]

def unit24 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at24 (X : Config 2 4) : dot unit24 (point X) = (sqDist X 1 2)*(sqDist X 2 3) := by simp [point,unit24,dot]

def unit25 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at25 (X : Config 2 4) : dot unit25 (point X) = (sqDist X 1 3)*(sqDist X 1 3) := by simp [point,unit25,dot]

def unit26 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at26 (X : Config 2 4) : dot unit26 (point X) = (sqDist X 1 3)*(sqDist X 2 3) := by simp [point,unit26,dot]

def unit27 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
theorem at27 (X : Config 2 4) : dot unit27 (point X) = (sqDist X 2 3)*(sqDist X 2 3) := by simp [point,unit27,dot]
theorem rev8 (X : Config 2 4) : dot unit8 (point X) = (sqDist X 0 2)*(sqDist X 0 1) := by rw [at8,mul_comm]
theorem rev9 (X : Config 2 4) : dot unit9 (point X) = (sqDist X 0 3)*(sqDist X 0 1) := by rw [at9,mul_comm]
theorem rev10 (X : Config 2 4) : dot unit10 (point X) = (sqDist X 1 2)*(sqDist X 0 1) := by rw [at10,mul_comm]
theorem rev11 (X : Config 2 4) : dot unit11 (point X) = (sqDist X 1 3)*(sqDist X 0 1) := by rw [at11,mul_comm]
theorem rev12 (X : Config 2 4) : dot unit12 (point X) = (sqDist X 2 3)*(sqDist X 0 1) := by rw [at12,mul_comm]
theorem rev14 (X : Config 2 4) : dot unit14 (point X) = (sqDist X 0 3)*(sqDist X 0 2) := by rw [at14,mul_comm]
theorem rev15 (X : Config 2 4) : dot unit15 (point X) = (sqDist X 1 2)*(sqDist X 0 2) := by rw [at15,mul_comm]
theorem rev16 (X : Config 2 4) : dot unit16 (point X) = (sqDist X 1 3)*(sqDist X 0 2) := by rw [at16,mul_comm]
theorem rev17 (X : Config 2 4) : dot unit17 (point X) = (sqDist X 2 3)*(sqDist X 0 2) := by rw [at17,mul_comm]
theorem rev19 (X : Config 2 4) : dot unit19 (point X) = (sqDist X 1 2)*(sqDist X 0 3) := by rw [at19,mul_comm]
theorem rev20 (X : Config 2 4) : dot unit20 (point X) = (sqDist X 1 3)*(sqDist X 0 3) := by rw [at20,mul_comm]
theorem rev21 (X : Config 2 4) : dot unit21 (point X) = (sqDist X 2 3)*(sqDist X 0 3) := by rw [at21,mul_comm]
theorem rev23 (X : Config 2 4) : dot unit23 (point X) = (sqDist X 1 3)*(sqDist X 1 2) := by rw [at23,mul_comm]
theorem rev24 (X : Config 2 4) : dot unit24 (point X) = (sqDist X 2 3)*(sqDist X 1 2) := by rw [at24,mul_comm]
theorem rev26 (X : Config 2 4) : dot unit26 (point X) = (sqDist X 2 3)*(sqDist X 1 3) := by rw [at26,mul_comm]

def bounds (B : Box) : Bounds := [(den^2*1,den^2*1), (den*B.a0,den*B.b0), (den*B.a1,den*B.b1), (den*B.a2,den*B.b2), (den*B.a3,den*B.b3), (den*B.a4,den*B.b4), (den*B.a5,den*B.b5), (B.a0*B.a0,B.b0*B.b0), (B.a0*B.a1,B.b0*B.b1), (B.a0*B.a2,B.b0*B.b2), (B.a0*B.a3,B.b0*B.b3), (B.a0*B.a4,B.b0*B.b4), (B.a0*B.a5,B.b0*B.b5), (B.a1*B.a1,B.b1*B.b1), (B.a1*B.a2,B.b1*B.b2), (B.a1*B.a3,B.b1*B.b3), (B.a1*B.a4,B.b1*B.b4), (B.a1*B.a5,B.b1*B.b5), (B.a2*B.a2,B.b2*B.b2), (B.a2*B.a3,B.b2*B.b3), (B.a2*B.a4,B.b2*B.b4), (B.a2*B.a5,B.b2*B.b5), (B.a3*B.a3,B.b3*B.b3), (B.a3*B.a4,B.b3*B.b4), (B.a3*B.a5,B.b3*B.b5), (B.a4*B.a4,B.b4*B.b4), (B.a4*B.a5,B.b4*B.b5), (B.a5*B.a5,B.b5*B.b5), (den^2*(-1),den^2*0), (den^2*(-1),den^2*0), (den^2*(-1),den^2*0), (den^2*(-1),den^2*0), (den^2*(-1),den^2*0), (den^2*(-1),den^2*0), (den^2*(-8),den^2*8), (den^2*(-8),den^2*8), (den^2*(-8),den^2*8), (den^2*(-8),den^2*8), (den^2*(-8),den^2*8), (den^2*(-8),den^2*8)]

theorem State.covers (h : State X B) : Covers (bounds B) (point X) := by
  exact ⟨scaled (a:=1) (b:=1) (by norm_num),
    scaledDist h.h0,
    scaledDist h.h1,
    scaledDist h.h2,
    scaledDist h.h3,
    scaledDist h.h4,
    scaledDist h.h5,
    rectangle h.h0 h.h0 h.l0 h.l0,
    rectangle h.h0 h.h1 h.l0 h.l1,
    rectangle h.h0 h.h2 h.l0 h.l2,
    rectangle h.h0 h.h3 h.l0 h.l3,
    rectangle h.h0 h.h4 h.l0 h.l4,
    rectangle h.h0 h.h5 h.l0 h.l5,
    rectangle h.h1 h.h1 h.l1 h.l1,
    rectangle h.h1 h.h2 h.l1 h.l2,
    rectangle h.h1 h.h3 h.l1 h.l3,
    rectangle h.h1 h.h4 h.l1 h.l4,
    rectangle h.h1 h.h5 h.l1 h.l5,
    rectangle h.h2 h.h2 h.l2 h.l2,
    rectangle h.h2 h.h3 h.l2 h.l3,
    rectangle h.h2 h.h4 h.l2 h.l4,
    rectangle h.h2 h.h5 h.l2 h.l5,
    rectangle h.h3 h.h3 h.l3 h.l3,
    rectangle h.h3 h.h4 h.l3 h.l4,
    rectangle h.h3 h.h5 h.l3 h.l5,
    rectangle h.h4 h.h4 h.l4 h.l4,
    rectangle h.h4 h.h5 h.l4 h.l5,
    rectangle h.h5 h.h5 h.l5 h.l5,
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e0.le.trans (by norm_num)⟩),
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e1.le.trans (by norm_num)⟩),
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e2.le.trans (by norm_num)⟩),
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e3.le.trans (by norm_num)⟩),
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e4.le.trans (by norm_num)⟩),
    scaled (a:=-1) (b:=0) (by push_cast; exact ⟨ljPair_ge_neg_one _, h.e5.le.trans (by norm_num)⟩),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p0 h.e0),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p1 h.e1),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p2 h.e2),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p3 h.e3),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p4 h.e4),
    scaled (a:=-8) (b:=8) (by push_cast; exact tau_bounds h.p5 h.e5), trivial⟩

def objective (u : ℕ) (v : ℤ) : Row := [101468417169*(u:ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20000000000*(u:ℤ), 20000000000*(u:ℤ), 20000000000*(u:ℤ), 20000000000*(u:ℤ), 20000000000*(u:ℤ), 20000000000*(u:ℤ), v, v, v, v, v, v]

theorem State.cost (h : State X B) (u : ℕ) (v : ℤ) : dot (objective u v) (point X) ≤ 0 := by
  simp only [objective,point,dot]
  push_cast
  linear_combination (20000000000*(u:ℝ))*h.energy + (v:ℝ)*h.virial

def lift0 (s : Scalar) : Row := [s.c, s.x, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift0_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 0 1)) : Valid (point X) (lift0 s) := by
  unfold Valid; simp [point,dot,lift0]; unfold Scalar.val at h; convert h using 1; ring

def lift1 (s : Scalar) : Row := [s.c, 0, s.x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift1_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 0 2)) : Valid (point X) (lift1 s) := by
  unfold Valid; simp [point,dot,lift1]; unfold Scalar.val at h; convert h using 1; ring

def lift2 (s : Scalar) : Row := [s.c, 0, 0, s.x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift2_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 0 3)) : Valid (point X) (lift2 s) := by
  unfold Valid; simp [point,dot,lift2]; unfold Scalar.val at h; convert h using 1; ring

def lift3 (s : Scalar) : Row := [s.c, 0, 0, 0, s.x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift3_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 1 2)) : Valid (point X) (lift3 s) := by
  unfold Valid; simp [point,dot,lift3]; unfold Scalar.val at h; convert h using 1; ring

def lift4 (s : Scalar) : Row := [s.c, 0, 0, 0, 0, s.x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift4_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 1 3)) : Valid (point X) (lift4 s) := by
  unfold Valid; simp [point,dot,lift4]; unfold Scalar.val at h; convert h using 1; ring

def lift5 (s : Scalar) : Row := [s.c, 0, 0, 0, 0, 0, s.x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.y, 0, 0, 0, 0, 0, s.u, 0, 0, 0, 0, 0, s.v]
theorem lift5_ok {s : Scalar} (h : 0 ≤ s.val (sqDist X 2 3)) : Valid (point X) (lift5 s) := by
  unfold Valid; simp [point,dot,lift5]; unfold Scalar.val at h; convert h using 1; ring

end
end MorseAnd2DLJ.Pilot
