module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Cones

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

-- Heron
def geo188 : Row := [0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 2, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, -1]
theorem geo188_ok (X : Config 2 4) : Valid (point X) geo188 := by
  unfold Valid; simp only [point,dot,geo188]; push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert sq_nonneg (2*((X 0 0 - X 1 0)*(X 0 1 - X 2 1) - (X 0 1 - X 1 1)*(X 0 0 - X 2 0))) using 1
  ring

def tri189 (p q : ℤ) : Row := [0, -(p*q), p*q+p^2, 0, p*q+q^2]
theorem tri189_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri189 p q) := by
  unfold Valid; simp only [point,dot,tri189,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 2 0) + (q:ℝ)*(X 1 0 - X 2 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 2 1) + (q:ℝ)*(X 1 1 - X 2 1))) using 1
  ring

def tri191 (p q : ℤ) : Row := [0, p*q+p^2, -(p*q), 0, p*q+q^2]
theorem tri191_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri191 p q) := by
  unfold Valid; simp only [point,dot,tri191,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 1 0) - (q:ℝ)*(X 1 0 - X 2 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 1 1) - (q:ℝ)*(X 1 1 - X 2 1))) using 1
  ring

def tri193 (p q : ℤ) : Row := [0, p*q+p^2, p*q+q^2, 0, -(p*q)]
theorem tri193_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri193 p q) := by
  unfold Valid; simp only [point,dot,tri193,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 1 0) + (q:ℝ)*(X 0 0 - X 2 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 1 1) + (q:ℝ)*(X 0 1 - X 2 1))) using 1
  ring

-- Heron
def geo195 : Row := [0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, -1]
theorem geo195_ok (X : Config 2 4) : Valid (point X) geo195 := by
  unfold Valid; simp only [point,dot,geo195]; push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert sq_nonneg (2*((X 0 0 - X 1 0)*(X 0 1 - X 3 1) - (X 0 1 - X 1 1)*(X 0 0 - X 3 0))) using 1
  ring

def tri196 (p q : ℤ) : Row := [0, -(p*q), 0, p*q+p^2, 0, p*q+q^2]
theorem tri196_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri196 p q) := by
  unfold Valid; simp only [point,dot,tri196,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 3 0) + (q:ℝ)*(X 1 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 3 1) + (q:ℝ)*(X 1 1 - X 3 1))) using 1
  ring

def tri198 (p q : ℤ) : Row := [0, p*q+p^2, 0, -(p*q), 0, p*q+q^2]
theorem tri198_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri198 p q) := by
  unfold Valid; simp only [point,dot,tri198,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 1 0) - (q:ℝ)*(X 1 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 1 1) - (q:ℝ)*(X 1 1 - X 3 1))) using 1
  ring

def tri200 (p q : ℤ) : Row := [0, p*q+p^2, 0, p*q+q^2, 0, -(p*q)]
theorem tri200_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri200 p q) := by
  unfold Valid; simp only [point,dot,tri200,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 1 0) + (q:ℝ)*(X 0 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 1 1) + (q:ℝ)*(X 0 1 - X 3 1))) using 1
  ring

-- Heron
def geo202 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 2, -1, 0, 0, 2, 0, 0, 0, 0, 0, -1]
theorem geo202_ok (X : Config 2 4) : Valid (point X) geo202 := by
  unfold Valid; simp only [point,dot,geo202]; push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert sq_nonneg (2*((X 0 0 - X 2 0)*(X 0 1 - X 3 1) - (X 0 1 - X 2 1)*(X 0 0 - X 3 0))) using 1
  ring

def tri203 (p q : ℤ) : Row := [0, 0, -(p*q), p*q+p^2, 0, 0, p*q+q^2]
theorem tri203_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri203 p q) := by
  unfold Valid; simp only [point,dot,tri203,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 3 0) + (q:ℝ)*(X 2 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 3 1) + (q:ℝ)*(X 2 1 - X 3 1))) using 1
  ring

def tri205 (p q : ℤ) : Row := [0, 0, p*q+p^2, -(p*q), 0, 0, p*q+q^2]
theorem tri205_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri205 p q) := by
  unfold Valid; simp only [point,dot,tri205,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 2 0) - (q:ℝ)*(X 2 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 2 1) - (q:ℝ)*(X 2 1 - X 3 1))) using 1
  ring

def tri207 (p q : ℤ) : Row := [0, 0, p*q+p^2, p*q+q^2, 0, 0, -(p*q)]
theorem tri207_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri207 p q) := by
  unfold Valid; simp only [point,dot,tri207,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 0 0 - X 2 0) + (q:ℝ)*(X 0 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 0 1 - X 2 1) + (q:ℝ)*(X 0 1 - X 3 1))) using 1
  ring

-- Heron
def geo209 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 2, -1, 2, -1]
theorem geo209_ok (X : Config 2 4) : Valid (point X) geo209 := by
  unfold Valid; simp only [point,dot,geo209]; push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert sq_nonneg (2*((X 1 0 - X 2 0)*(X 1 1 - X 3 1) - (X 1 1 - X 2 1)*(X 1 0 - X 3 0))) using 1
  ring

def tri210 (p q : ℤ) : Row := [0, 0, 0, 0, -(p*q), p*q+p^2, p*q+q^2]
theorem tri210_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri210 p q) := by
  unfold Valid; simp only [point,dot,tri210,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 1 0 - X 3 0) + (q:ℝ)*(X 2 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 1 1 - X 3 1) + (q:ℝ)*(X 2 1 - X 3 1))) using 1
  ring

def tri212 (p q : ℤ) : Row := [0, 0, 0, 0, p*q+p^2, -(p*q), p*q+q^2]
theorem tri212_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri212 p q) := by
  unfold Valid; simp only [point,dot,tri212,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 1 0 - X 2 0) - (q:ℝ)*(X 2 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 1 1 - X 2 1) - (q:ℝ)*(X 2 1 - X 3 1))) using 1
  ring

def tri214 (p q : ℤ) : Row := [0, 0, 0, 0, p*q+p^2, p*q+q^2, -(p*q)]
theorem tri214_ok (X : Config 2 4) (p q : ℤ) : Valid (point X) (tri214 p q) := by
  unfold Valid; simp only [point,dot,tri214,sqDist,Fin.sum_univ_two]; push_cast
  convert add_nonneg (sq_nonneg ((p:ℝ)*(X 1 0 - X 2 0) + (q:ℝ)*(X 1 0 - X 3 0))) (sq_nonneg ((p:ℝ)*(X 1 1 - X 2 1) + (q:ℝ)*(X 1 1 - X 3 1))) using 1
  ring

-- distance_moment
def geo216 : Row := [0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 2]
theorem geo216_ok (X : Config 2 4) : Valid (point X) geo216 := by
  unfold Valid; simp only [point,dot,geo216]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 0 2))) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 1 2))) (sq_nonneg ((sqDist X 0 2)-(sqDist X 1 2))))) using 1
  ring

-- centered_moment
def geo217 : Row := [0, 0, 0, 0, 0, 0, 0, 4, -4, 0, -4, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 4]
theorem geo217_ok (X : Config 2 4) : Valid (point X) geo217 := by
  unfold Valid; simp only [point,dot,geo217]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 0 2))) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 1 2))) (sq_nonneg ((sqDist X 0 2)-(sqDist X 1 2))))) using 1
  ring

-- distance_moment
def geo218 : Row := [0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 2]
theorem geo218_ok (X : Config 2 4) : Valid (point X) geo218 := by
  unfold Valid; simp only [point,dot,geo218]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 0 3))) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 1 3))) (sq_nonneg ((sqDist X 0 3)-(sqDist X 1 3))))) using 1
  ring

-- centered_moment
def geo219 : Row := [0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 4]
theorem geo219_ok (X : Config 2 4) : Valid (point X) geo219 := by
  unfold Valid; simp only [point,dot,geo219]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 0 3))) (add_nonneg (sq_nonneg ((sqDist X 0 1)-(sqDist X 1 3))) (sq_nonneg ((sqDist X 0 3)-(sqDist X 1 3))))) using 1
  ring

-- distance_moment
def geo220 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, -2, 0, 0, 0, 0, 0, 2]
theorem geo220_ok (X : Config 2 4) : Valid (point X) geo220 := by
  unfold Valid; simp only [point,dot,geo220]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (add_nonneg (sq_nonneg ((sqDist X 0 2)-(sqDist X 0 3))) (add_nonneg (sq_nonneg ((sqDist X 0 2)-(sqDist X 2 3))) (sq_nonneg ((sqDist X 0 3)-(sqDist X 2 3))))) using 1
  ring

-- centered_moment
def geo221 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, -4, 4, 0, 0, -4, 0, 0, 0, 0, 0, 4]
theorem geo221_ok (X : Config 2 4) : Valid (point X) geo221 := by
  unfold Valid; simp only [point,dot,geo221]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg ((sqDist X 0 2)-(sqDist X 0 3))) (add_nonneg (sq_nonneg ((sqDist X 0 2)-(sqDist X 2 3))) (sq_nonneg ((sqDist X 0 3)-(sqDist X 2 3))))) using 1
  ring

-- distance_moment
def geo222 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 2, -2, 2]
theorem geo222_ok (X : Config 2 4) : Valid (point X) geo222 := by
  unfold Valid; simp only [point,dot,geo222]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (add_nonneg (sq_nonneg ((sqDist X 1 2)-(sqDist X 1 3))) (add_nonneg (sq_nonneg ((sqDist X 1 2)-(sqDist X 2 3))) (sq_nonneg ((sqDist X 1 3)-(sqDist X 2 3))))) using 1
  ring

-- centered_moment
def geo223 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, -4, 4, -4, 4]
theorem geo223_ok (X : Config 2 4) : Valid (point X) geo223 := by
  unfold Valid; simp only [point,dot,geo223]; push_cast
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg ((sqDist X 1 2)-(sqDist X 1 3))) (add_nonneg (sq_nonneg ((sqDist X 1 2)-(sqDist X 2 3))) (sq_nonneg ((sqDist X 1 3)-(sqDist X 2 3))))) using 1
  ring

-- distance_moment
def geo224 : Row := [0, 0, 0, 0, 0, 0, 0, 13, -6, -6, -6, -6, -6, 13, -6, -6, -6, -6, 13, -6, -6, -6, 13, -6, -6, 13, -6, 13]
theorem geo224_ok (X : Config 2 4) : Valid (point X) geo224 := by
  unfold Valid; simp only [point,dot,geo224]; push_cast
  have h := rank_d_distance_moment_ineq_dim2 X (by decide)
  norm_num [pairs4,Finset.sum_insert] at h
  linear_combination 16*h

-- centered_moment
def geo225 : Row := [0, 0, 0, 0, 0, 0, 0, 9, -6, -6, -6, -6, 2, 9, -6, -6, 2, -6, 9, 2, -6, -6, 9, -6, -6, 9, -6, 9]
theorem geo225_ok (X : Config 2 4) : Valid (point X) geo225 := by
  unfold Valid; simp only [point,dot,geo225]; push_cast
  simp only [sqDist,Fin.sum_univ_two]
  convert add_nonneg (sq_nonneg (((X 0 0 - X 1 0)^2-(X 0 1 - X 1 1)^2) + ((X 0 0 - X 2 0)^2-(X 0 1 - X 2 1)^2) + ((X 0 0 - X 3 0)^2-(X 0 1 - X 3 1)^2) + ((X 1 0 - X 2 0)^2-(X 1 1 - X 2 1)^2) + ((X 1 0 - X 3 0)^2-(X 1 1 - X 3 1)^2) + ((X 2 0 - X 3 0)^2-(X 2 1 - X 3 1)^2))) (sq_nonneg ((2*(X 0 0 - X 1 0)*(X 0 1 - X 1 1)) + (2*(X 0 0 - X 2 0)*(X 0 1 - X 2 1)) + (2*(X 0 0 - X 3 0)*(X 0 1 - X 3 1)) + (2*(X 1 0 - X 2 0)*(X 1 1 - X 2 1)) + (2*(X 1 0 - X 3 0)*(X 1 1 - X 3 1)) + (2*(X 2 0 - X 3 0)*(X 2 1 - X 3 1)))) using 1
  ring

end
end MorseAnd2DLJ.Pilot
