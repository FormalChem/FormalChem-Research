import CertifiedData
import SourceSupport
import Support113_0
import Support122_0
import Support131_0
import Support212_0
import Support221_0
import Support311_0
import Support113_1
import Support122_1
import Support131_1
import Support212_1
import Support221_1
import Support311_1
import Support113_102
import Support122_102
import Support131_102
import Support212_102
import Support221_102
import Support311_102
import Support113_120
import Support122_120
import Support131_120
import Support212_120
import Support221_120
import Support311_120
import Support113_201
import Support122_201
import Support131_201
import Support212_201
import Support221_201
import Support311_201
import Support113_210
import Support122_210
import Support131_210
import Support212_210
import Support221_210
import Support311_210
import Support113_021
import Support122_021
import Support131_021
import Support212_021
import Support221_021
import Support311_021

namespace RefinedBMV.Phase7H.Newton.Code

def axes : Chart → BoundaryIndex → Axes
  | .first, .r113 => axes113_0
  | .first, .r122 => axes122_0
  | .first, .r131 => axes131_0
  | .first, .r212 => axes212_0
  | .first, .r221 => axes221_0
  | .first, .r311 => axes311_0
  | .second, .r113 => axes113_1
  | .second, .r122 => axes122_1
  | .second, .r131 => axes131_1
  | .second, .r212 => axes212_1
  | .second, .r221 => axes221_1
  | .second, .r311 => axes311_1
  | .c102, .r113 => axes113_102
  | .c102, .r122 => axes122_102
  | .c102, .r131 => axes131_102
  | .c102, .r212 => axes212_102
  | .c102, .r221 => axes221_102
  | .c102, .r311 => axes311_102
  | .c120, .r113 => axes113_120
  | .c120, .r122 => axes122_120
  | .c120, .r131 => axes131_120
  | .c120, .r212 => axes212_120
  | .c120, .r221 => axes221_120
  | .c120, .r311 => axes311_120
  | .c201, .r113 => axes113_201
  | .c201, .r122 => axes122_201
  | .c201, .r131 => axes131_201
  | .c201, .r212 => axes212_201
  | .c201, .r221 => axes221_201
  | .c201, .r311 => axes311_201
  | .c210, .r113 => axes113_210
  | .c210, .r122 => axes122_210
  | .c210, .r131 => axes131_210
  | .c210, .r212 => axes212_210
  | .c210, .r221 => axes221_210
  | .c210, .r311 => axes311_210
  | .c021, .r113 => axes113_021
  | .c021, .r122 => axes122_021
  | .c021, .r131 => axes131_021
  | .c021, .r212 => axes212_021
  | .c021, .r221 => axes221_021
  | .c021, .r311 => axes311_021

theorem support (q : Chart) (k : BoundaryIndex) :
    (axes q k).check q (number k) = true := by
  cases q <;> cases k
  · exact support113_0
  · exact support122_0
  · exact support131_0
  · exact support212_0
  · exact support221_0
  · exact support311_0
  · exact support113_1
  · exact support122_1
  · exact support131_1
  · exact support212_1
  · exact support221_1
  · exact support311_1
  · exact support113_102
  · exact support122_102
  · exact support131_102
  · exact support212_102
  · exact support221_102
  · exact support311_102
  · exact support113_120
  · exact support122_120
  · exact support131_120
  · exact support212_120
  · exact support221_120
  · exact support311_120
  · exact support113_201
  · exact support122_201
  · exact support131_201
  · exact support212_201
  · exact support221_201
  · exact support311_201
  · exact support113_210
  · exact support122_210
  · exact support131_210
  · exact support212_210
  · exact support221_210
  · exact support311_210
  · exact support113_021
  · exact support122_021
  · exact support131_021
  · exact support212_021
  · exact support221_021
  · exact support311_021

theorem contains_stages (q : Chart) (k : BoundaryIndex) :
    (axes q k).checkStages (tables q k) = true := by
  cases q <;> cases k
  · exact contains113_0
  · exact contains122_0
  · exact contains131_0
  · exact contains212_0
  · exact contains221_0
  · exact contains311_0
  · exact contains113_1
  · exact contains122_1
  · exact contains131_1
  · exact contains212_1
  · exact contains221_1
  · exact contains311_1
  · exact contains113_102
  · exact contains122_102
  · exact contains131_102
  · exact contains212_102
  · exact contains221_102
  · exact contains311_102
  · exact contains113_120
  · exact contains122_120
  · exact contains131_120
  · exact contains212_120
  · exact contains221_120
  · exact contains311_120
  · exact contains113_201
  · exact contains122_201
  · exact contains131_201
  · exact contains212_201
  · exact contains221_201
  · exact contains311_201
  · exact contains113_210
  · exact contains122_210
  · exact contains131_210
  · exact contains212_210
  · exact contains221_210
  · exact contains311_210
  · exact contains113_021
  · exact contains122_021
  · exact contains131_021
  · exact contains212_021
  · exact contains221_021
  · exact contains311_021

theorem finite_mem {j : ℕ} (lo : 26 ≤ j) (hi : j ≤ 49) (h : ¬ 5 ∣ j) :
    j ∈ stages := by
  simp only [stages, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem covered {j : ℕ} (hj : j ∈ stages) (q : Chart) (k : BoundaryIndex) (M s v w : ℝ) :
    let r := selectRecord (tables q k) j
    Covered (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k (order j M) s v w)) :=
  Axes.covered (support q k) (contains_stages q k) hj M s v w

theorem covered_finite {j : ℕ} (lo : 26 ≤ j) (hi : j ≤ 49) (h : ¬ 5 ∣ j)
    (q : Chart) (k : BoundaryIndex) (s v w : ℝ) :
    let r := selectRecord (tables q k) j
    Covered (r.xs.map (rateValue 0)) (r.ys.map (rateValue 0))
      (atomList (source q k j s v w)) := by
  simpa only [order, ite_eq_right (show j ≠ 51 by omega)] using covered (finite_mem lo hi h) q k 0 s v w

theorem covered_tail (q : Chart) (k : BoundaryIndex) (M s v w : ℝ) :
    let r := selectRecord (tables q k) 51
    Covered (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k (51+M) s v w)) :=
  covered (j:=51) (by decide) q k M s v w

#print axioms covered_finite
#print axioms covered_tail

end RefinedBMV.Phase7H.Newton.Code
