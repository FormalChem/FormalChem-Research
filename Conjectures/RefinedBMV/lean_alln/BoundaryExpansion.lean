import BoundarySparse
import BoundaryProductCheck
namespace RefinedBMV.AllNCubic

open SparseTerm BoundaryTable
noncomputable section

def aVar (w : ℝ) := Real.exp ((-1/3)*w)
def uVar (e w : ℝ) := Real.exp (-e*w)

private theorem tail_eq (e w : ℝ) : Real.exp ((-1-e)*w) = aVar w ^ 3 * uVar e w := by
  unfold aVar uVar
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num; ring

private theorem center_eq (w : ℝ) : Real.exp ((-2/3)*w) = aVar w ^ 2 := by
  unfold aVar
  rw [← Real.exp_nat_mul]; congr 1; norm_num; ring

private theorem hTerms_eq (e w : ℝ) (he : 0 < e) :
    total hTerms (aVar w) (uVar e w) (gapL e w) e = 2*(boundaryH e he).val w := by
  dsimp only [hTerms,hTermsBlock0,total,List.map,List.sum_cons,List.sum_nil,atPoint,monomial,
    boundaryH,Jet.sub,Jet.const,Jet.mul,Jet.add,Jet.smul,ellJet,Jet.rate]
  rw [tail_eq,center_eq]
  ring

private theorem zTerms_eq (e w : ℝ) :
    total zTerms (aVar w) (uVar e w) (gapL e w) e = 4*uniformZ e w := by
  dsimp only [zTerms,zTermsBlock0,total,List.map,List.sum_cons,List.sum_nil,atPoint,monomial,
    uniformZ,boundaryBase,Jet.sub,Jet.const,Jet.rate]
  rw [tail_eq]
  change _ = 4*((gapL e w ^ 2/4-gapL e w*uVar e w+e*gapL e w*uVar e w+2*uVar e w^2)*_ +
    2*gapL e w*(gapL e w/2-uVar e w)*_+_)
  ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem pTerms_eq (e w : ℝ) (he : 0 < e) :
    total pTerms (aVar w) (uVar e w) (gapL e w) e = 144*uniformP e he w := by
  simp only [pTerms,total,List.map_append,List.sum_append]
  dsimp only [pTermsBlock0,pTermsBlock1,pTermsBlock2,
    total,List.map,List.sum_cons,List.sum_nil,atPoint,monomial,uniformP,boundaryH,
    Jet.sub,Jet.const,Jet.mul,Jet.add,Jet.smul,ellJet,Jet.rate]
  rw [tail_eq,center_eq]
  dsimp only [ellM,ellT]
  generalize hU : Real.exp (-e*w) = u at *
  unfold uVar
  rw [hU]
  ring

private theorem sum_buckets (xs : List SparseTerm) (a u l e : ℝ) :
    ∑ i ∈ Finset.range 16, total (bucket i xs) a u l e = total xs a u l e := by
  induction xs with
  | nil => simp [total,bucket]
  | cons x xs ih =>
    have h (i : ℕ) : total (bucket i (x::xs)) a u l e =
        (if x.pow.rate%16 = i then x.atPoint a u l e else 0) + total (bucket i xs) a u l e := by
      by_cases he : x.pow.rate%16 = i <;> simp [total,bucket,he]
    simp only [h,Finset.sum_add_distrib,ih,Finset.sum_ite_eq,Finset.mem_range,
      Nat.mod_lt _ (by decide +kernel : 0 < 16),ite_true]
    rfl

private theorem expansion_checked (i : ℕ) (hi : i < 16) :
    canonical (bucket i rawSquare) = bucket i squareTerms := by
  interval_cases i
  · exact square_bucket0
  · exact square_bucket1
  · exact square_bucket2
  · exact square_bucket3
  · exact square_bucket4
  · exact square_bucket5
  · exact square_bucket6
  · exact square_bucket7
  · exact square_bucket8
  · exact square_bucket9
  · exact square_bucket10
  · exact square_bucket11
  · exact square_bucket12
  · exact square_bucket13
  · exact square_bucket14
  · exact square_bucket15

theorem uniformBoundarySquare_expansion (e w : ℝ) (he : 0 < e) :
    total squareTerms (aVar w) (uVar e w) (gapL e w) e = 20736 * uniformBoundarySquare e he w := by
  have eq (a b l e : ℝ) : total squareTerms a b l e = total rawSquare a b l e := by
    rw [← sum_buckets squareTerms, ← sum_buckets rawSquare]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← expansion_checked i (Finset.mem_range.mp hi),total_canonical]
  rw [eq,rawSquare]
  have hadd (xs ys : List SparseTerm) (a b l e : ℝ) : total (xs++ys) a b l e =
      total xs a b l e + total ys a b l e := by simp [total]
  have hm (xs ys : List SparseTerm) (a b l e : ℝ) : total (rawProduct xs ys) a b l e =
      total xs a b l e * total ys a b l e := by
    rw [← total_canonical, ← total_product]
    rfl
  rw [hadd,total_scaled,total_scaled,hm,hm,← z_product,← h_cube,← h_product]
  simp only [total_product,hTerms_eq e w he,zTerms_eq e w,pTerms_eq e w he,uniformBoundarySquare]
  norm_num
  ring

end
end RefinedBMV.AllNCubic
