module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5PairCheck
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Support
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Barta

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open scoped RealInnerProductSpace

inductive Li5PairProof where
  | triangle
  | gram (cubeK cubeA : ℚ)
  | angular (cert : PairCertificate)

structure Li5Leaf where
  outer : Bool
  field : BartaField
  distanceRows : List (Index → ℚ)
  dipoleRows : List (Index → ℚ)
  quadrupoleRows : List (Index → ℚ)
  support : Index → Index → Li5PairProof
  lower : Index → ℚ

def exterior (leaf : Li5Leaf) (i : Index) := leaf.outer && decide (2 ≤ i)

structure PairLine where
  z : ℚ
  u : ℚ
  v : ℚ

def pairLine (box : Li5Box) (leaf : Li5Leaf) (i j : Index) : PairLine :=
  let a := box.mid i
  let b := box.mid j
  let cap := box.hi i+box.hi j
  match leaf.support i j with
  | .triangle =>
    let slope := (a^2+b^2)/(a+b)^2
    ⟨5/cap, (if exterior leaf i then 0 else 2*a/(a+b)-slope)-(5/2)/cap^2,
      (if exterior leaf i then 0 else 2*b/(a+b)-slope)-(5/2)/cap^2⟩
  | .gram k p =>
    let q := p+1/1000000
    let u := 2*k/q*a
    let v := 2*k/q*b
    ⟨3/2*k*p^2-u*a-v*b-2*k*(1/p-1/q)*(a*(a-box.lo i)+b*(b-box.lo j)),u,v⟩
  | .angular p => ⟨p.intercept,p.left,p.right⟩

def gCoeff (leaf : Li5Leaf) (i j : Index) :=
  leaf.field.gamma i j-2*gramEntry leaf.dipoleRows i j

def checkPair (box : Li5Box) (leaf : Li5Leaf) (i j : Index) :=
  let a := box.mid i
  let b := box.mid j
  let k := gramEntry leaf.distanceRows i j
  let g := gCoeff leaf i j
  let B := gramEntry leaf.quadrupoleRows i j
  match leaf.support i j with
  | .triangle => decide (k=0 ∧ g=0 ∧ B=0 ∧ 0<box.hi i+box.hi j ∧ 0<a+b)
  | .gram v p => decide (exterior leaf i = false ∧ g=0 ∧ B=0 ∧ 0≤a ∧ 0≤b ∧
      0≤v ∧ v^3≤k ∧ 0<p ∧ p^3 ≤ 5/2+a^2+b^2 ∧ 5/2+a^2+b^2 ≤ (p+1/1000000)^3)
  | .angular p => decide (exterior leaf i = false ∧ k=0) &&
      checkPairCertificate (box.lo i) (box.hi i) (box.lo j) (box.hi j) g B p

def li5MomentParams (i : Index) : ℚ × ℚ × ℚ :=
  if i=0 then (23/20,22189/6250,2407/10000) else
  if i=1 then (2,126409/200000,5161/10000) else (0,1,0)

def totalConstant (box : Li5Box) (leaf : Li5Leaf) :=
  leaf.field.constant - (∑ i, (gramEntry leaf.dipoleRows i i+gramEntry leaf.quadrupoleRows i i))
    + (li5Pairs.map fun (i,j) => (pairLine box leaf i j).z).sum

def totalSlope (box : Li5Box) (leaf : Li5Leaf) (i : Index) : ℚ :=
  -3 + (if exterior leaf i then 15/13 else 0) +
    (li5Pairs.map fun (j,k) => if i=j then (pairLine box leaf j k).u
      else if i=k then (pairLine box leaf j k).v else 0).sum

def totalQuad (leaf : Li5Leaf) (i : Index) := -(∑ j, gramEntry leaf.distanceRows i j)/2

def checkLi5Leaf (box : Li5Box) (leaf : Li5Leaf) : Bool :=
  (li5Pairs.all fun (i,j) => checkPair box leaf i j) &&
  ((List.finRange 5).all fun i =>
    let (b,d,lam) := li5MomentParams i
    decide (0 ≤ leaf.field.c i ∧ 0 ≤ box.lo i ∧
      (4*leaf.field.c i ≤ 1 ∨ (4*leaf.field.c i-1)*box.hi i^2 ≤ 5/2)) &&
    checkCoordinate (box.lo i) (box.hi i) (totalQuad leaf i) (totalSlope box leaf i)
      b d lam (leaf.lower i)) &&
  decide (77/2 ≤ totalConstant box leaf+∑ i, leaf.lower i)

private theorem local_support (box : Li5Box) (leaf : Li5Leaf) (i j : Index)
    (r s D t : ℝ) (hr : (box.lo i:ℝ) ≤ r ∧ r ≤ box.hi i)
    (hs : (box.lo j:ℝ) ≤ s ∧ s ≤ box.hi j)
    (hD : 0 < D) (htri : D ≤ r+s) (ht : -1 ≤ t ∧ t ≤ 1) (hdist : D^2=r^2+s^2-2*r*s*t)
    (ok : checkPair box leaf i j = true) :
    (pairLine box leaf i j).z + (pairLine box leaf i j).u*r + (pairLine box leaf i j).v*s ≤
      (if exterior leaf i then (5/2)/D else (5/2+r^2+s^2)/D) +
      (gramEntry leaf.distanceRows i j:ℝ)*D^2/2 + gCoeff leaf i j*t -
      3*(gramEntry leaf.quadrupoleRows i j:ℝ)*t^2+gramEntry leaf.quadrupoleRows i j := by
  cases he : leaf.support i j with
  | triangle =>
    simp only [checkPair, he, decide_eq_true_eq] at ok
    obtain ⟨hk,hg,hB,hcap,hab⟩ := ok
    have h₀ := HeliumDianion.he4Constant_tangent r s D (box.hi i+box.hi j) hD htri
      (by exact_mod_cast hcap)
    have h₁ := HeliumDianion.he4Homogeneous_tangent r s D (box.mid i) (box.mid j) hD htri
      (by exact_mod_cast hab)
    have hc := mul_le_mul_of_nonneg_left h₀ (show (0:ℝ) ≤ 5/8 by norm_num)
    cases ho : exterior leaf i
    · simp [pairLine, he, ho, hk, hg, hB]
      convert add_le_add hc h₁ using 1 <;> ring
    · simp [pairLine, he, ho, hk, hg, hB]
      linear_combination hc
  | gram v p =>
    simp only [checkPair, he, decide_eq_true_eq] at ok
    obtain ⟨ho,hg,hB,ha,hb,hv,hk,hp,hpc,hqc⟩ := ok
    have hpcR := (Rat.cast_le (K := ℝ)).mpr hpc
    have hqcR := (Rat.cast_le (K := ℝ)).mpr hqc
    push_cast at hpcR hqcR
    have h := li5Gram_tangent r s D (box.mid i) (box.mid j) (box.lo i) (box.lo j)
      (gramEntry leaf.distanceRows i j) v p ((p:ℝ)+1/1000000) hD
      (by exact_mod_cast ha) (by exact_mod_cast hb) hr.1 hs.1
      (by dsimp [Li5Box.mid]; push_cast; linarith only [hr.1,hr.2])
      (by dsimp [Li5Box.mid]; push_cast; linarith only [hs.1,hs.2])
      (by exact_mod_cast hv) (by exact_mod_cast hk) (by exact_mod_cast hp)
      (by
        have hpos : (0:ℝ) < p := by exact_mod_cast hp
        positivity) hpcR hqcR
    simp [pairLine,he,ho,hg,hB]
    convert h using 1; ring
  | angular p =>
    simp only [checkPair,he,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ho,hk⟩,hc⟩ := ok
    have h := checkPairCertificate_sound _ _ _ _ _ _ p r s D t hr hs ht hD hdist hc
    simp only [pairLine,he,ho,Bool.false_eq_true,ite_false,hk,Rat.cast_zero,zero_mul,zero_div,add_zero]
    convert h using 1; ring

private theorem cap_sound (c lo hi : ℚ) (r : ℝ) (hr : (lo:ℝ) ≤ r ∧ r ≤ hi)
    (hc : 0 ≤ c ∧ 0 ≤ lo ∧ (4*c ≤ 1 ∨ (4*c-1)*hi^2 ≤ 5/2)) :
    0 ≤ (c:ℝ) ∧ 4*(c:ℝ)*r^2 ≤ r^2+5/2 := by
  refine ⟨Rat.cast_nonneg.mpr hc.1, ?_⟩
  by_cases h : 4*(c:ℝ) ≤ 1
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg r)]
  · have hh : (4*c-1)*hi^2 ≤ 5/2 := hc.2.2.resolve_left (by exact_mod_cast h)
    have h' := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at h'
    have hr0 := (Rat.cast_nonneg.mpr hc.2.1).trans hr.1
    have hs := (sq_le_sq₀ hr0 (hr0.trans hr.2)).mpr hr.2
    nlinarith only [h',mul_nonneg (show 0 ≤ 4*(c:ℝ)-1 by linarith) (sub_nonneg.mpr hs)]

private theorem pair_dist (x : Li5Config) (n : Index → Direction)
    (hrn : ∀ i, li5Radius x i • n i = x i) (i j : Index) :
    ‖x i-x j‖^2 = li5Radius x i^2+li5Radius x j^2-2*li5Radius x i*li5Radius x j*⟪n i,n j⟫ := by
  have he : ⟪x i,x j⟫ = li5Radius x i*(li5Radius x j*⟪n i,n j⟫) := by
    calc
      _ = ⟪li5Radius x i • n i,li5Radius x j • n j⟫ := by rw [hrn,hrn]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right]
  rw [norm_sub_sq_real,he]
  unfold li5Radius
  ring

private theorem coord_zero (r : ℝ) : li5Moment 0 1 0 r = 0 := by simp [li5Moment]

set_option maxHeartbeats 2000000 in
private theorem affine_sum (box : Li5Box) (leaf : Li5Leaf) (x : Li5Config) (n : Index → Direction)
    (hbox : box.Mem (li5Radius x)) (hm : Monotone (li5Radius x))
    (hx : Function.Injective x) (hn : ∀ i, ‖n i‖=1) (hrn : ∀ i, li5Radius x i • n i = x i)
    (pairs : ∀ p ∈ li5Pairs, checkPair box leaf p.1 p.2 = true) :
    (totalConstant box leaf:ℝ) + ∑ i,
      ((totalSlope box leaf i:ℝ)*li5Radius x i+(totalQuad leaf i:ℝ)*li5Radius x i^2 -
        li5Screen (li5Radius x i) + li5Moment (li5MomentParams i).1 (li5MomentParams i).2.1
          (li5MomentParams i).2.2 (li5Radius x i)) ≤ bartaPotential leaf.field x n := by
  have hp (i j : Index) (hij : i ≠ j) (mem : (i,j) ∈ li5Pairs) :=
    local_support box leaf i j (li5Radius x i) (li5Radius x j) ‖x i-x j‖ ⟪n i,n j⟫
      (hbox i) (hbox j) (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))) (norm_sub_le _ _)
      (abs_le.mp (by simpa [hn] using abs_real_inner_le_norm (n i) (n j)))
      (pair_dist x n hrn i j) (pairs _ mem)
  have h01 := hp 0 1 (by decide) (by decide +kernel)
  have h02 := hp 0 2 (by decide) (by decide +kernel)
  have h03 := hp 0 3 (by decide) (by decide +kernel)
  have h04 := hp 0 4 (by decide) (by decide +kernel)
  have h12 := hp 1 2 (by decide) (by decide +kernel)
  have h13 := hp 1 3 (by decide) (by decide +kernel)
  have h14 := hp 1 4 (by decide) (by decide +kernel)
  have h23 := hp 2 3 (by decide) (by decide +kernel)
  have h24 := hp 2 4 (by decide) (by decide +kernel)
  have h34 := hp 3 4 (by decide) (by decide +kernel)

  have distGram := li5Gram_distance x leaf.distanceRows
  have p1 := li5Gram_angular n hn leaf.dipoleRows false
  have p2 := li5Gram_angular n hn leaf.quadrupoleRows true
  have outer := li5_outer_bound x hm hx
  have spl (i j : Index) : li5Pair x i j = (5/2)/‖x i-x j‖ +
      (li5Radius x i^2+li5Radius x j^2)/‖x i-x j‖ := by unfold li5Pair; ring
  have triangle (i j : Index) : (5/2+li5Radius x i^2+li5Radius x j^2)/‖x i-x j‖ =
      li5Pair x i j := rfl
  simp only [triangle, gCoeff, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  simp only [li5ZeroBarta, bartaPotential, totalConstant, totalSlope, totalQuad, li5Pairs,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,
    Fin.succ_zero_eq_one] at distGram p1 p2 ⊢
  cases ho : leaf.outer <;>
    norm_num [exterior, ho, li5MomentParams, coord_zero, Fin.reduceFinMk] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 distGram p1 p2 ⊢ <;>
    linarith only [distGram,p1,p2,outer,spl 2 3,spl 2 4,spl 3 4,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34]

theorem checkLi5Leaf_sound (box : Li5Box) (leaf : Li5Leaf) (r : Index → ℝ)
    (hbox : box.Mem r) (hm : Monotone r) (ok : checkLi5Leaf box leaf = true) :
    leaf.field.Admissible r ∧ ∀ (x : Li5Config) (n : Index → Direction),
      li5Radius x = r → Function.Injective x → (∀ i, ‖n i‖ = 1) →
      (∀ i, r i • n i = x i) → 77/2 ≤ bartaPotential leaf.field x n := by
  simp only [checkLi5Leaf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨pairs,coords⟩,level⟩ := ok
  have hcoord (i : Index) := coords i (by simp)
  constructor
  · exact fun i => cap_sound _ _ _ _ (hbox i) (hcoord i).1
  intro x n hr hx hn hrn
  subst r
  have lower (i : Index) := checkCoordinate_sound _ _ _ _ _ _ _ _ _ (hbox i).1 (hbox i).2 (hcoord i).2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  have hl := (Rat.cast_le (K := ℝ)).mpr level
  push_cast at hl
  exact (hl.trans (add_le_add le_rfl hsum)).trans (affine_sum box leaf x n hbox hm hx hn hrn pairs)

end AtomicIonization.LithiumDianion
