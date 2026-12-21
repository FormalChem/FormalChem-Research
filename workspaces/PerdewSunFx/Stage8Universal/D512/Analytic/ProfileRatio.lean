import Stage8Universal.D512.Analytic.ProfileScore
noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem realPoly_eq (p : PieceData) (hp : bounded p = true) {n d t : ℝ}
    (h : n = t*U*d) :
    realPoly p n d = evalPiece p t * d^5 * (denom p:ℝ)*V := by
  have hv : (0:ℝ) < V := by norm_num [V]
  have hq : (0:ℝ) < denom p := by exact_mod_cast (denom_bounds hp).1
  rw [evalPiece,h]
  field_simp
  unfold realPoly P
  ring

theorem coordinate (b : Box) (x : ℝ) :
    rA b x = (1 + pos b.r b.t x)*Q ∧ rB b x = (1 - pos b.r b.t x)*Q := by
  have hq : (0:ℝ) < Q := by norm_num [Q]
  unfold rA rB pos
  constructor <;> field_simp <;> ring

theorem formula {b : Box} {p m : PieceData}
    (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true)
    (x y : ℝ) (hw : 0 < pos b.u b.v y) :
    realNum b p m x y / (profileDen b p m : ℝ) =
      factor b y ^ extra b * RealCredit p m b x y := by
  let w := pos b.u b.v y
  let r := pos b.r b.t x
  let t := if b.inv then w⁻¹ else w
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hv : (0:ℝ) < V := by norm_num [V]
  have hd : (0:ℝ) < denom p := by exact_mod_cast (denom_bounds hp).1
  have he : (0:ℝ) < denom m := by exact_mod_cast (denom_bounds hm).1
  have hg : (0:ℝ) < b.v := by
    rw [legal,decide_eq_true_eq] at hz
    exact_mod_cast hz.2.2.2.2.1
  have hw' : 0 < w := hw
  have hW : rW b y = w*Q := by unfold w pos rW; rw [div_mul_cancel₀ _ hq.ne']
  have hf : factor b y = w*Q/b.v := by rw [← hW]; rfl
  have hz' (a : ℝ) : rU b y*(a*Q) = a/t*U*rD b y := by
    unfold t rU rD
    rw [hW]
    split <;> field_simp
  have h₁ : rA b x = (1+r)*Q := (coordinate b x).1
  have h₂ : rB b x = (1-r)*Q := (coordinate b x).2
  rw [realNum,rPart,h₁,h₂,realPoly_eq p hp (hz' (1+r)),realPoly_eq m hm (hz' (1-r)),hf]
  let a := evalPiece p ((1+r)/t)
  let c := evalPiece m ((1-r)/t)
  change B*((1+r)*Q)*((1-r)*Q)*(((1-r)*Q)^3*(a*rD b y^5*denom p*V)*denom m +
    ((1+r)*Q)^3*(c*rD b y^5*denom m*V)*denom p) *
    (if b.inv then (rW b y)^4 else 1) / (profileDen b p m : ℝ) =
    (w*Q/b.v)^extra b * (B*(if b.inv then w else 1)*
      ((1-r^2)*((1-r)^3*a+(1+r)^3*c)/(2*t^3)))
  unfold profileDen rD extra t
  rw [hW]
  split <;> push_cast <;> field_simp <;> ring

def normalized (b : Box) (p m : PieceData) (x y : ℝ) :=
  realNum b p m x y / (profileDen b p m:ℝ)

theorem surface_profile {b : Box} {p m : PieceData}
    (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true) :
    ∃ f, normalized b p m = blend 10 (order b) f := by
  obtain ⟨a,_,_,hf⟩ := decompose (numerator_form hz hp hm)
  refine ⟨fun i j => (profileDen b p m:ℝ)⁻¹ * readCoeff 10 (order b) a i j,?_⟩
  funext x y
  simp only [normalized,hf,blend,div_eq_inv_mul,value_mul]

theorem surface_score {b : Box} {p m : PieceData} {z : ℕ} {a : Table}
    (ha : Bisect.Models z a) (hz : legal b = true) (hp : bounded p = true) (hm : bounded m = true)
    (hs : passes (63*(61+extra b+1)) (score b z p m) = true) :
    ∃ g, (∀ x y, blend 62 (61+extra b) g x y =
      factor b y ^ extra b * surfaceInt a x y + normalized b p m x y - 10) ∧
      ∀ i ≤ 62, ∀ j ≤ 61+extra b, 0 ≤ g i j := by
  obtain ⟨f,he,hf⟩ := positive_score ha hz hp hm hs
  have hd : (0:ℝ) < profileDen b p m := by exact_mod_cast (den_bounds hz hp hm).1
  have hv : (0:ℝ) < b.v := by
    rw [legal,decide_eq_true_eq] at hz
    exact_mod_cast hz.2.2.2.2.1
  let d := ((profileDen b p m:ℝ)*(b.v:ℝ)^extra b)
  have hpos : 0 < d := by unfold d; positivity
  refine ⟨fun i j => d⁻¹*f i j,?_,fun i hi j hj => mul_nonneg (by positivity) (hf i hi j hj)⟩
  intro x y
  simp only [blend,value_mul]
  change d⁻¹ * blend 62 (61+extra b) f x y = _
  rw [← he,cleared,normalized,factor,div_pow]
  unfold d rW
  field_simp
  ring

end Stage8Universal.D512.Candidate
