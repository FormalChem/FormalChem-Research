module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureSound.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

set_option autoImplicit true
namespace AtomicIonization.Unconditional
open AtomicIonization LithiumDianion
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
namespace Bern
variable {w : Weights} {d e : Degree} {p q s t : ℤ} {r u : ℝ}
private theorem mul (h : Bern w d p r s) (k : Bern w e q u t) :
    Bern w (d.plus e) (p*q) (r*u) (s*t) := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  obtain ⟨κ,_,j,b,hj,hq,hu,ht⟩ := k
  refine ⟨ι × κ, inferInstance, fun a => (i a.1).plus (j a.2), fun a => c a.1*b a.2,
    ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨Nat.add_le_add (hi a.1).1 (hj a.2).1,
      Nat.add_le_add (hi a.1).2.1 (hj a.2).2.1, Nat.add_le_add (hi a.1).2.2 (hj a.2).2.2⟩
  · rw [← hp, ← hq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [show ((i a).plus (j b')).slot = (i a).slot + (j b').slot by
      simp only [Degree.plus,Degree.slot]; omega, pow_add]
    ring
  · rw [← hr, ← hu, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [wt_mul w (hi a) (hj b'), Int.cast_mul]
    ring
  · refine le_trans ?_ (mul_le_mul hs ht (by positivity) ((show 0 ≤ ∑ a, |c a| by positivity).trans hs))
    simp only [Fintype.sum_prod_type, abs_mul, Finset.sum_mul, Finset.mul_sum]
    exact le_of_eq Finset.sum_comm

private theorem square (h : Bern w d p r s) :
    Bern w (d.plus d) (isq p) (r^2) (isq s) := by rw [sq]; exact h.mul h

private theorem scale (z : ℤ) (h : Bern w d p r s) :
    Bern w d (z*p) (z*r) (z.natAbs*s) := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  refine ⟨ι,inferInstance,i,fun a => z*c a,hi,?_,?_,?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, hp]
  · simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum, hr]
  · simp only [abs_mul, ← Finset.mul_sum, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

private theorem bound (h : Bern w d p r s) (hst : s ≤ t) : Bern w d p r t := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hs⟩ := h
  exact ⟨ι,inferInstance,i,c,hi,hp,hr,hs.trans hst⟩

private theorem line (w : Weights) (d : Degree) (l h : ℤ) :
    Bern w d (l+h*(base:ℤ)^d.slot)
      ((l:ℝ)*bernsteinWeight w d ⟨0,0,0⟩+h*bernsteinWeight w d d) (|l|+|h|) := by
  refine ⟨Bool,inferInstance,fun a => if a then d else ⟨0,0,0⟩,fun a => if a then h else l,
    ?_,?_,?_,?_⟩
  · intro a; cases a <;> simp [Degree.fits]
  · simp [Degree.slot,add_comm]
  · simp [add_comm]
  · simp [add_comm]
end Bern

def unpack (k : ℕ) : Degree := ⟨k%5,k/5%5,k/25⟩

/-- The basis is homogeneous in each of three pairs of nonnegative weights.
    No strict inequalities or division by the length of a side are needed. -/
theorem bernstein_nonneg (c : ℕ → ℤ) (hc : ∀ k < 150, 0 ≤ c k)
    {a b d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ ∑ k ∈ Finset.range 150, (c k:ℝ) *
      (a^(4-k%5)*b^(k%5) * (d^(4-k/5%5)*e^(k/5%5)) * (f^(5-k/25)*g^(k/25))) := by
  refine Finset.sum_nonneg fun i hi => ?_
  have := hc i (Finset.mem_range.mp hi)
  positivity

private theorem Bern.positive {w : Weights} {p s : ℤ} {r : ℝ}
    (h : Bern w ⟨4,4,5⟩ p r s) (hw : w.good) (hs : s < (base : ℤ)/2)
    (ok : (((p+mask).toNat &&& mask) == mask) = true) : 0 ≤ r := by
  obtain ⟨ι,_,i,c,hi,hp,hr,hc⟩ := h
  let v := fun k => ∑ a, if (i a).slot = k then c a else 0
  have hslot (a : ι) : (i a).slot ∈ Finset.range 150 ∧ unpack (i a).slot = i a := by
    have ha := hi a
    generalize i a = z at *
    obtain ⟨x,y,t⟩ := z
    simp only [Degree.fits] at ha
    simp only [Finset.mem_range,Degree.slot,unpack,Degree.mk.injEq]
    omega
  have hmem (a : ι) := (hslot a).1
  have hval : ∑ k ∈ Finset.range 150, v k * (base:ℤ)^k = p := by
    simp only [v,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, hmem, ite_true] using hp
  have hbound (k : ℕ) (_ : k < 150) : |v k| < (base:ℤ)/2 := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hc hs)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
      split <;> simp)
  have cv := kronecker_nonneg v hbound (by rw [hval]; exact ok)
  have hreal : ∑ k ∈ Finset.range 150, (v k:ℝ) * bernsteinWeight w ⟨4,4,5⟩ (unpack k) = r := by
    simp only [v,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, hmem, ite_true, show ∀ a, unpack (i a).slot = i a from fun a => (hslot a).2] using hr
  obtain ⟨ha,hb,hd,he,hf,hg⟩ := hw
  rw [← hreal]
  exact bernstein_nonneg v cv ha hb hd he hf hg

private theorem xline (w : Weights) (l h : ℤ) :
    Bern w ⟨1,0,0⟩ (l+h*base) ((l:ℝ)*w.a+h*w.b) (|l|+|h|) := by
  simpa [Degree.slot,bernsteinWeight] using Bern.line w ⟨1,0,0⟩ l h
private theorem yline (w : Weights) (l h : ℤ) :
    Bern w ⟨0,1,0⟩ (l+h*((1:ℕ) <<< 1920)) ((l:ℝ)*w.c+h*w.d) (|l|+|h|) := by
  have hy : (base:ℤ)^5 = ((1:ℕ) <<< 1920) := by decide +kernel
  simpa [Degree.slot,bernsteinWeight,hy] using Bern.line w ⟨0,1,0⟩ l h
private theorem tline (w : Weights) (l h : ℤ) :
    Bern w ⟨0,0,1⟩ (l+h*((1:ℕ) <<< 9600)) ((l:ℝ)*w.e+h*w.f) (|l|+|h|) := by
  have ht : (base:ℤ)^25 = ((1:ℕ) <<< 9600) := by decide +kernel
  simpa [Degree.slot,bernsteinWeight,ht] using Bern.line w ⟨0,0,1⟩ l h

/-- Squared pair inequality after clearing the radial and angular denominators. -/
noncomputable def physical (x y r t w : ℝ) (q u v m g b : ℤ) : ℝ :=
  let n := x^2+y^2
  let D := n*w-2*x*y*t
  let A := 2*n+5*r^2
  let P := (m*r+u*x+v*y)*w^2-g*r*t*w+b*r*(3*t^2-w^2)
  (A*q*w^2)^2*w-4*D*P^2

private theorem combineForms {w : Weights} (q u v m g b : ℤ)
    {X Y R T W xx yy rr : ℤ} {x y r t f : ℝ}
    (hx : Bern w ⟨1,1,0⟩ X x xx) (hy : Bern w ⟨1,1,0⟩ Y y yy)
    (hr : Bern w ⟨1,1,0⟩ R r rr) (ht : Bern w ⟨0,0,1⟩ T t 1024)
    (hf : Bern w ⟨0,0,1⟩ W f 1024) (hq : 0 < q) :
    let n := isq X+isq Y
    let D := n*W-2*X*Y*T
    let A := 2*n+5*isq R
    let P := (m*R+u*X+v*Y)*isq W - g*R*T*W + b*R*(3*isq T-isq W)
    let F := isq (A*q*isq W)*W - 4*D*isq P
    let tt : ℤ := 1024
    let nn := isq xx+isq yy
    let boundP := (m.natAbs*rr+u.natAbs*xx+v.natAbs*yy+(g.natAbs+4*b.natAbs : Nat)*rr)*isq tt
    let bound := isq ((2*nn+5*isq rr)*q*isq tt)*tt + 4*isq (xx+yy)*tt*isq boundP
    Bern w ⟨4,4,5⟩ F (physical x y r t f q u v m g b) bound := by
  have hn := hx.square.add hy.square
  have hD := (hn.mul hf).sub (((hx.scale 2).mul hy).mul ht)
  have hA := (hn.scale 2).add (hr.square.scale 5)
  have hP := (((((hr.scale m).add (hx.scale u)).add (hy.scale v)).mul hf.square).sub
    (((hr.scale g).mul ht).mul hf)).add ((hr.scale b).mul ((ht.square.scale 3).sub hf.square))
  have hF := ((((hA.scale q).mul hf.square).square).mul hf).sub ((hD.scale 4).mul hP.square)
  simp only [Int.cast_ofNat,Int.natCast_natAbs,abs_of_pos hq,
    show |(2:ℤ)| = 2 by decide, show |(3:ℤ)| = 3 by decide,
    show |(4:ℤ)| = 4 by decide, show |(5:ℤ)| = 5 by decide] at hF
  dsimp only [physical]
  rw [mul_comm _ q, mul_comm _ (q:ℝ)]
  apply hF.bound
  simp only [isq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
  exact le_of_eq (by ring)

private theorem bary (x l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ l*a+h*b = x := by
  rcases (hl.trans hh).eq_or_lt with he|he
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have hd := sub_pos.mpr he
  refine ⟨(h-x)/(h-l),(x-l)/(h-l),div_nonneg (sub_nonneg.mpr hh) hd.le,
    div_nonneg (sub_nonneg.mpr hl) hd.le,?_,?_⟩ <;> field_simp <;> ring

/-- Closed radial intervals and a closed angular segment, including zero widths. -/
theorem checkSeg_nonneg (l h L H d q u v m g b a z : ℤ)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hd : 0 < d) (hq : 0 < q)
    (ha : -512 ≤ a) (hz : z ≤ 512) (ok : checkSeg l h L H d q u v m g b a z = true)
    (x y t : ℝ) (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (hy : (L:ℝ) ≤ d*y ∧ d*y ≤ H)
    (ht : (a:ℝ) ≤ 512*t ∧ 512*t ≤ z) :
    0 ≤ physical (d*x) (d*y) d (512*t) 512 q u v m g b := by
  obtain ⟨i,j,hi,hj,e₁,r₁⟩ := bary _ _ _ hx.1 hx.2
  obtain ⟨k,n,hk,hn,e₂,r₂⟩ := bary _ _ _ hy.1 hy.2
  obtain ⟨o,p,ho,hp,e₃,r₃⟩ := bary _ _ _ ht.1 ht.2
  let w : Weights := ⟨i,j,k,n,o,p⟩
  have hh : l ≤ h := by exact_mod_cast hx.1.trans hx.2
  have hH : L ≤ H := by exact_mod_cast hy.1.trans hy.2
  have haz : a ≤ z := by exact_mod_cast ht.1.trans ht.2
  have x₀ : Bern w ⟨1,0,0⟩ (1+base) 1 2 := by
    simpa [w,e₁] using xline w 1 1
  have y₀ : Bern w ⟨0,1,0⟩ (1+((1:ℕ) <<< 1920 : ℕ) : ℤ) 1 2 := by
    simpa [w,e₂] using yline w 1 1
  have t₀ : Bern w ⟨0,0,1⟩ (1+((1:ℕ) <<< 9600 : ℕ) : ℤ) 1 2 := by
    simpa [w,e₃] using tline w 1 1
  have ex := (xline w l h).mul y₀
  have ey := (yline w L H).mul x₀
  have er := (x₀.scale d).mul y₀
  have et := (tline w a z).bound (show |a|+|z| ≤ 1024 by
    have := abs_le.mpr (show -512 ≤ a ∧ a ≤ 512 by omega)
    have := abs_le.mpr (show -512 ≤ z ∧ z ≤ 512 by omega)
    omega)
  have ef := t₀.scale 512
  simp only [w, r₁, r₂, r₃, mul_one, Int.cast_ofNat, Int.natCast_natAbs,
    abs_of_nonneg hl, abs_of_nonneg hL, abs_of_nonneg (hl.trans hh),
    abs_of_nonneg (hL.trans hH), abs_of_pos hd, show |(512:ℤ)| = 512 by decide] at ex ey er et ef
  rw [mul_comm _ (2:ℤ)] at ex ey
  rw [show d*2*2 = 4*d by ring] at er
  have rep := combineForms q u v m g b ex ey er et ef hq
  simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact rep.positive ⟨hi,hj,hk,hn,ho,hp⟩ ok.1 ok.2

private theorem physical_imp (x y D t : ℝ) (d q u v m g b : ℤ)
    (hd : 0 < d) (hq : 0 < q) (hD : 0 < D)
    (he : D^2 = x^2+y^2-2*x*y*t)
    (h : 0 ≤ physical (d*x) (d*y) d (512*t) 512 q u v m g b) :
    (m:ℝ)/q+(u:ℝ)/q*x+(v:ℝ)/q*y ≤
      (5/2+x^2+y^2)/D+(g:ℝ)/q*t-(b:ℝ)/q*(3*t^2-1) := by
  let A := (5/2+x^2+y^2)*q
  let P := m+u*x+v*y-g*t+b*(3*t^2-1)
  have e : physical (d*x) (d*y) d (512*t) 512 q u v m g b =
      (4*(d:ℝ)^4*512^5) * (A^2-(D*P)^2) := by
    rw [mul_pow D, he]
    unfold A P physical
    ring
  rw [e] at h
  have k := sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))
  have hA : 0 ≤ A := by unfold A; positivity
  have hp := (le_abs_self (D*P)).trans ((sq_le_sq.mp k).trans (abs_le.mpr ⟨by linarith,le_rfl⟩))
  dsimp [A,P] at hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  field_simp
  linarith only [hp]

/-- Every successive segment starts at the previous right endpoint. -/
theorem cover_sound (f : ℤ → ℤ → Bool) (w a n : ℕ) (h : cover f w a n = true)
    (t : ℝ) (hl : (a:ℝ)-512 ≤ 512*t) (ht : t ≤ 1) :
    ∃ i j : ℤ, -512 ≤ i ∧ j ≤ 512 ∧ f i j = true ∧ (i:ℝ) ≤ 512*t ∧ 512*t ≤ j := by
  induction n generalizing w a with
  | zero => simp [cover] at h
  | succ n ih =>
    simp only [cover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨_,h1⟩,h2⟩,h3⟩ := h
    by_cases h4 : 512*t ≤ ((w%2048:ℕ):ℝ)-512
    · exact ⟨(a:ℤ)-512,((w%2048:ℕ):ℤ)-512,by omega,by omega,h2,by push_cast; exact hl,by push_cast; exact h4⟩
    rcases h3 with he|hs
    · rw [he] at h4
      norm_num at h4
      linarith
    · exact ih _ _ hs (le_of_not_ge h4)

/-- Only sufficiency is used. Taking an absolute value of the plane after
    squaring gives a stronger bound than the required one-sided estimate. -/
theorem covered_pair (l h L H d q u v m g b : ℤ) (code : ℕ)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hd : 0 < d) (hq : 0 < q)
    (ok : cover (checkSeg l h L H d q u v m g b) code 0 1024 = true)
    (x y D t : ℝ) (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (hy : (L:ℝ) ≤ d*y ∧ d*y ≤ H)
    (ht : -1 ≤ t ∧ t ≤ 1) (hD : 0 < D) (he : D^2 = x^2+y^2-2*x*y*t) :
    (m:ℝ)/q+(u:ℝ)/q*x+(v:ℝ)/q*y ≤
      (5/2+x^2+y^2)/D+(g:ℝ)/q*t-(b:ℝ)/q*(3*t^2-1) := by
  obtain ⟨a,z,ha,hz,hf,haz⟩ := cover_sound _ _ _ _ ok t (by push_cast; linarith [ht.1]) ht.2
  exact physical_imp x y D t d q u v m g b hd hq hD he
    (checkSeg_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ hl hL hd hq ha hz hf x y t hx hy haz)

/-! Integer radial minima. -/

private theorem radialReal (p c b a j r s x : ℝ)
    (ha : 0 ≤ a) (hr : r ≤ x) (hs : x ≤ s)
    (lo : b ≤ r ∨ 0 ≤ p*r+c ∧ 0 ≤ p*min s b+c)
    (hi : s < max b r ∨
      0 ≤ p*max b r+c+a*(max b r-b)^2-j ∧ 0 ≤ p*s+c+a*(s-b)^2-j ∧
      (((a = 0 ∨ -p < 2*a*(max b r-b)) ∨ 2*a*(s-b) < -p) ∨ p^2 ≤ 4*a*(p*b+c-j))) :
    0 ≤ p*x+c + (if x < b then 0 else a*(x-b)^2-j) := by
  split_ifs with h
  · obtain ⟨hl,hu⟩ := lo.resolve_left (not_le.mpr (hr.trans_lt h))
    rcases le_total 0 p with hp | hp
    · linarith only [hl,mul_le_mul_of_nonneg_left hr hp]
    · linarith only [hu,mul_le_mul_of_nonpos_left (le_min hs h.le) hp]
  have hv := max_le (le_of_not_gt h) hr
  obtain ⟨hl,hu,hh⟩ := hi.resolve_left (not_lt.mpr (hv.trans hs))
  have left (hp : 0 ≤ p+2*a*(max b r-b)) := mul_nonneg (sub_nonneg.mpr hv) hp
  have right (hp : p+2*a*(s-b) ≤ 0) := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hp
  rcases hh with ((h₀|h₁)|h₂)|h₃
  · rcases le_total 0 p with hp|hp
    · linarith only [hl,left (by rw [h₀]; linarith), mul_nonneg ha (sq_nonneg (x-max b r))]
    · linarith only [hu,right (by rw [h₀]; linarith), mul_nonneg ha (sq_nonneg (x-s))]
  · linarith only [hl,left (by linarith), mul_nonneg ha (sq_nonneg (x-max b r))]
  · linarith only [hu,right (by linarith), mul_nonneg ha (sq_nonneg (x-s))]
  · rcases ha.eq_or_lt with h₀|h₀
    · have hp : p = 0 := by rw [← h₀, mul_zero, zero_mul] at h₃; simpa using h₃
      rw [hp,← h₀] at hl ⊢
      linarith
    · apply nonneg_of_mul_nonneg_right _ h₀
      linarith only [h₃,sq_nonneg (p+2*a*(x-b))]

private theorem radialTest_sound (p c b a j r s : ℤ) (x : ℝ)
    (ha : 0 ≤ a) (hr : (r:ℝ) ≤ x) (hs : x ≤ s) (h : radialTest p c b a j r s = true) :
    0 ≤ p*x+c + (if x < b then 0 else a*(x-b)^2-j) := by
  simp only [radialTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,isq,←sq] at h
  have hle : r ≤ s := by exact_mod_cast hr.trans hs
  obtain ⟨lo,hi⟩ := h.resolve_left (not_lt.mpr hle)
  apply radialReal _ _ _ _ _ _ _ _ (by exact_mod_cast ha) hr hs
  · exact_mod_cast lo
  · simp only [and_assoc] at hi
    exact_mod_cast hi

def integerCell (v : ℤ × ℤ × ℤ × ℤ) : ScreenCell :=
  ⟨v.1/100,v.2.1/100,v.2.2.1/(scaleS:ℚ),v.2.2.2/(scaleS:ℚ)⟩

private theorem integerCells :
    Unconditional.screenCells.map integerCell = LithiumDianion.screenCells := by decide +kernel

private theorem integerMoments (i : I) :
    let v := Unconditional.moments i.val
    let p := li5MomentParams i
    0 ≤ v.2.1 ∧ (v.1:ℚ)/100 = p.1 ∧ (v.2.1:ℚ)/scaleS = p.2.2 ∧
      (v.2.2:ℚ)/scaleS = p.2.2 / (2*p.2.1) := by
  fin_cases i <;> decide +kernel

private theorem scale_pos : 0 < (scaleS : ℝ) := by norm_num [scaleS]
private theorem grid_pos : 0 < (loGrid : ℝ) := by norm_num [loGrid]

private theorem radialRescale (slope floor d W B A J m c : ℤ) (x : ℝ)
    (hd : 0 < d) (hW : 0 < W)
    (hh : 0 ≤ (↑((slope*scaleS-m*W)*(d*100)) : ℝ) * ((d:ℝ)*100*x) +
        ↑(-(c*W*isq (d*100))-floor*(scaleS/loGrid)*W*isq (d*100)) +
        (if (d:ℝ)*100*x < ↑(B*d) then 0 else
          (↑(A*W):ℝ)*((d:ℝ)*100*x-↑(B*d))^2-↑(J*W*isq (d*100)))) :
    (floor:ℝ)/loGrid ≤ (slope:ℝ)/W*x - ((m:ℝ)/scaleS*x+(c:ℝ)/scaleS) +
      (if x < (B:ℝ)/100 then 0 else (A:ℝ)/scaleS*(x-(B:ℝ)/100)^2-(J:ℝ)/scaleS) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hS := scale_pos
  have hG := grid_pos
  have div : (↑(scaleS/loGrid):ℝ) = (scaleS:ℝ)/loGrid := by norm_num [scaleS,loGrid]
  have cmp : (d:ℝ)*100*x < (B:ℝ)*d ↔ x < (B:ℝ)/100 := by
    rw [lt_div_iff₀ (by norm_num),mul_comm (B:ℝ),mul_assoc,mul_comm (100:ℝ),
      mul_lt_mul_iff_right₀ hd']
  simp only [isq,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,div,cmp] at hh
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (scaleS:ℝ)*W*((d:ℝ)*100)^2 by positivity)
  split_ifs at hh ⊢ <;> convert hh using 1 <;> field_simp <;> ring

theorem lower_sound (i : I) (d W l h slope floor : ℤ) (x : ℝ)
    (hd : 0 < d) (hW : 0 < W) (hl : 0 ≤ l) (hh : h ≤ 700*d)
    (hx : (l:ℝ) ≤ d*x ∧ d*x ≤ h) (ok : lower i.val d W l h slope floor = true) :
    (floor:ℝ)/loGrid ≤ (slope:ℝ)/W*x-li5Screen x +
      li5Moment (li5MomentParams i).1 (li5MomentParams i).2.1 (li5MomentParams i).2.2 x := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl' : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hh' : (h:ℝ) ≤ 700*d := by exact_mod_cast hh
  have h0 := nonneg_of_mul_nonneg_right (hl'.trans hx.1) hd'
  have h700 : x ≤ 700 := by
    apply le_of_mul_le_mul_left _ hd'
    rw [mul_comm _ (700:ℝ)]
    exact hx.2.trans hh'
  obtain ⟨C,hC,hL,hH,hS⟩ := li5_screen_cell x h0 h700
  rw [← integerCells] at hC
  obtain ⟨⟨a,z,m,c⟩,hc,rfl⟩ := List.mem_map.mp hC
  simp only [integerCell,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] at hL hH hS
  have hm := integerMoments i
  unfold lower at ok
  generalize em : Unconditional.moments i.val = v at hm ok
  obtain ⟨B,A,J⟩ := v
  obtain ⟨hA,hB,hLam,hJ⟩ := hm
  have ok' := List.all_eq_true.mp ok (a,z,m,c) hc
  have h1 : ((max (a*d) (l*100) : ℤ):ℝ) ≤ d*100*x := by
    push_cast
    rw [max_le_iff]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mp hL) hd'.le]
    · linarith only [hx.1]
  have h2 : (d:ℝ)*100*x ≤ ((min (z*d) (h*100) : ℤ):ℝ) := by
    push_cast
    rw [le_min_iff]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mp hH) hd'.le]
    · linarith only [hx.2]
  have res := radialRescale slope floor d W B A J m c x hd hW
    (radialTest_sound _ _ _ _ _ _ _ _ (mul_nonneg hA hW.le) h1 h2 ok')
  have hB' := congrArg (fun t : ℚ => (t:ℝ)) hB
  have hLam' := congrArg (fun t : ℚ => (t:ℝ)) hLam
  have hJ' := congrArg (fun t : ℚ => (t:ℝ)) hJ
  dsimp only at hB' hLam' hJ'
  push_cast at hB' hLam' hJ'
  rw [hS,li5Moment]
  rw [hB',hLam',hJ'] at res
  exact res

/-! From integer field coefficients to the real Barta potential. -/

private theorem sum5_cast (f : I → ℤ) : (sum5 f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [sum5,Fin.sum_univ_five]

def rationalRows (W : ℤ) (rows : List (I → ℤ)) : List (I → ℚ) :=
  rows.map fun r i => (r i:ℚ)/W

private theorem dot_cast (W : ℤ) (rows : List (I → ℤ)) (i j : I) :
    (gramEntry (rationalRows W rows) i j:ℝ) = (dot rows i j:ℝ)/(W*W:ℝ) := by
  induction rows with
  | nil => simp [gramEntry,rationalRows,dot]
  | cons a l ih =>
    simp only [gramEntry,rationalRows,dot,List.map_cons,List.sum_cons,Rat.cast_add,Int.cast_add,
      add_div] at ih ⊢
    rw [ih]
    push_cast
    rw [div_mul_div_comm]

namespace Tensor

def field (t : Tensor) : BartaField :=
  ⟨fun i => (t.c i:ℚ)/t.C, fun i j => (t.edges i j:ℚ)/t.W, fun i => (t.s i:ℚ)/t.W⟩

variable (t : Tensor)

private theorem K_cast (i j : I) : (t.field.K i j:ℝ) = (t.K i j:ℝ)/t.W := by
  by_cases h : i=j <;> by_cases h' : i ≤ j <;>
    simp [K,field,BartaField.K,min_def,max_def,h,h']

private theorem constant_cast (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ)) :
    (t.constant:ℝ)/(t.C*t.W*t.W:ℝ) = (t.field.constant:ℝ) -
      ((∑ i, (gramEntry (rationalRows t.W t.dip) i i:ℝ)) +
       (∑ i, (gramEntry (rationalRows t.W t.quad) i i:ℝ))) := by
  simp only [constant,Int.cast_neg,sum5_cast,Int.cast_add,Int.cast_mul,isq,
    BartaField.constant,Rat.cast_neg,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,K_cast,dot_cast,neg_div,Finset.sum_div,←Finset.sum_add_distrib]
  rw [neg_sub_left]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [field,Rat.cast_div,Rat.cast_intCast,div_pow,← Finset.sum_div]
  simp only [sq]
  field_simp
  ring

private theorem gamma_cast (i j : I) (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ)) :
    (t.g i j:ℝ)/(t.C*t.W*t.W:ℝ) =
      (t.field.gamma i j:ℝ) - 2*(gramEntry (rationalRows t.W t.dip) i j:ℝ) := by
  simp only [g, Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,sum5_cast,
    BartaField.gamma,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_neg,
    Rat.cast_ofNat,Rat.cast_sum,K_cast,dot_cast,Int.cast_add]
  simp only [field,Rat.cast_div,Rat.cast_intCast]
  rw [sub_div,sub_div]
  congr 1
  · congr 1
    · field_simp
    · rw [← mul_div_assoc',Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
  · field_simp

private theorem level (hC : 0 < (t.C:ℝ)) (hW : 0 < (t.W:ℝ))
    (h : 77*t.C*t.W*t.W*loGrid ≤ 2*t.total) :
    (77/2:ℝ) ≤ (t.field.constant:ℝ) -
      ((∑ i, (gramEntry (rationalRows t.W t.dip) i i:ℝ)) +
       (∑ i, (gramEntry (rationalRows t.W t.quad) i i:ℝ))) +
      ((pairs.map fun (i,j) => (t.m i j:ℝ)/t.W).sum) + ∑ i, (t.floor i:ℝ)/loGrid := by
  rw [← t.constant_cast hC hW,← Finset.sum_div,← sum5_cast]
  have hm : (pairs.map fun (i,j) => (t.m i j:ℝ)/t.W).sum =
      (((pairs.map fun (i,j) => t.m i j).sum : ℤ):ℝ)/t.W := by
    simp only [div_eq_mul_inv,List.sum_map_mul_right,Int.cast_list_sum,List.map_map]
    rfl
  rw [hm]
  have he : (77:ℝ)*t.C*t.W*t.W*loGrid ≤ 2*t.total := by exact_mod_cast h
  simp only [total,Int.cast_add,Int.cast_mul] at he
  have hG := grid_pos
  field_simp
  linarith only [he]

private theorem cap (c C d h : ℤ) (x : ℝ)
    (hC : 0 < (C:ℝ)) (hd : 0 < (d:ℝ)) (h0 : 0 ≤ x) (hh : d*x ≤ h)
    (hc : 0 ≤ c ∧ 8*c*isq h ≤ C*(2*isq h+5*isq d)) :
    0 ≤ ((c:ℚ)/C:ℚ) ∧ 4*((c:ℝ)/C)*x^2 ≤ x^2+5/2 := by
  have hc0 : 0 ≤ (c:ℝ) := by exact_mod_cast hc.1
  have ht : (8*(c:ℝ)-2*C)*h^2 ≤ 5*C*d^2 := by
    have h' : (8:ℝ)*c*(h*h:ℝ) ≤ C*(2*(h*h:ℝ)+5*(d*d:ℝ)) := by
      exact_mod_cast hc.2
    linarith only [h']
  refine ⟨by exact_mod_cast div_nonneg hc0 hC.le, ?_⟩
  field_simp
  by_cases h' : 0 ≤ 8*(c:ℝ)-2*C
  · have hs := (sq_le_sq₀ (mul_nonneg hd.le h0) ((mul_nonneg hd.le h0).trans hh)).mpr hh
    have H := (mul_le_mul_of_nonneg_left hs h').trans ht
    apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    linarith only [H]
  · linarith only [hC,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h') (sq_nonneg x)]

private theorem reduced (C W g b : ℤ) (hc : 0 < C) (hw : 0 < W) :
    let r : ℤ := Nat.gcd (C*W).natAbs (Nat.gcd g.natAbs b.natAbs)
    let s := C*W/r
    0 < s ∧ ∀ v : ℤ, (v = g ∨ v = b) →
      (↑(v/r):ℝ)/(↑(s*W):ℝ) = (v:ℝ)/(C*W*W:ℝ) := by
  let n := Int.gcd (C*W) (Int.gcd g b)
  let r : ℤ := n
  let s := C*W/r
  have hcw := mul_pos hc hw
  have h₁ : r ∣ C*W := Int.gcd_dvd_left _ _
  have h₂ : r ∣ g ∧ r ∣ b := Int.dvd_gcd_iff.mp
    (Nat.gcd_dvd_right (C*W).natAbs (Int.gcd g b))
  have hr : 0 < r := by
    have hn : 0 < n := Int.gcd_pos_of_ne_zero_left _ hcw.ne'
    change (0:ℤ) < n
    exact_mod_cast hn
  have he : s*r = C*W := Int.ediv_mul_cancel h₁
  have hs : 0 < s := pos_of_mul_pos_left (he.symm ▸ hcw : 0 < s*r) hr.le
  change 0 < s ∧ ∀ v : ℤ, (v = g ∨ v = b) → (↑(v/r):ℝ)/↑(s*W) = (v:ℝ)/(C*W*W:ℝ)
  refine ⟨hs,?_⟩
  intro v hv
  have hv' : r ∣ v := by rcases hv with rfl|rfl; exact h₂.1; exact h₂.2
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have h3 := Int.ediv_mul_cancel hv'
  exact_mod_cast (show v/r*(C*W*W) = v*(s*W) by
    rw [← he]
    linear_combination s*W*h3)

private theorem pair_bound (i j : I) (code : ℕ) (hd : 0 < t.d) (hw : 0 < t.W)
    (hc : 0 < t.C) (hli : 0 ≤ t.lo i) (hlj : 0 ≤ t.lo j) (ok : t.checkPair i j code = true)
    (x y D z : ℝ) (hx : (t.lo i:ℝ) ≤ t.d*x ∧ t.d*x ≤ t.hi i)
    (hy : (t.lo j:ℝ) ≤ t.d*y ∧ t.d*y ≤ t.hi j)
    (hz : -1 ≤ z ∧ z ≤ 1) (hD : 0 < D) (he : D^2 = x^2+y^2-2*x*y*z) :
    (t.m i j:ℝ)/t.W+(t.u i j:ℝ)/t.W*x+(t.v i j:ℝ)/t.W*y ≤
      (5/2+x^2+y^2)/D+((t.field.gamma i j:ℝ) -
        2*(gramEntry (rationalRows t.W t.dip) i j:ℝ))*z -
      (gramEntry (rationalRows t.W t.quad) i j:ℝ)*(3*z^2-1) := by
  let r : ℤ := Nat.gcd (t.C*t.W).natAbs (Nat.gcd (t.g i j).natAbs (t.b i j).natAbs)
  let s := t.C*t.W/r
  obtain ⟨hs,hr⟩ := reduced t.C t.W (t.g i j) (t.b i j) hc hw
  change 0 < s at hs
  have hp := covered_pair _ _ _ _ _ _ _ _ _ _ _ _ hli hlj hd (mul_pos hs hw) ok
    x y D z hx hy hz hD he
  have cancel (v : ℤ) : (↑(v*s):ℝ)/↑(s*t.W) = (v:ℝ)/t.W := by
    push_cast
    field_simp
  have hc' : 0 < (t.C:ℝ) := by exact_mod_cast hc
  have hw' : 0 < (t.W:ℝ) := by exact_mod_cast hw
  rw [cancel,cancel,cancel,hr _ (Or.inl rfl),hr _ (Or.inr rfl),t.gamma_cast i j hc' hw'] at hp
  have e : (t.b i j:ℝ)/(t.C*t.W*t.W:ℝ) = (gramEntry (rationalRows t.W t.quad) i j:ℝ) := by
    rw [dot_cast,b,Int.cast_mul]
    field_simp
  rw [e] at hp
  exact hp

private theorem slope_sum (r : I → ℝ) (hw : 0 < (t.W:ℝ)) :
    (∑ i, (t.slope i:ℝ)/t.W*r i) = (∑ i, -3*r i) +
      (pairs.map fun (j,k) => (t.u j k:ℝ)/t.W*r j+(t.v j k:ℝ)/t.W*r k).sum := by
  have go (l : List (I × I)) (h : ∀ a ∈ l, a.1 ≠ a.2) :
      (∑ i : I, (↑((l.map fun (j,k) => if i=j then t.u j k else
        if i=k then t.v j k else (0:ℤ)).sum : ℤ):ℝ)/t.W*r i) =
      (l.map fun (j,k) => (t.u j k:ℝ)/t.W*r j+(t.v j k:ℝ)/t.W*r k).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨j,k⟩ := p
      have hj : j ≠ k := h (j,k) (by simp)
      have split (i : I) : (if i=j then t.u j k else if i=k then t.v j k else 0) =
          (if i=j then t.u j k else 0) + (if i=k then t.v j k else 0) := by
        by_cases e : i=j
        · simp [e,hj]
        · simp [e]
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div,add_mul,
        Finset.sum_add_distrib,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      simp [split,add_div,add_mul,Finset.sum_add_distrib,ite_div,ite_mul]
  simp only [slope,Int.cast_add,Int.cast_neg,Int.cast_ofNat,Int.cast_mul,add_div,add_mul,
    mul_div_cancel_right₀ _ hw.ne',Finset.sum_add_distrib]
  rw [go pairs (by decide +kernel)]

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

private theorem combine_pairs (l : List (I × I))
    (m a P g U V z : I → I → ℝ)
    (h : ∀ i j, (i,j) ∈ l → m i j+a i j ≤
      P i j + (g i j-2*U i j)*z i j - V i j*(3*(z i j)^2-1)) :
    (l.map fun (i,j) => m i j).sum + (l.map fun (i,j) => a i j).sum +
    (l.map fun (i,j) => 2*U i j*z i j).sum +
    (l.map fun (i,j) => 2*V i j*((3*(z i j)^2-1)/2)).sum ≤
    (l.map fun (i,j) => P i j).sum + (l.map fun (i,j) => g i j*z i j).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    have h' := ih (fun a b hab => h a b (List.mem_cons_of_mem _ hab))
    simp only [List.map_cons,List.sum_cons]
    linarith only [h',h i j (by simp)]

private theorem moments_sum (r : I → ℝ) :
    (∑ i, li5Moment (li5MomentParams i).1 (li5MomentParams i).2.1 (li5MomentParams i).2.2 (r i)) =
      li5Moment (23/20) (22189/6250) (2407/10000) (r 0) +
      li5Moment 2 (126409/200000) (5161/10000) (r 1) := by
  have zero (x : ℝ) : li5Moment 0 1 0 x = 0 := by simp [li5Moment]
  norm_num [Fin.sum_univ_five,li5MomentParams,zero]

private theorem endpoint (z : Q) (d v : ℤ) (hd : 0 < (d:ℝ)) (e : z.n*d = v*z.d) :
    (val z:ℝ) = (v:ℝ)/d := by
  have hz : 0 < (z.d:ℝ) := by exact_mod_cast z.pos
  simp only [val,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact (div_eq_div_iff hz.ne' hd.ne').mpr (by exact_mod_cast e)

theorem check_sound (box : PureBox) (covers : List ℕ) (ok : t.check box covers = true)
    (r : I → ℝ) (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hd,hw,hc,_⟩,coords⟩,bound⟩,prs⟩ := ok
  have hd' : 0 < (t.d:ℝ) := by exact_mod_cast hd
  have hw' : 0 < (t.W:ℝ) := by exact_mod_cast hw
  have hc' : 0 < (t.C:ℝ) := by exact_mod_cast hc
  simp only [checkCoord,Bool.and_eq_true,decide_eq_true_eq] at coords
  have co (i : I) := coords i (by simp)
  have hlo (i : I) := (co i).1.1.2.1
  have loc (i : I) : (t.lo i:ℝ) ≤ t.d*r i ∧ t.d*r i ≤ t.hi i := by
    obtain ⟨a,b⟩ := (co i).1.1.1
    have hm := hr i
    simp only [toLi5Box,endpoint _ _ _ hd' a,endpoint _ _ _ hd' b,
      div_le_iff₀ hd',le_div_iff₀ hd'] at hm
    rwa [mul_comm]
  refine ⟨t.field,?_,?_⟩
  · intro i
    have h0 : 0 ≤ r i :=
      nonneg_of_mul_nonneg_right ((show 0 ≤ (t.lo i:ℝ) by exact_mod_cast hlo i).trans
        (loc i).1) hd'
    have h := cap (t.c i) t.C t.d (t.hi i) (r i) hc' hd' h0 (loc i).2 (co i).1.2
    exact ⟨Rat.cast_nonneg.mpr h.1,by simpa only [field,Rat.cast_div,Rat.cast_intCast] using h.2⟩
  intro x n he hx hn hrn
  subst r
  have ls := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    lower_sound i _ _ _ _ _ _ _ hd hw (hlo i) (co i).1.1.2.2.2.2 (loc i) (co i).2)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,t.slope_sum _ hw',moments_sum] at ls
  have lp := combine_pairs pairs
    (fun i j => (t.m i j:ℝ)/t.W)
    (fun i j => (t.u i j:ℝ)/t.W*li5Radius x i+(t.v i j:ℝ)/t.W*li5Radius x j)
    (li5Pair x) (fun i j => (t.field.gamma i j:ℝ))
    (fun i j => (gramEntry (rationalRows t.W t.dip) i j:ℝ))
    (fun i j => (gramEntry (rationalRows t.W t.quad) i j:ℝ))
    (fun i j => ⟪n i,n j⟫) (by
      intro i j hij
      have ne : i ≠ j := (show ∀ p ∈ pairs, p.1 ≠ p.2 by decide +kernel) (i,j) hij
      rw [← add_assoc]
      exact t.pair_bound i j _ hd hw hc (hlo i) (hlo j) (prs (i,j) hij) _ _ _ _
        (loc i) (loc j) (abs_le.mp (by simpa [hn] using abs_real_inner_le_norm (n i) (n j)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne ne))) (pair_dist x n hrn i j))
  have h₁ := li5Gram_angular n hn (rationalRows t.W t.dip) false
  have h₂ := li5Gram_angular n hn (rationalRows t.W t.quad) true
  have ba := t.level hc' hw' bound
  simp only [bartaPotential,li5ZeroBarta,Finset.sum_sub_distrib,
    show li5Pairs = pairs from rfl, Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ ⊢
  linarith only [ba,ls,lp,h₁,h₂]

end Tensor

theorem checkMixedLeaf_sound (box : PureBox) (leaf : MixedLeaf)
    (h : checkMixedLeaf box leaf = true) (r : I → ℝ) (hm : Monotone r)
    (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  have legacy (l : Legacy.Leaf) (ok : Legacy.checkLeaf box l = true) : FibreBound r (77/2) :=
    ⟨(Legacy.toLeaf l).field,
      checkLi5Leaf_sound _ _ r hr hm (Legacy.leaf_sound box l ok)⟩
  cases leaf with
  | tensorP12 d W w ru rv covers floors =>
    exact (decodeTensor d W w ru rv floors).check_sound box covers h r hr
  | legacyP12 l | p1Gram l | triangle l | outer l =>
    exact legacy l (Bool.and_eq_true_iff.mp h).2

theorem checkMixedTreeAt_fibre (box : PureBox) (tree : MixedTree)
    (h : checkMixedTreeAt box tree = true) (r : I → ℝ)
    (hm : Monotone r) (hr : (toLi5Box box).Mem r) : FibreBound r (77/2) := by
  induction tree generalizing box with
  | leaf w => exact checkMixedLeaf_sound box w h r hm hr
  | split i c l u il iu =>
    simp only [checkMixedTreeAt,Bool.and_eq_true] at h
    rcases li5Box_child_cover _ i (val c) r hm hr with hl|hu
    · exact il _ h.1.2 (by rwa [toLi5Box_child])
    · exact iu _ h.2 (by rwa [toLi5Box_child])

/-- Reusable at any normalized subtree root, independently of the shard layout. -/
theorem checkMixedTreeAt_sound (box : PureBox) (tree : MixedTree)
    (h : checkMixedTreeAt box tree = true) :
    ∀ r : Fin 5 → ℝ, Monotone r → (toLi5Box box).Mem r → AngularFibreBound r (77 / 2) :=
  fun r hm hr => (checkMixedTreeAt_fibre box tree h r hm hr).toAngular

end AtomicIonization.Unconditional
