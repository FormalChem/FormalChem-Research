import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7MeshEnclosure
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Harmonics

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace LiModes
open Li7.Interval Li7.Interval.Sample
def ground (r : ℝ) := Real.sqrt 108 * r * Real.exp (-3*r)
def loss (radial : Bool) (r : ℝ) := if radial then 51/10000 + 53/25000 * (3/125 * min 180 (43/10 + 11/4*r^2) + 125/3/(1+r)^4) else 225/1000
def potential (radial : Bool) (r : ℝ) := 3/r + (2/5 - 21557/100000) - (if radial then 0 else 1/r^2)
abbrev Profile := ℝ → ℂ
def allowed (radial : Bool) (w : Profile) : Prop := ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ w 0 = 0 ∧
  (radial = true → (∫ r, (ground r : ℂ) * w r ∂LiMesh.dr) = 0)
def mode (A : ℝ → ℝ) (radial : Bool) (w : Profile) (a b : Rad) := (∫ r, ‖deriv w r‖^2 / 2 - potential radial r * ‖w r‖^2 +
    2 * (star (w r) * (a r + b r)).re - A r * (‖a r‖^2 + ‖b r‖^2) - loss radial r * ‖b r‖^2 ∂LiMesh.dr) -
  (if radial then LiMesh.Xcost b + 2 * ‖∫ r, (ground r : ℂ) * (a r + b r) ∂LiMesh.dr‖^2 else 0)
def count (r : Bool) : ℕ := if r then 152 else 54
def leftTerm (s : Stencil) (x y l t m : ℝ) : ℝ := s.ll.val*x^2 + 2*x*(s.lLam.val*l+s.lθ.val*t+s.lμ.val*m) + 2*s.lr.val*x*y
def rightTerm (s : Stencil) (y l t m : ℝ) : ℝ := s.rr.val*y^2 + 2*y*(s.rLam.val*l+s.rθ.val*t+s.rμ.val*m)
def border (s : Stencil) (l t m : ℝ) := s.a.val*l^2+2*s.b.val*l*t+2*s.c.val*l*m+s.d.val*t^2+2*s.e.val*t*m+s.f.val*m^2
def block (r : Bool) (i : ℕ) (x y l t m : ℝ) :=
  let s := stencil r i
  leftTerm s x y l t m + rightTerm s y l t m + border s l t m
attribute [local irreducible] stencil point meanBound penalty poincareDen columnEntry
theorem line_eq (r : Bool) (i : ℕ) (x y l t m : ℝ) : (line r i).eval x y l t m = rightTerm (stencil r i) x l t m +
      if i+1 < count r then leftTerm (stencil r (i+1)) x y l t m else 0 := by
  unfold line Line.eval rightTerm leftTerm count
  split_ifs <;> simp [empty] <;> ring
private theorem sweep_sum (r : Bool) (x : ℕ → ℝ) (l t m : ℝ) (i n : ℕ) (hn : i+n = count r) : sweep r l t m i n (fun j => x (i+j+1)) +
        (if i < count r then leftTerm (stencil r i) (x i) (x (i+1)) l t m else 0) =
      ∑ j ∈ Finset.range n, (leftTerm (stencil r (i+j)) (x (i+j)) (x (i+j+1)) l t m + rightTerm (stencil r (i+j)) (x (i+j+1)) l t m) := by
  induction n generalizing i with
  | zero => simp [sweep,← hn]
  | succ n ih =>
    rw [sweep,line_eq,ite_eq_left (by omega : i < count r),Finset.sum_range_succ']; simp only [← Nat.add_assoc,Nat.add_zero]
    have he := ih (i+1) (by omega)
    simp only [Nat.add_right_comm i 1] at he; linarith only [he]
theorem assembly (r : Bool) (x : ℕ → ℝ) (hx : x 0 = 0) (l t m : ℝ) : (∑ i ∈ Finset.range (count r), block r i (x i) (x (i+1)) l t m) =
      sweep r l t m 0 (count r) (fun i => x (i+1)) + ∑ i ∈ Finset.range (count r), border (stencil r i) l t m := by
  have h := sweep_sum r x l t m 0 (count r) (zero_add _)
  simp only [Nat.zero_add,hx,show ∀ s y, leftTerm s 0 y l t m = 0 by intros; simp [leftTerm],ite_self,add_zero] at h
  simp only [block,Finset.sum_add_distrib] at h ⊢; rw [h]
def slack : ℝ := 1/10^30
theorem corner_eq (l t m : ℝ) : corner.eval l t m = (∑ i ∈ Finset.range 152, border (stencil true i) l t m) +
      (m^2/2 - LiMesh.directionCost*t^2 - slack*(l^2+m^2)) := by
  simp only [corner,Corner.eval,val_sub,val_add,val_div,val_num,val_integer,costEntry,retarget,
    val_sumTo,border,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,slack]
  push_cast; ring
private theorem sweep_ext (r : Bool) (l t m : ℝ) (i n : ℕ) (hi : i+n = count r) (x y : ℕ → ℝ) (h : ∀ j < n, x j = y j) :
    sweep r l t m i n x = sweep r l t m i n y := by
  induction n generalizing i x y with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,line_eq,line_eq,h 0 (by omega),ih (i+1) (by omega) _ (fun j => y (j+1)) (fun j hj => h (j+1) (by omega))]
    by_cases hn : i+1 < count r
    · rw [h 1 (by omega)]
    rw [ite_eq_right hn,ite_eq_right hn]

theorem assembled_nonneg (r : Bool) (x : ℕ → ℝ) (hx : x 0 = 0) : ∃ l t : ℝ, (r = false → l = 0 ∧ t = 0) ∧ ∀ m : ℝ, (r = false → m = 0) →
      0 ≤ (∑ i ∈ Finset.range (count r), block r i (x i) (x (i+1)) l t m) + (m^2/2 - LiMesh.directionCost*t^2 - slack*(l^2+m^2)) := by
  cases r with
  | true =>
    let v : Nodes := fun i => x (i.val+1)
    obtain ⟨l,t,h⟩ := li_restricted_nonneg v
    refine ⟨l,t,by simp,fun m _ => ?_⟩
    rw [assembly _ _ hx,add_assoc,show count true = 152 from rfl,← corner_eq, sweep_ext true _ _ _ 0 152 rfl _ (Li7.Band.extend v) (by
        intro j hj; simp only [Li7.Band.extend,dite_eq_left hj,v])]
    exact h m
  | false =>
    let v : Higher := fun i => x (i.val+1)
    refine ⟨0,0,by simp,fun m hm => ?_⟩
    rw [hm rfl,assembly _ _ hx,show count false = 54 from rfl,sweep_ext false _ _ _ 0 54 rfl _ (Li7.High.extend v)
      (by intro j hj; simp only [Li7.High.extend,dite_eq_left hj,v])]
    simpa [border,restrictedHigh] using li_restrictedHigh_nonneg v

/-- Separate the three border parameters from the two variables eliminated
on each cell. No rounding is used in this change of coordinates. -/
structure LocalData where
  d : Sample
  τ : Sample
  k : Sample
  z : Sample
  P : Sample
  Q : Sample
  L : Sample
  M : Sample
  U : Sample
  V : Sample
  W : Sample
  G : Sample
  H : Sample
  T : Sample
def data (radial : Bool) (i : ℕ) : LocalData :=
  let l := point radial i
  let r := point radial (i+1)
  let h := r-l
  let first := i == 0
  let c := 2/5 - 21557/100000 - (if radial || first then 0 else 1/r^2)
  let τ := 2*h^2/poincareDen radial i
  let d := meanBound first l r
  let k := penalty radial l r + (if radial && i < 112 then (7/10 : Sample) else 0)
  let z := if radial then columnEntry i else 0
  let hint := ((if radial then radialHints else higherHints)[i]?).getD 0
  let m' := if first then 0 else (r/l).logRatio hint
  let m'' := if first then 0 else 1/l-1/r
  let m₁ := (r^2-l^2)/2
  let m₂ := (r^3-l^3)/3
  let w₀ := c*h+3*m'
  let w₁ := c*m₁+3*h
  let w₂ := c*m₂+3*m₁
  let v₀ := w₀+τ*(c^2*h+6*c*m'+9*m'')
  let v₁ := w₁+τ*(c^2*m₁+6*c*h+9*m')
  let v₂ := w₂+τ*(c^2*m₂+6*c*m₁+9*h)
  let g (n : ℕ) := if radial then root 108 * moment n 6 l r else 0
  let gg := if radial then 108 * moment 2 12 l r else 0
  let g₀ := g 1 + τ*(c*g 1 + 3*g 0)
  let g₁ := g 2 + τ*(c*g 2 + 3*g 1)
  let p₀ := (h + τ*w₀)/h.root
  let p₁ := (m₁ + τ*w₁)/h.root
  let e : Sample := if first then 0 else 1/h
  let M := g 1/h.root
  ⟨d,τ,k,z,(r*p₀-p₁)*e,(p₁-l*p₀)/h,-τ*M,M, e/2 - (r^2*v₀-2*r*v₁+v₂)*e^2, -e/2 - ((r+l)*v₁-r*l*v₀-v₂)*e/h, 1/(2*h) - (l^2*v₀-2*l*v₁+v₂)/h^2,
    (r*g₀-g₁)*e,(g₁-l*g₀)/h,-τ*gg⟩

namespace LocalData
def compress (a : LocalData) : Stencil :=
  let det := a.d*(a.d+2*a.τ)+(a.d+a.τ)*a.k
  let α := (2*a.d+a.k)/det
  let β := a.d*a.z/det
  let γ := (a.d+a.τ)*a.z^2/det
  ⟨a.U+α*a.P^2,a.V+α*a.P*a.Q,a.W+α*a.Q^2, a.G+α*a.P*a.L,β*a.P,α*a.P*a.M,a.H+α*a.Q*a.L,β*a.Q,α*a.Q*a.M, a.T+α*a.L^2,β*a.L,α*a.L*a.M,γ,β*a.M,α*a.M^2⟩
def base (s : LocalData) (x y l : ℝ) := s.U.val*x^2 + 2*s.V.val*x*y + s.W.val*y^2 + 2*(s.G.val*x + s.H.val*y)*l + s.T.val*l^2
def load (s : LocalData) (x y l : ℝ) := s.P.val*x + s.Q.val*y + s.L.val*l
def det (s : LocalData) := s.d.val*(s.d.val+2*s.τ.val)+(s.d.val+s.τ.val)*s.k.val
def gain (s : LocalData) (p z : ℝ) := ((2*s.d.val+s.k.val)*p^2 + 2*s.d.val*p*z + (s.d.val+s.τ.val)*z^2)/s.det
def cost (s : LocalData) (p z u v : ℝ) := 2*p*(u+v)+2*z*v-s.d.val*(u^2+v^2)-s.τ.val*(u+v)^2-s.k.val*v^2
def valid (s : LocalData) := 0 < s.d.val ∧ 0 ≤ s.τ.val ∧ 0 ≤ s.k.val
theorem expand (s : LocalData) (x y l t m : ℝ) : leftTerm s.compress x y l t m + rightTerm s.compress y l t m + border s.compress l t m =
      s.base x y l + s.gain (s.load x y l + m*s.M.val) (s.z.val*t) := by
  simp only [leftTerm,rightTerm,border,compress,base,gain,load,det,val_add,val_mul,val_div, val_num,Nat.cast_ofNat,val_pow]; ring

/-- The optimal sum is affine in the scalar multiplier. Its slope times the
ground-state moment is nonnegative, also when the moment is zero. -/
theorem optimizer (s : LocalData) (h : s.valid) (p z : ℝ) : ∃ c b : ℝ, 0 ≤ b ∧ ∀ m : ℝ, ∃ u v : ℝ,
      s.cost (p + m*s.M.val) z u v = s.gain (p + m*s.M.val) z ∧ s.M.val*(u+v) = c + m*b := by
  obtain ⟨hd,hτ,hk⟩ := h
  have hD : 0 < s.det := by unfold det; positivity
  refine ⟨s.M.val*((2*s.d.val+s.k.val)*p+s.d.val*z)/s.det, (2*s.d.val+s.k.val)*s.M.val^2/s.det,by positivity,fun m => ?_⟩
  let q := p+m*s.M.val
  obtain ⟨⟨u,v⟩,hu⟩ := (local_dual _ _ _ q z hd hτ hk).1
  change s.cost q z u v = s.gain q z at hu
  refine ⟨u,v,hu,?_⟩
  let a := s.M.val*(u+v) - s.M.val*((2*s.d.val+s.k.val)*q+s.d.val*z)/s.det
  let b := (2*s.d.val+s.k.val)*s.M.val^2/s.det
  have hb : 0 ≤ b := by unfold b; positivity
  have ha (t : ℝ) : 2*t*a ≤ t^2*b := by
    have he : s.cost (q+t*s.M.val) z u v ≤ s.gain (q+t*s.M.val) z := (local_dual _ _ _ (q+t*s.M.val) z hd hτ hk).2 ⟨(u,v),rfl⟩
    unfold a b; unfold cost gain at hu he
    linear_combination he - hu
  have h₀ := ha (a/(b+1))
  have hp : 0 < b+1 := by positivity
  field_simp at h₀
  have hz : a = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith only [h₀,sq_nonneg a,mul_nonneg hb (sq_nonneg a)]
  rw [sub_eq_zero.mp hz]; unfold q; ring

end LocalData
theorem block_eq (r : Bool) (i : ℕ) (x y l t m : ℝ) :
    let s := data r i
    block r i x y l t m = s.base x y l + s.gain (s.load x y l + m*s.M.val) (s.z.val*t) := by
  have hs : stencil r i = (data r i).compress := by unfold stencil; rfl
  unfold block; rw [hs]; exact (data r i).expand x y l t m
theorem endpoints (r : Bool) (i : ℕ) (hi : i < count r) : 0 ≤ (point r i).val ∧ (point r i).val < (point r (i+1)).val ∧
      ((i == 0) = true ↔ (point r i).val = 0) := by
  obtain ⟨hl,hr,_⟩ := cell_enclosure r i hi
  refine ⟨?_,hr,?_⟩
  · rcases hl with h|h
    · subst i; cases r <;> norm_num [point]
    exact h.le
  rw [beq_iff_eq]
  constructor
  · intro h; subst i; cases r <;> norm_num [point]
  exact fun h => hl.resolve_right (not_lt.mpr h.le)

theorem data_valid (r : Bool) (i : ℕ) (hi : i < count r) : (data r i).valid := by
  obtain ⟨hl,hr,hf⟩ := endpoints r i hi
  have hh := sub_pos.mpr hr
  have hp := hl.trans_lt hr
  have hd := (cell_enclosure r i hi).2.2
  refine ⟨?_,?_,?_⟩
  · change 0 < (meanBound (i == 0) (point r i) (point r (i+1))).val
    simp only [meanBound,val_add,val_div,val_min,val_pow,val_num,val_mul,val_root,val_sub, Nat.cast_one,Nat.cast_ofNat,apply_ite Sample.val]
    split <;> positivity
  · change 0 ≤ (2*(point r (i+1)-point r i)^2/poincareDen r i).val
    rw [val_div,val_mul,val_num,val_pow,val_sub]; positivity
  change 0 ≤ (penalty r (point r i) (point r (i+1)) + (if r && i < 112 then (7/10 : Sample) else 0)).val
  simp only [penalty,apply_ite Sample.val,val_add,val_div,val_min,val_pow,val_num,val_mul, Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  split_ifs <;> positivity
def compensated (s : LocalData) (x y l t u v : ℝ) := s.base x y l + s.cost (s.load x y l) (s.z.val*t) u v
def overlap (r : Bool) (u v : ℕ → ℝ) := ∑ i ∈ Finset.range (count r), (data r i).M.val*(u i+v i)
theorem overlap_high (u v : ℕ → ℝ) : overlap false u v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change (0 / (point false (i+1)-point false i).root : Sample).val * _ = 0; simp

/-- The tail contribution to the ground-state pairing is fixed in advance.
Solve the scalar equation for the maximizing fields, then evaluate the
quadratic penalty on those very fields. -/
theorem fixed_fields (r : Bool) (x : ℕ → ℝ) (hx : x 0 = 0) (tail : ℝ) (ht : r = false → tail = 0) :
    ∃ (l t : ℝ) (u v : ℕ → ℝ), (r = false → l = 0 ∧ t = 0) ∧ 0 ≤ (∑ i ∈ Finset.range (count r),
        compensated (data r i) (x i) (x (i+1)) l t (u i) (v i)) -
        LiMesh.directionCost*t^2 - 2*(tail+overlap r u v)^2 + 4*(tail+overlap r u v)*tail - slack*(l^2+4*(tail+overlap r u v)^2) := by
  obtain ⟨l,t,hlt,h⟩ := assembled_nonneg r x hx
  have ha (i : ℕ) (hi : i < count r) := (data r i).optimizer (data_valid r i hi) ((data r i).load (x i) (x (i+1)) l) ((data r i).z.val*t)
  choose! c b hb hopt using ha
  let S := Finset.range (count r)
  have hb' : 0 ≤ ∑ i ∈ S, b i := Finset.sum_nonneg fun i hi => hb i (Finset.mem_range.mp hi)
  let m := -2*(tail + ∑ i ∈ S, c i)/(1+2*∑ i ∈ S, b i)
  have hm : m*(1+2*∑ i ∈ S, b i) = -2*(tail+∑ i ∈ S, c i) := div_mul_cancel₀ _ (by positivity)
  choose! u v hu hv using fun i hi => hopt i hi m
  have ho : overlap r u v = (∑ i ∈ S, c i)+m*∑ i ∈ S, b i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi => hv i (Finset.mem_range.mp hi)
  have he : m = -2*(tail+overlap r u v) := by rw [ho]; linarith only [hm]
  have hm' : r = false → m = 0 := by
    intro hr; rw [he,ht hr,hr,overlap_high]; norm_num
  have hg (i : ℕ) (hi : i ∈ S) : block r i (x i) (x (i+1)) l t m = compensated (data r i) (x i) (x (i+1)) l t (u i) (v i) +
        2*m*((data r i).M.val*(u i+v i)) := by
    rw [block_eq,← hu i (Finset.mem_range.mp hi)]; unfold compensated LocalData.cost; ring
  have hn := h m hm'
  rw [Finset.sum_congr rfl hg,Finset.sum_add_distrib,← Finset.mul_sum] at hn
  refine ⟨l,t,u,v,hlt,?_⟩
  rw [he] at hn; unfold overlap at *; unfold S at *; linarith only [hn]
def supPotential (l r c : ℝ) := c + if l = 0 then 27/(r-l) else 3/l
theorem kinetic_zero (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (ho : l = 0 → r ≤ 1/6) (ha : w l = 0) (hb : w r = 0) (c : ℝ) : IntervalIntegrable (fun x => w x^2/x) volume l r ∧
    (9/(2*(r-l)^2) - supPotential l r c)*(∫ x in l..r, w x^2) ≤
      (∫ x in l..r, deriv w x^2)/2 - c*(∫ x in l..r, w x^2) - 3*(∫ x in l..r, w x^2/x) := by
  have iw := (hw.continuous.pow 2).intervalIntegrable l r (μ := volume)
  rcases hl.eq_or_lt with e|h
  · subst l
    have hc : Continuous (dslope w 0) := continuousOn_univ.mp ((continuousOn_dslope (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0)).mpr
        ⟨hw.continuous.continuousOn,hw.differentiable (by simp) _⟩)
    constructor
    · have he : (fun x => w x^2/x) = fun x => w x * dslope w 0 x := by
        funext x
        by_cases hx : x = 0
        · simp [hx,ha]
        rw [dslope_of_ne _ hx,slope_def_field,ha,sub_zero,sub_zero]; ring
      rw [he]; exact (hw.continuous.mul hc).intervalIntegrable _ _
    rw [supPotential,ite_eq_left rfl,sub_zero]; linarith only [origin_poincare w hr (ho rfl) hw ha hb]
  have hi : IntervalIntegrable (fun x => w x^2/x) volume l r := ((hw.continuous.pow 2).continuousOn.div continuousOn_id (by
      rw [uIcc_of_le hr.le]; exact fun x hx => (h.trans_le hx.1).ne')).intervalIntegrable
  have he := intervalIntegral.integral_mono_on hr.le hi (iw.const_mul (1/l)) fun x hx => by
    change w x^2 / x ≤ 1/l * w x^2; rw [one_div,inv_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) h hx.1
  rw [intervalIntegral.integral_const_mul] at he
  have hk : 9/(2*(r-l)^2)*(∫ x in l..r, w x^2) ≤ (∫ x in l..r, deriv w x^2)/2 := by
    have hh := sub_pos.mpr hr
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [li_cell_poincare w l r hr hw ha hb]
  refine ⟨hi,?_⟩
  rw [supPotential,ite_eq_right h.ne']; simp only [Pi.pow_apply] at he
  linear_combination hk + 3 * he
def reduced (w F : ℝ → ℝ) (c : ℝ) (x : ℝ) := deriv w x ^ 2 / 2 + 2 * F x * w x - (c+3/x)*w x^2
def affineCost (a b c τ : ℝ) (F : ℝ → ℝ) (x : ℝ) := b^2/2 + 2*F x*(a+b*x) - (c+3/x)*(a+b*x)^2 - τ*(F x - (c+3/x)*(a+b*x))^2

/-- The endpoint interpolant has a constant derivative. The cross term
integrates to zero; the remaining square is paid by the Dirichlet gap. -/
theorem interpolant (w F : ℝ → ℝ) (hw : ContDiff ℝ 1 w) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (ho : l = 0 → r ≤ 1/6) (a b c : ℝ) (ha : w l = a+b*l) (hb : w r = a+b*r)
    (hp : 0 < 9 - 2*(r-l)^2 * supPotential l r c)
    (hi : IntervalIntegrable (reduced w F c) volume l r)
    (hj : IntervalIntegrable (affineCost a b c (2*(r-l)^2/(9-2*(r-l)^2*supPotential l r c)) F) volume l r) :
    (∫ x in l..r, affineCost a b c (2*(r-l)^2/(9-2*(r-l)^2*supPotential l r c)) F x) ≤ ∫ x in l..r, reduced w F c x := by
  let q := 9/(2*(r-l)^2) - supPotential l r c
  let τ := 2*(r-l)^2/(9-2*(r-l)^2*supPotential l r c)
  have hh := sub_pos.mpr hr
  have ht : 0 < τ := by unfold τ; positivity
  have htq : τ*q = 1 := by unfold τ q; field_simp
  let g (x : ℝ) := w x - (a+b*x)
  have hg : ContDiff ℝ 1 g := hw.sub (by fun_prop)
  have hg₁ : g l = 0 := sub_eq_zero.mpr ha
  have hg₂ : g r = 0 := sub_eq_zero.mpr hb
  obtain ⟨ig,hg'⟩ := kinetic_zero g hg hl hr ho hg₁ hg₂ c
  have hc := hg.continuous_deriv le_rfl
  have idg := hc.intervalIntegrable l r (μ := volume)
  have he : (∫ x in l..r, deriv g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hg.differentiable (by simp) x).hasDerivAt) idg,hg₁,hg₂,sub_zero]
  have hd (x : ℝ) : deriv g x = deriv w x - b := by
    have h := ((hw.differentiable (by simp) x).hasDerivAt).sub (((hasDerivAt_id' x).const_mul b).const_add a)
    simpa only [mul_one] using! h.deriv
  have ip := (hc.pow 2).intervalIntegrable l r (μ := volume)
  have iq := (hg.continuous.pow 2).intervalIntegrable l r (μ := volume)
  have ik := (((ip.const_mul (1/2)).add (idg.const_mul b)).sub (iq.const_mul (q+c))).sub (ig.const_mul 3)
  have hm := intervalIntegral.integral_mono_on hr.le (hj.add ik) hi (fun x _ => by
    let z := F x - (c+3/x)*(a+b*x)
    have hs : 0 ≤ τ*z^2 + 2*z*g x + q*(g x)^2 := by
      apply nonneg_of_mul_nonneg_left _ ht
      linarith only [sq_nonneg (τ*z+g x),congrArg (· * g x^2) htq]
    change affineCost a b c τ F x + (1/2 * deriv g x^2 + b * deriv g x - (q+c)*g x^2 - 3*(g x^2/x)) ≤ reduced w F c x; rw [hd,affineCost,reduced]
    unfold z g at *; linear_combination hs)
  rw [intervalIntegral.integral_add hj ik, intervalIntegral.integral_sub
    (((ip.const_mul _).add (idg.const_mul _)).sub (iq.const_mul _)) (ig.const_mul _),
    intervalIntegral.integral_sub ((ip.const_mul _).add (idg.const_mul _)) (iq.const_mul _),
    intervalIntegral.integral_add (ip.const_mul _) (idg.const_mul _)] at hm
  simp only [intervalIntegral.integral_const_mul,Pi.pow_apply,he,mul_zero,add_zero,q] at hm; linarith only [hm,hg']
def IV (l r : ℝ) (f : ℝ → ℝ) (v : ℝ) := IntervalIntegrable f volume l r ∧ (∫ x in l..r, f x) = v

namespace IV
variable {l r v w : ℝ} {f g : ℝ → ℝ}
theorem add (h : IV l r f v) (k : IV l r g w) : IV l r (fun x => f x+g x) (v+w) :=
  ⟨h.1.add k.1,by rw [intervalIntegral.integral_add h.1 k.1,h.2,k.2]⟩
theorem scale (h : IV l r f v) (d : ℝ) : IV l r (fun x => d*f x) (d*v) := ⟨h.1.const_mul _,by rw [intervalIntegral.integral_const_mul,h.2]⟩
theorem congr (h : IV l r f v) (hr : l < r) (he : ∀ x ∈ Ioc l r, f x = g x) (hv : v = w) : IV l r g w := by
  have ha : f =ᵐ[volume.restrict (Ioc l r)] g := (ae_restrict_mem measurableSet_Ioc).mono he
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp h.1).congr_fun_ae ha
  rw [← hv,← h.2,intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le, integral_congr_ae ha]
theorem exp_moment (l r : Sample) (k n : ℕ) (hk : k ≤ 2) (hn : 0 < n) :
    IV l.val r.val (fun x => x^k * Real.exp (-(n:ℝ)/2*x)) (moment k n l r).val :=
  ⟨Continuous.intervalIntegrable (by fun_prop) _ _,(moment_integral k n l r hk hn).symm⟩

end IV
def moments (a b c τ D B h m₁ m₂ j k e₀ e₁ e₂ e₃ : ℝ) :=
  let q := D-c*a-3*b
  (b^2/2-c*a^2-6*a*b+2*D*a-τ*(q^2+6*a*c*b))*h + (2*D*b-2*c*a*b-3*b^2+2*τ*c*b*q)*m₁ + (-c*b^2-τ*c^2*b^2)*m₂ + (-3*a^2+6*τ*a*q)*j + (-9*τ*a^2)*k +
  (6*τ*a*B)*e₀ + (2*a*B-2*τ*B*q)*e₁ + (2*b*B+2*τ*B*c*b)*e₂ + (-τ*B^2)*e₃
theorem moment_identity (a b c τ D B s t : ℝ) {x : ℝ} (hx : 0 < x) (ha : a = 0 ∨ s = 1/x ∧ t = 1/x^2) :
    moments a b c τ D B 1 x (x^2) s t (x^0 * Real.exp (-(6:ℝ)/2*x)) (x^1 * Real.exp (-(6:ℝ)/2*x)) (x^2 * Real.exp (-(6:ℝ)/2*x))
      (x^2 * Real.exp (-(12:ℝ)/2*x)) = affineCost a b c τ (fun y => D+B*y*Real.exp (-3*y)) x := by
  rw [show -(12:ℝ)/2*x = -3*x + -3*x by ring,Real.exp_add,show -(6:ℝ)/2*x = -3*x by ring]; unfold moments affineCost
  rcases ha with rfl | ⟨rfl,rfl⟩ <;> dsimp only <;> field_simp <;> ring
def momentValue (l r : Sample) (first : Bool) (hint : ℤ) (a b c τ D B : ℝ) :=
  moments a b c τ D B (r.val-l.val) ((r.val^2-l.val^2)/2) ((r.val^3-l.val^3)/3) (if first then 0 else ((r/l).logRatio hint).val)
    (if first then 0 else (1/l-1/r).val)
    (moment 0 6 l r).val (moment 1 6 l r).val (moment 2 6 l r).val (moment 2 12 l r).val

theorem integrate_affine (l r : Sample) (first : Bool) (hint : ℤ) (hl : 0 ≤ l.val) (hr : l.val < r.val) (hf : first = true ↔ l.val = 0)
    (a b c τ D B : ℝ) (ha : first = true → a = 0) : IV l.val r.val (affineCost a b c τ (fun y => D+B*y*Real.exp (-3*y)))
      (momentValue l r first hint a b c τ D B) := by
  have h : IV l.val r.val (fun _ => 1) (r.val-l.val) := ⟨intervalIntegrable_const,by simp⟩
  have m : IV l.val r.val (fun x => x) ((r.val^2-l.val^2)/2) := ⟨continuous_id.intervalIntegrable _ _,integral_id⟩
  have n : IV l.val r.val (fun x => x^2) ((r.val^3-l.val^3)/3) := ⟨(continuous_id.pow 2).intervalIntegrable _ _,by norm_num [integral_pow]⟩
  have hs : IV l.val r.val (fun x => if first then 0 else 1/x) (if first then 0 else ((r/l).logRatio hint).val) ∧
      IV l.val r.val (fun x => if first then 0 else 1/x^2) (if first then 0 else (1/l-1/r).val) := by
    by_cases ht : first = true
    · simp [ht,IV]
    have hp := hl.lt_of_ne (Ne.symm (mt hf.mpr ht))
    have nn : ∀ x ∈ uIcc l.val r.val, x ≠ 0 := by
      rw [uIcc_of_le hr.le]; exact fun x hx => (hp.trans_le hx.1).ne'
    obtain ⟨h₁,h₂⟩ := reciprocal_moments (l := l) (r := r) hp hr hint
    simp only [ite_eq_right ht]
    exact ⟨⟨(continuousOn_const.div continuousOn_id nn).intervalIntegrable,h₁.symm⟩, ⟨(continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
        pow_ne_zero _ (nn x hx)).intervalIntegrable,h₂.symm⟩⟩
  let q := D-c*a-3*b
  have v := (h.scale (b^2/2-c*a^2-6*a*b+2*D*a-τ*(q^2+6*a*c*b))).add (m.scale (2*D*b-2*c*a*b-3*b^2+2*τ*c*b*q))
  have v := ((v.add (n.scale (-c*b^2-τ*c^2*b^2))).add (hs.1.scale (-3*a^2+6*τ*a*q))).add (hs.2.scale (-9*τ*a^2))
  have v := (v.add ((IV.exp_moment l r 0 6 (by decide) (by decide)).scale (6*τ*a*B))).add
    ((IV.exp_moment l r 1 6 (by decide) (by decide)).scale (2*a*B-2*τ*B*q))
  have v := (v.add ((IV.exp_moment l r 2 6 (by decide) (by decide)).scale
    (2*b*B+2*τ*B*c*b))).add ((IV.exp_moment l r 2 12 (by decide) (by decide)).scale (-τ*B^2))
  refine v.congr hr (fun x hx => moment_identity a b c τ D B _ _ (hl.trans_lt hx.1) ?_) rfl
  by_cases ht : first = true
  · exact Or.inl (ha ht)
  exact Or.inr ⟨ite_eq_right ht,ite_eq_right ht⟩
def edge (r : Bool) (i : ℕ) := (point r i).val
def width (r : Bool) (i : ℕ) := edge r (i+1) - edge r i
def shift (r : Bool) (i : ℕ) := 2/5 - 21557/100000 - (if r || i == 0 then 0 else 1/(edge r (i+1))^2)
def hints (r : Bool) (i : ℕ) := ((if r then radialHints else higherHints)[i]?).getD 0
def scaleG (r : Bool) : ℝ := if r then Real.sqrt 108 else 0
def intercept (l r x y : ℝ) := (r*x-l*y)/(r-l)
def slope (l r x y : ℝ) := (y-x)/(r-l)

theorem coefficients (rad : Bool) (i : ℕ) (hi : i < count rad) :
    let l := edge rad i
    let r := edge rad (i+1)
    let c := shift rad i
    0 < 9-2*(r-l)^2*supPotential l r c ∧ (data rad i).τ.val = 2*(r-l)^2/(9-2*(r-l)^2*supPotential l r c) := by
  intro l r c
  have he : (poincareDen rad i).val = 9-2*(r-l)^2*supPotential l r c := by
    have hf := (endpoints rad i hi).2.2
    simp only [poincareDen,val_add,val_sub,val_mul,val_num,val_div,val_pow,Nat.cast_ofNat,apply_ite Sample.val,
      Nat.cast_zero,Nat.cast_one,c,shift,supPotential,l,r,edge,← hf]
  refine ⟨he ▸ (cell_enclosure rad i hi).2.2,?_⟩
  change (2*(point rad (i+1)-point rad i)^2/poincareDen rad i).val = _; simp only [val_div,val_mul,val_pow,val_sub,val_num,Nat.cast_ofNat,he]; rfl
def expanded (a b c τ D B h m₁ m₂ j k e₀ e₁ e₂ e₃ : ℝ) :=
  let w₀ := c*h+3*j
  let w₁ := c*m₁+3*h
  let w₂ := c*m₂+3*m₁
  let v₀ := w₀+τ*(c^2*h+6*c*j+9*k)
  let v₁ := w₁+τ*(c^2*m₁+6*c*h+9*j)
  let v₂ := w₂+τ*(c^2*m₂+6*c*m₁+9*h)
  (b^2/2-τ*D^2)*h - (a^2*v₀+2*a*b*v₁+b^2*v₂) + 2*B*(a*(e₁+τ*(c*e₁+3*e₀))+b*(e₂+τ*(c*e₂+3*e₁))) - τ*B^2*e₃ + 2*D*(a*(h+τ*w₀)+b*(m₁+τ*w₁)-τ*B*e₁)
theorem expand_moments (a b c τ D B h m₁ m₂ j k e₀ e₁ e₂ e₃ : ℝ) : moments a b c τ D B h m₁ m₂ j k e₀ e₁ e₂ e₃ =
      expanded a b c τ D B h m₁ m₂ j k e₀ e₁ e₂ e₃ := by
  unfold moments expanded; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
theorem quadrature (rad : Bool) (i : ℕ) (hi : i < count rad) (x y L T u v : ℝ) (hx : i = 0 → x = 0) :
    let l := edge rad i
    let r := edge rad (i+1)
    let s := data rad i
    let D := (u+v)/Real.sqrt (r-l)
    compensated s x y L T u v = momentValue (point rad i) (point rad (i+1)) (i == 0) (hints rad i)
        (intercept l r x y) (slope l r x y) (shift rad i) s.τ.val D (L*scaleG rad) + 2*(s.z.val*T)*v - s.d.val*(u^2+v^2) - s.k.val*v^2 := by
  intro l r s D
  have hh : 0 < r-l := sub_pos.mpr (endpoints rad i hi).2.1
  have he : ((if i == 0 then 0 else 1/(r-l)) : ℝ)*x = x/(r-l) := by
    split
    · next h => simp [hx (beq_iff_eq.mp h)]
    ring
  have hs : (slope l r x y)^2/2*(r-l) = (if i == 0 then 0 else 1/(r-l))/2*x^2 - (if i == 0 then 0 else 1/(r-l))*x*y + 1/(2*(r-l))*y^2 := by
    unfold slope; rw [show ∀ a : ℝ, a/2*x^2 = a*x*x/2 by intros; ring,he]
    field_simp; ring
  have hd : D^2*(r-l) = (u+v)^2 := by
    unfold D; rw [div_pow,Real.sq_sqrt hh.le,div_mul_cancel₀ _ hh.ne']
  have hg : scaleG rad^2 = if rad then 108 else 0 := by
    cases rad <;> norm_num [scaleG,Real.sq_sqrt]
  rw [momentValue,expand_moments,expanded]; rw [show (point rad i).val = l from rfl,show (point rad (i+1)).val = r from rfl]
  rw [sub_mul (slope l r x y ^ 2 / 2),hs,mul_assoc _ (D^2),hd,mul_pow L,hg]
  have ha : intercept l r x y = r*((if i == 0 then 0 else 1/(r-l))*x)-l*y/(r-l) := by
    rw [he,intercept]; ring
  have hb : slope l r x y = y/(r-l)-((if i == 0 then 0 else 1/(r-l))*x) := by
    rw [he,slope]; ring
  rw [ha,hb]
  have hz (n : ℕ) : (if rad then root 108 * moment n 6 (point rad i) (point rad (i+1)) else (0:Sample)).val =
      scaleG rad * (moment n 6 (point rad i) (point rad (i+1))).val := by
    cases rad <;> simp [scaleG]
  have hgg : (if rad then 108 * moment 2 12 (point rad i) (point rad (i+1)) else (0:Sample)).val =
      (if rad then (108:ℝ) else 0) * (moment 2 12 (point rad i) (point rad (i+1))).val := by
    cases rad <;> simp
  have he0 : (if i == 0 then (0:Sample) else 1/(point rad (i+1)-point rad i)).val = (if i == 0 then 0 else 1/(r-l)) := by split <;> simp [r,l,edge]
  simp only [s,compensated,LocalData.base,LocalData.cost,LocalData.load,data,he0,hz,hgg,
    val_sub,val_add,val_mul,val_neg,val_div,val_root,val_num,val_pow,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_zero,apply_ite Sample.val,shift,hints,D,l,r,edge]
  generalize (point rad (i+1)).val - (point rad i).val = H
  apply sub_eq_zero.mp
  ring
theorem reduced_int (w F : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0)
    (hF : Continuous F) (l r c : ℝ) : IntervalIntegrable (reduced w F c) volume l r := by
  have hc : Continuous (dslope w 0) := continuousOn_univ.mp ((continuousOn_dslope (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0)).mpr
      ⟨hw.continuous.continuousOn,hw.differentiable (by simp) _⟩)
  have he : reduced w F c = fun x => deriv w x^2 / 2 + 2*F x*w x - (c*w x^2 + 3*w x * dslope w 0 x) := by
    funext x
    by_cases hx : x = 0
    · simp [reduced,hx,h0]
    rw [reduced,dslope_of_ne _ hx,slope_def_field,h0,sub_zero,sub_zero]; ring
  have hd := hw.continuous_deriv le_rfl
  have h := hw.continuous
  rw [he]; exact Continuous.intervalIntegrable (by fun_prop) _ _
def source (rad : Bool) (i : ℕ) (L u v x : ℝ) := (u+v)/Real.sqrt (width rad i) + L*scaleG rad*x*Real.exp (-3*x)
theorem cell_lower (rad : Bool) (i : ℕ) (hi : i < count rad) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (L T u v : ℝ) :
    let l := edge rad i
    let r := edge rad (i+1)
    let s := data rad i
    compensated s (w l) (w r) L T u v ≤ (∫ x in l..r, reduced w (source rad i L u v) (shift rad i) x) +
        2*(s.z.val*T)*v - s.d.val*(u^2+v^2) - s.k.val*v^2 := by
  intro l r s
  obtain ⟨hl,hr,hf⟩ := endpoints rad i hi
  have hfirst : i = 0 → w l = 0 := fun h => by
    rw [show l = 0 from hf.mp (beq_iff_eq.mpr h),h0]
  rw [quadrature rad i hi _ _ _ _ _ _ hfirst]
  refine sub_le_sub (sub_le_sub (add_le_add ?_ le_rfl) le_rfl) le_rfl
  let a := intercept l r (w l) (w r)
  let b := slope l r (w l) (w r)
  have hh : 0 < r-l := sub_pos.mpr hr
  have ha : w l = a+b*l := by unfold a b intercept slope; field_simp; ring
  have hb : w r = a+b*r := by unfold a b intercept slope; field_simp; ring
  have hj := integrate_affine _ _ _ (hints rad i) hl hr hf a b (shift rad i) s.τ.val ((u+v)/Real.sqrt (r-l)) (L*scaleG rad) (fun h => by
      rw [show l = 0 from hf.mp h,mul_zero,add_zero] at ha; exact ha.symm.trans h0)
  have ho : l = 0 → r ≤ 1/6 := by
    intro h
    have hi' := beq_iff_eq.mp (hf.mpr h)
    subst i; cases rad <;> norm_num [r,edge,point]
  have ht : s.τ.val = _ := (coefficients rad i hi).2
  rw [ht] at hj; rw [show (data rad i).τ.val = _ from ht]; rw [← hj.2]
  exact interpolant w (source rad i L u v) hw hl hr ho a b _ ha hb
    (coefficients rad i hi).1 (reduced_int _ _ hw h0 (by unfold source; fun_prop) _ _ _) hj.1
open HeSpatial
theorem screen_cont {u : H1} {φ : Wave} (h : CoreBound 3 u φ) : Continuous (liA φ) := by
  have hm := (rep_mem h.2.2.2).norm.integrable_sq
  refine continuous_of_dominated (fun x => (LiScreen.db_mass h x).aestronglyMeasurable) (fun x => ?_) (hm.const_mul 5) ?_
  · filter_upwards with q
    rw [Real.norm_of_nonneg (mul_nonneg (LiScreen.db_nonneg (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (LiScreen.db_le (norm_nonneg _)) (sq_nonneg _)
  filter_upwards with q
  exact (LiScreen.db_cont (by fun_prop) (fun _ => norm_nonneg _)).mul continuous_const
theorem screen_le {u : H1} {φ : Wave} (h : CoreBound 3 u φ) (x : Space) : liA φ x ≤ 5 := by
  have hm := (rep_mem h.2.2.2).norm.integrable_sq
  exact (integral_mono (LiScreen.db_mass h x) (hm.const_mul 5) fun _ =>
    mul_le_mul_of_nonneg_right (LiScreen.db_le (norm_nonneg _)) (sq_nonneg _)).trans_eq
      (by rw [integral_const_mul]; change 5 * waveMass φ = 5; rw [h.mass,mul_one])
def surcharge (rad : Bool) (x : ℝ) := loss rad x + (if rad then 24/10000 else 0)
def coreCharge (rad : Bool) (i : ℕ) : ℝ := if rad && i < 112 then 7/10 else 0
def scalar (rad : Bool) (A w : ℝ → ℝ) (L a b x : ℝ) := deriv w x^2 / 2 - potential rad x * w x^2 + 2*(a+b+L*scaleG rad*x*Real.exp (-3*x))*w x -
  A x*(a^2+b^2) - surcharge rad x*b^2
theorem point_bounds (rad : Bool) (i : ℕ) (hi : i < count rad) (x : ℝ) (hx : x ∈ Ioc (edge rad i) (edge rad (i+1))) :
    potential rad x ≤ shift rad i + 3/x ∧ surcharge rad x + coreCharge rad i ≤ (data rad i).k.val := by
  have hl := (endpoints rad i hi).1
  have hp : 0 < x := hl.trans_lt hx.1
  constructor
  · by_cases hm : (rad || i == 0) = true
    · rw [potential,shift,ite_eq_left hm]
      split <;> linarith only [show 0 ≤ 1/x^2 by positivity]
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at hm; rw [potential,shift,ite_eq_right hm.1,ite_eq_right (by simp [hm.1,hm.2])]
    have hs := one_div_le_one_div_of_le (by positivity : 0 < x^2) (pow_le_pow_left₀ hp.le hx.2 2)
    linarith only [hs]
  change _ ≤ (penalty rad (point rad i) (point rad (i+1)) + (if rad && i < 112 then (7/10:Sample) else 0)).val; rw [val_add]
  refine add_le_add ?_ (by simp [coreCharge,apply_ite Sample.val])
  cases rad with
  | false => simp [surcharge,loss,penalty]
  | true =>
    unfold surcharge loss; simp only [↓reduceIte]; linarith only [penalty_upper (r := point true (i+1)) (x := x) hl ⟨hx.1.le,hx.2⟩]

theorem screened_lower {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1) (rad : Bool) (i : ℕ) (hi : i < count rad) (w : ℝ → ℝ)
    (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (L T u v : ℝ)
    (hiw : IntervalIntegrable (scalar rad (fun x => liA φ (x • e)) w L (u/Real.sqrt (width rad i)) (v/Real.sqrt (width rad i)))
      volume (edge rad i) (edge rad (i+1))) :
    let l := edge rad i
    let r := edge rad (i+1)
    let s := data rad i
    compensated s (w l) (w r) L T u v ≤ (∫ x in l..r, scalar rad (fun x => liA φ (x • e)) w L (u/Real.sqrt (r-l)) (v/Real.sqrt (r-l)) x) +
        2*(s.z.val*T)*v - coreCharge rad i*v^2 := by
  intro l r s
  obtain ⟨hl,hr,hf⟩ := endpoints rad i hi
  have hh : 0 < r-l := sub_pos.mpr hr
  let A (x : ℝ) := liA φ (x • e)
  let a := u/Real.sqrt (r-l)
  let b := v/Real.sqrt (r-l)
  let F := source rad i L u v
  have hA : Continuous A := (screen_cont h).comp (continuous_id.smul continuous_const)
  have h₁ : (r-l)*a^2 = u^2 := by unfold a; rw [div_pow,Real.sq_sqrt hh.le,mul_div_cancel₀ _ hh.ne']
  have h₂ : (r-l)*b^2 = v^2 := by unfold b; rw [div_pow,Real.sq_sqrt hh.le,mul_div_cancel₀ _ hh.ne']
  have ha : (∫ x in l..r, A x)*(a^2+b^2) ≤ s.d.val*(u^2+v^2) := by
    have hi' : (∫ x in l..r, A x) ≤ (r-l)*s.d.val := screened_cell h e he _ _ hl hr _ hf
    refine (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ a^2+b^2)).trans_eq ?_
    rw [mul_comm (r-l),mul_assoc,mul_add (r-l),h₁,h₂]
  have hb := (hA.intervalIntegrable l r (μ := volume)).mul_const (a^2+b^2)
  have hc : IntervalIntegrable (fun _ => (s.k.val-coreCharge rad i)*b^2) volume l r := intervalIntegrable_const
  have hd := reduced_int w F hw h0 (by unfold F source; fun_prop) l r (shift rad i)
  have hi' : IntervalIntegrable (scalar rad A w L a b) volume l r := hiw
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hr.le hd ((hi'.add hb).add hc) (fun x hx => by
      obtain ⟨hp,hk⟩ := point_bounds rad i hi x ⟨hx.1,hx.2.le⟩
      have heq : F x = a+b+L*scaleG rad*x*Real.exp (-3*x) := by
        unfold F source a b width l r; rw [add_div]
      rw [reduced,scalar,heq]
      change _ + _ ≤ s.k.val at hk
      linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (w x)), mul_le_mul_of_nonneg_right hk (sq_nonneg b)])
  rw [show (point rad i).val = l from rfl,show (point rad (i+1)).val = r from rfl] at hm
  rw [intervalIntegral.integral_add (hi'.add hb) hc,intervalIntegral.integral_add hi' hb,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const,smul_eq_mul, mul_left_comm (r-l) _ (b^2),h₂] at hm
  refine (cell_lower rad i hi w hw h0 L T u v).trans ?_
  change (∫ x in l..r, reduced w F (shift rad i) x) + 2*(s.z.val*T)*v - s.d.val*(u^2+v^2) - s.k.val*v^2 ≤
    (∫ x in l..r, scalar rad A w L a b x) + 2*(s.z.val*T)*v - coreCharge rad i*v^2
  linarith only [ha,hm]
theorem scalar_int {A w : ℝ → ℝ} (hA : Continuous A) (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (rad : Bool) (L a b : ℝ) : IntervalIntegrable (scalar rad A w L a b) volume l r := by
  have hc : Continuous (dslope w 0) := continuousOn_univ.mp ((continuousOn_dslope (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0)).mpr
      ⟨hw.continuous.continuousOn,hw.differentiable (by simp) _⟩)
  let R := reduced w (fun x => a+b+L*scaleG rad*x*Real.exp (-3*x)) (2/5-21557/100000)
  have hi : IntervalIntegrable R volume l r := reduced_int w _ hw h0 (by fun_prop) _ _ _
  let B x := (if rad then 0 else (dslope w 0 x)^2) - A x*(a^2+b^2) - surcharge rad x*b^2
  have hb : ContinuousOn B (uIcc l r) := by
    rw [uIcc_of_le hr.le]
    have hn (x : ℝ) (hx : x ∈ Icc l r) : (1+x)^4 ≠ 0 := by
      have := hl.trans hx.1
      positivity
    unfold B surcharge loss
    cases rad <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop (disch := exact hn _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp (hi.add hb.intervalIntegrable)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have hn := (hl.trans_lt hx.1).ne'
  change R x+B x = _; unfold R B scalar reduced potential; rw [dslope_of_ne _ hn,slope_def_field,h0,sub_zero,sub_zero]
  cases rad <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
def meshCost (rad : Bool) (A w : ℝ → ℝ) (L T : ℝ) (u v : ℕ → ℝ) := ∑ i ∈ Finset.range (count rad),
    ((∫ x in edge rad i..edge rad (i+1), scalar rad A w L (u i/Real.sqrt (width rad i)) (v i/Real.sqrt (width rad i)) x) +
      2*((data rad i).z.val*T)*v i - coreCharge rad i*v i^2)

theorem mesh_duals {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1)
    (rad : Bool) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0)
    (tail : ℝ) (ht : rad = false → tail = 0) : ∃ (L T : ℝ) (u v : ℕ → ℝ), (rad = false → L = 0 ∧ T = 0) ∧
      0 ≤ meshCost rad (fun x => liA φ (x • e)) w L T u v - LiMesh.directionCost*T^2 - 2*(tail+overlap rad u v)^2 + 4*(tail+overlap rad u v)*tail -
        slack*(L^2+4*(tail+overlap rad u v)^2) := by
  have hx : w (edge rad 0) = 0 := by rw [show edge rad 0 = 0 by cases rad <;> norm_num [edge,point],h0]
  obtain ⟨L,T,u,v,hm,hc⟩ := fixed_fields rad (fun i => w (edge rad i)) hx tail ht
  refine ⟨L,T,u,v,hm,hc.trans (sub_le_sub (add_le_add (sub_le_sub (sub_le_sub (Finset.sum_le_sum ?_) le_rfl) le_rfl) le_rfl) le_rfl)⟩
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hl := endpoints rad i hi'
  exact screened_lower h e he rad i hi' w hw h0 L T (u i) (v i) (scalar_int ((screen_cont h).comp (continuous_id.smul continuous_const)) hw h0
      hl.1 hl.2.1 _ _ _ _)
def majorant (x : ℝ) := 17280 * Real.exp (-5*x)
theorem majorant_int : IntegrableOn majorant (Ioi (20:ℝ)) ∧ (∫ x in Ioi (20:ℝ), majorant x) ≤ slack := by
  refine ⟨(integrableOn_exp_mul_Ioi (by norm_num : (-5:ℝ) < 0) 20).const_mul _,?_⟩
  unfold majorant; rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-5:ℝ) < 0)]
  have ha : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : Real.exp (-5*20) ≤ ((27/10:ℝ)^100)⁻¹ := by
    rw [show (-5*20:ℝ) = -((100:ℕ)*1:ℝ) by norm_num,Real.exp_neg,Real.exp_nat_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ha 100)
  unfold slack; linarith only [he]
theorem ground_bound (rad : Bool) {x : ℝ} (hx : 20 < x) : 40*(scaleG rad*x*Real.exp (-3*x))^2 ≤ majorant x := by
  have hp : 0 < x := by linarith
  have he : x^2 ≤ 4 * Real.exp x := by
    have h := pow_le_pow_left₀ hp.le (show x ≤ 2*Real.exp (x/2) by linarith only [Real.add_one_le_exp (x/2)]) 2
    rwa [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves,show (2:ℝ)^2 = 4 by norm_num] at h
  have hs : (scaleG rad)^2 ≤ 108 := by cases rad <;> norm_num [scaleG,Real.sq_sqrt]
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hs he (sq_nonneg _) (by norm_num)) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 40)).trans_eq ?_
  rw [sq (Real.exp _),← Real.exp_add,mul_assoc 108,mul_assoc 4,← Real.exp_add, show x+(-3*x + -3*x) = -5*x by ring,majorant]; ring
theorem tail_lower {A w : ℝ → ℝ} (rad : Bool) (L J x : ℝ) (hx : 20 < x) (hA : A x ≤ 5) :
    4*J*(2/5*(scaleG rad*x*Real.exp (-3*x)*w x)) - (L^2+4*J^2)*majorant x ≤ scalar rad A w L (w x/5) (w x/5) x := by
  have hp : 0 < x := by linarith
  have hv : potential rad x ≤ 3/20+(2/5-21557/100000) := by
    have h1 : 3/x ≤ 3/20 := by gcongr
    unfold potential; split <;> linarith only [h1,show 0 ≤ 1/x^2 by positivity]
  have hs : surcharge rad x ≤ 225/1000 := by
    cases rad with
    | false => norm_num [surcharge,loss]
    | true =>
      have h1 : 125/3/(1+x)^4 ≤ 125/3 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
      simp only [surcharge,loss,↓reduceIte]; linarith only [h1,min_le_left (180:ℝ) (43/10+11/4*x^2)]
  have hg := mul_le_mul_of_nonneg_left (ground_bound rad hx) (by positivity : 0 ≤ L^2 + 4*J^2)
  let g := scaleG rad*x*Real.exp (-3*x)
  unfold scalar
  have h₁ := sq_nonneg (w x+40*L*g)
  have h₂ := sq_nonneg (w x-80*J*g)
  have h₃ := sq_nonneg (J*g)
  unfold g at h₁ h₂ h₃
  linarith only [hg,sq_nonneg (deriv w x),sq_nonneg (w x), mul_le_mul_of_nonneg_right hv (sq_nonneg (w x)),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (w x)),mul_le_mul_of_nonneg_right hA (sq_nonneg (w x)), h₁,h₂,h₃]

end LiModes
open HeSpatial

namespace LiModes
open Set Li7.Interval Li7.Interval.Sample
open LiMesh (dr)
theorem edge_zero (r : Bool) : edge r 0 = 0 := by cases r <;> norm_num [edge,point]
theorem edge_last (r : Bool) : edge r (count r) = 20 := by
  cases r
  · exact point_last.2
  exact point_last.1
theorem edge_mono (r : Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ count r) : edge r i ≤ edge r j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (endpoints r j hj).2.1.le
theorem split_integral (r : Bool) (f : ℝ → ℝ) (hi : ∀ i < count r, IntervalIntegrable f volume (edge r i) (edge r (i+1)))
    (ht : IntegrableOn f (Ioi 20)) : Integrable f dr ∧ (∫ x, f x ∂dr) = (∑ i ∈ Finset.range (count r), ∫ x in edge r i..edge r (i+1), f x) +
        ∫ x in Ioi 20, f x := by
  have h := IntervalIntegrable.trans_iterate hi
  have e := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [edge_zero,edge_last,intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
  rw [edge_zero,edge_last,intervalIntegral.integral_of_le (by norm_num)] at e
  have hu := Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 20)
  have hd : Disjoint (Ioc (0:ℝ) 20) (Ioi 20) := disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  change IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi 0, f x) = _; rw [e,← hu,integrableOn_union,setIntegral_union hd measurableSet_Ioi h ht]
  exact ⟨⟨h,ht⟩,rfl⟩
def step (r : Bool) (w : ℝ → ℝ) (u : ℕ → ℝ) (x : ℝ) := if 20 < x then w x/5 else ∑ i ∈ Finset.range (count r),
      (Ioc (edge r i) (edge r (i+1))).indicator (fun _ => u i/Real.sqrt (width r i)) x
theorem step_cell (r : Bool) (w : ℝ → ℝ) (u : ℕ → ℝ) {i : ℕ} (hi : i < count r) {x : ℝ} (hx : x ∈ Ioc (edge r i) (edge r (i+1))) :
    step r w u x = u i/Real.sqrt (width r i) := by
  have hl : x ≤ 20 := (hx.2.trans (edge_mono r hi le_rfl)).trans_eq (edge_last r)
  rw [step,ite_eq_right (not_lt.mpr hl),Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) _,indicator_of_mem hx]
  intro j hj hne
  apply indicator_of_notMem
  intro hy
  rcases hne.lt_or_gt with h|h
  · exact not_lt_of_ge (hy.2.trans (edge_mono r h hi.le)) hx.1
  exact not_lt_of_ge (hx.2.trans (edge_mono r h (Finset.mem_range.mp hj).le)) hy.1
theorem step_tail (r : Bool) (w : ℝ → ℝ) (u : ℕ → ℝ) {x : ℝ} (hx : 20 < x) : step r w u x = w x/5 := ite_eq_left hx
def toRad {a : ℝ → ℝ} (ha : MemLp a 2 dr) : Rad := (ha.ofReal (K := ℂ)).toLp (fun x => (a x : ℂ))
theorem toRad_ae {a : ℝ → ℝ} (ha : MemLp a 2 dr) : ∀ᵐ x ∂dr, toRad ha x = (a x : ℂ) := (ha.ofReal (K := ℂ)).coeFn_toLp
theorem step_mem (r : Bool) {w : ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) (u : ℕ → ℝ) : MemLp (step r w u) 2 dr := by
  have hm : Measurable (step r w u) := by
    unfold step
    refine Measurable.ite (measurableSet_Ioi (a := (20:ℝ))) (hw.measurable.div_const _) ?_
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (split_integral r _ (fun i hi => ?_) ?_).1
  · have hp : edge r i < edge r (i+1) := (endpoints r i hi).2.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le]
    exact (integrableOn_const (C := ‖u i/Real.sqrt (width r i)‖^2)
      measure_Ioc_lt_top.ne).congr_fun (fun x hx => by rw [step_cell _ _ _ hi hx]) measurableSet_Ioc
  have h : Integrable (fun x => ‖w x/5‖^2) :=
    ((hw.div_const (5:ℝ)).memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.intro hc.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])).norm.integrable_sq
  exact h.integrableOn.congr_fun (fun x hx => by rw [step_tail _ _ _ hx]) measurableSet_Ioi
def G (r : Bool) (x : ℝ) := scaleG r*x*Real.exp (-3*x)
theorem G_mem (r : Bool) : MemLp (G r) 2 dr := by
  have hc : Continuous (G r) := by unfold G; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (split_integral r _ (fun _ _ => (hc.norm.pow 2).intervalIntegrable _ _) ?_).1
  refine (majorant_int.1.div_const 40).mono_nonneg (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [Pi.pow_apply,Real.norm_eq_abs,sq_abs,le_div_iff₀ (by norm_num : (0:ℝ) < 40),mul_comm]; exact ground_bound r hx
theorem G_cell (r : Bool) (i : ℕ) : (∫ x in edge r i..edge r (i+1), G r x) / Real.sqrt (width r i) = (data r i).M.val := by
  change _ = ((if r then root 108 * moment 1 6 (point r i) (point r (i+1)) else 0) / (point r (i+1)-point r i).root).val
  rw [val_div,val_root,val_sub]
  congr 1
  cases r with
  | false => simp [G,scaleG]
  | true =>
    rw [ite_eq_left rfl,val_mul,val_root,moment_integral 1 6 _ _ (by decide) (by decide), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    norm_num [G,scaleG]; ring
def total (r : Bool) (w : ℝ → ℝ) := ∫ x in Ioi (20:ℝ), 2/5*(G r x*w x)

theorem total_eq {r : Bool} {w : ℝ → ℝ} {u v : ℕ → ℝ} (ha : MemLp (step r w u) 2 dr) (hb : MemLp (step r w v) 2 dr) :
    (∫ x, G r x*(step r w u x+step r w v x) ∂dr) = total r w + overlap r u v := by
  let f x := G r x*(step r w u x+step r w v x)
  have hi : Integrable f dr := (G_mem r).integrable_mul (ha.add hb)
  have hm (i : ℕ) (h : i < count r) : IV (edge r i) (edge r (i+1)) f ((data r i).M.val*(u i+v i)) := by
    have hc : Continuous (G r) := by unfold G; fun_prop
    have hg : IV (edge r i) (edge r (i+1)) (G r) (∫ x in edge r i..edge r (i+1), G r x) := ⟨hc.intervalIntegrable _ _,rfl⟩
    refine (hg.scale ((u i+v i)/Real.sqrt (width r i))).congr (endpoints r i h).2.1 ?_ ?_
    · intro x hx
      unfold f; rw [step_cell r w u h hx,step_cell r w v h hx,add_div,mul_comm]
    rw [← G_cell]; ring
  have ht : IntegrableOn f (Ioi 20) := hi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 20)) le_rfl)
  rw [(split_integral r f (fun i h => (hm i h).1) ht).2,add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i h => (hm i (Finset.mem_range.mp h)).2)
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    unfold f; rw [step_tail _ _ _ hx,step_tail _ _ _ hx]; ring
open LiMesh (Cell hat cell cutCore core K Xcost directionCost residualColumn)
def column (T : ℝ) (v : ℕ → ℝ) (i : ℕ) (r : Bool) := 2*((data r i).z.val*T)*v i - coreCharge r i*(v i)^2
theorem column_sum (T : ℝ) (v : ℕ → ℝ) : (∑ i ∈ Finset.range (count true), column T v i true) =
      2*T*(∑ i : Cell, v i*residualColumn i) - 7/10*∑ i : Cell, (v i)^2 := by
  have he : Finset.range 112 ⊆ Finset.range (count true) := Finset.range_mono (by decide)
  rw [← Finset.sum_subset he (f := fun i => column T v i true) (by
    intro i _ hi
    have hn := mt Finset.mem_range.mpr hi
    change 2*((columnEntry i).val*T)*v i - coreCharge true i*v i^2 = 0
    simp [columnEntry,coreCharge,hn])]
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2*((columnEntry i).val*T)*v i - coreCharge true i*v i^2 = _
  simp only [columnEntry,dite_eq_left i.isLt,retarget,coreCharge,decide_eq_true i.isLt, Bool.and_self,↓reduceIte]; ring
theorem cut_step {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step true w v) 2 dr) : cutCore (toRad hv) = ∑ i : Cell, (v i:ℂ) • hat i := by
  let z : Rad := ∑ i : Cell, (v i:ℂ) • hat i
  have hz : cutCore z = z := by simp only [z,map_sum,map_smul,LiMesh.cut_hat]
  have hm : LiMesh.stepFunction z := by
    rw [LiMesh.stepFunction,hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have he (i : Cell) : ∀ᵐ x ∂dr, x ∈ cell i → z x = (step true w v x:ℂ) := by
    rw [← ae_restrict_iff' (show MeasurableSet (cell i) from measurableSet_Ioc)]
    filter_upwards [LiMesh.step_value hm i,LiMesh.local_mem i] with x hx hy
    have hl : edge true i = LiMesh.left i := point_core i.isLt.le
    have hr : edge true (i.val+1) = LiMesh.right i := point_core i.isLt
    have hs : x ∈ Ioc (edge true i) (edge true (i.val+1)) := by rw [hl,hr];exact hy
    have hi : i.val < count true := i.isLt.trans_le (by decide)
    have h₁ : ⟪hat i,z⟫_ℂ = (v i:ℂ) := by simp only [z,inner_sum,inner_smul_right,LiMesh.hat_orthonormal]; simp
    rw [hx,LiMesh.value,h₁,step_cell true w v hi hs,width,hl,hr,LiMesh.width, Complex.ofReal_div,div_eq_mul_inv]
  change cutCore (toRad hv) = z; rw [← hz]
  apply Lp.ext
  filter_upwards [LiMesh.restrict_ae (toRad hv),LiMesh.restrict_ae z, toRad_ae hv,ae_all_iff.mpr he] with x hx hy hv' he'
  refine hx.trans (Eq.trans ?_ hy.symm)
  by_cases hc : x ∈ core
  · rw [indicator_of_mem hc,indicator_of_mem hc,hv']
    rw [← LiMesh.cells_union] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact (he' i hi).symm
  rw [indicator_of_notMem hc,indicator_of_notMem hc]

theorem exchange_step {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step true w v) 2 dr) (T : ℝ) :
    Xcost (toRad hv) + (∑ i ∈ Finset.range (count true), column T v i true) - directionCost*T^2 ≤ 24/10000 * ∫ x, step true w v x^2 ∂dr := by
  let b := toRad hv
  have hb : LiMesh.stepFunction b := by
    rw [LiMesh.stepFunction,cut_step hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have hn : ‖cutCore b‖^2 = ∑ i : Cell, v i^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),cut_step hv]
    have he (i : Cell) : ⟪hat i,∑ j : Cell, (v j:ℂ) • hat j⟫_ℂ = (v i:ℂ) := by simp only [inner_sum,inner_smul_right,LiMesh.hat_orthonormal]; simp
    rw [sum_inner]
    simp only [inner_smul_left,he,Complex.conj_ofReal,show ∀ z : ℂ, RCLike.re z = z.re from
      fun _ => rfl,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re,sq]
  let y := (7/10 : ℂ) • LiMesh.direction - K LiMesh.direction
  have hy : cutCore y = y := by simp only [y,map_sub,map_smul,LiMesh.cut_direction,LiMesh.K_cut]
  have hc : (⟪b,y⟫_ℂ).re = ∑ i : Cell, v i * residualColumn i := by
    rw [← hy,← LiMesh.cut_pair,cut_step hv,sum_inner]
    simp only [y,inner_smul_left,LiMesh.column_inner,Complex.conj_ofReal,Complex.re_sum, Complex.re_ofReal_mul,Complex.ofReal_re]
  have he : ‖b‖^2 = ∫ x, step true w v x^2 ∂dr := by
    rw [← LiMesh.rad_norm]
    exact integral_congr_ae ((toRad_ae hv).mono fun x hx => by
      change ‖toRad hv x‖^2 = _; rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs])
  have hx := li_exchange_enclosure b hb T
  rw [hn,hc,he] at hx; rw [column_sum]; unfold b at hx; linarith only [hx]
def actual (r : Bool) (A w a b : ℝ → ℝ) (x : ℝ) := deriv w x^2/2 - potential r x*w x^2 + 2*w x*(a x+b x) - A x*(a x^2+b x^2) - loss r x*b x^2
def withSource (r : Bool) (A w a b : ℝ → ℝ) (L x : ℝ) := scalar r A w L (a x) (b x) x

theorem cost_split (r : Bool) {w A : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (hc : HasCompactSupport w) (hA : Continuous A)
    (u v : ℕ → ℝ) (L T : ℝ) :
    let F := withSource r A w (step r w u) (step r w v) L
    Integrable F dr ∧ (∫ x, F x ∂dr) + (∑ i ∈ Finset.range (count r), column T v i r) = meshCost r A w L T u v + ∫ x in Ioi 20, F x := by
  intro F
  have hm (i : ℕ) (hi : i < count r) : IV (edge r i) (edge r (i+1)) F (∫ x in edge r i..edge r (i+1), scalar r A w L
        (u i/Real.sqrt (width r i)) (v i/Real.sqrt (width r i)) x) := by
    obtain ⟨hl,hr,_⟩ := endpoints r i hi
    refine IV.congr ⟨scalar_int hA hw h0 hl hr r L (u i/Real.sqrt (width r i)) (v i/Real.sqrt (width r i)),rfl⟩ hr ?_ rfl
    intro x hx; simp only [F,withSource,step_cell r w u hi hx,step_cell r w v hi hx]
  have ht : IntegrableOn F (Ioi 20) := by
    obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
    have hd := hw.continuous_deriv le_rfl
    have hf := hw.continuous
    have he : ContinuousOn (fun x => scalar r A w L (w x/5) (w x/5) x) (Icc 20 (max R 20)) := by
      have hn (x : ℝ) (hx : x ∈ Icc 20 (max R 20)) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      unfold scalar potential surcharge loss
      cases r <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop (disch := intros x hx; have := hn x hx; positivity)
    refine IntegrableOn.of_inter_support measurableSet_Ioi (((he.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (g := F) (fun x hx => ?_) measurableSet_Ioc |>.mono_set ?_)
    · simp only [F,withSource,step_tail _ _ _ hx.1]
    intro x hx
    refine ⟨hx.1,le_max_of_le_left (hR ?_)⟩
    by_contra h
    exact hx.2 (by simp [F,withSource,step_tail _ _ _ hx.1,scalar, image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h])
  obtain ⟨hi,he⟩ := split_integral r F (fun i h => (hm i h).1) ht
  refine ⟨hi,?_⟩
  rw [he,Finset.sum_congr rfl (fun i h => (hm i (Finset.mem_range.mp h)).2)]
  simp only [column,meshCost,Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring
theorem integrated_tail (r : Bool) {w A : ℝ → ℝ} (hw : MemLp w 2 dr) (ha : ∀ x, A x ≤ 5) (u v : ℕ → ℝ) (L J : ℝ)
    (hi : Integrable (withSource r A w (step r w u) (step r w v) L) dr) : 4*J*total r w - slack*(L^2+4*J^2) ≤
      ∫ x in Ioi 20, withSource r A w (step r w u) (step r w v) L x := by
  have hle : volume.restrict (Ioi (20:ℝ)) ≤ dr := Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 20)) le_rfl
  have ht := (((G_mem r).integrable_mul hw).mono_measure hle).const_mul (2/5)
  have he := majorant_int.1.const_mul (L^2+4*J^2)
  have hm := integral_mono_ae (((ht.const_mul (4*J))).sub he) (hi.mono_measure hle) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.sub_apply,withSource,step_tail _ _ _ hx]; exact tail_lower r L J x hx (ha x))
  rw [integral_sub' (ht.const_mul _) he,integral_const_mul (4*J),integral_const_mul (L^2+4*J^2)] at hm; simp only [Pi.mul_apply] at hm; unfold total
  linarith only [hm,mul_le_mul_of_nonneg_left majorant_int.2 (by positivity : 0 ≤ L^2+4*J^2)]
def penaltyX (r : Bool) {b : ℝ → ℝ} (hb : MemLp b 2 dr) : ℝ := if r then Xcost (toRad hb) else 0
theorem exchange_all (r : Bool) {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step r w v) 2 dr) (T : ℝ) :
    penaltyX r hv + (∑ i ∈ Finset.range (count r), column T v i r) -
    directionCost*T^2 ≤ (if r then 24/10000 else 0) * ∫ x, step r w v x^2 ∂dr := by
  cases r with
  | true => exact exchange_step hv T
  | false =>
    have he (i : ℕ) : column T v i false = 0 := by
      change 2*((0:Sample).val*T)*v i - coreCharge false i*v i^2 = 0
      simp [coreCharge]
    simp only [penaltyX,Bool.false_eq_true,↓reduceIte,he,Finset.sum_const_zero, add_zero,zero_mul,sub_nonpos]
    exact mul_nonneg (le_trans (by norm_num) LiMesh.cost_bounds.1.le) (sq_nonneg _)

theorem real_mode {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1)
    (r : Bool) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (h0 : w 0 = 0) (hg : (∫ x, G r x*w x ∂dr) = 0) : ∃ (a b : ℝ → ℝ) (_ : MemLp a 2 dr) (hb : MemLp b 2 dr),
      Integrable (actual r (fun x => liA φ (x • e)) w a b) dr ∧ 0 ≤ (∫ x, actual r (fun x => liA φ (x • e)) w a b x ∂dr) -
        penaltyX r hb - 2*(∫ x, G r x*(a x+b x) ∂dr)^2 := by
  let A (x : ℝ) := liA φ (x • e)
  have hA : Continuous A := (screen_cont h).comp (continuous_id.smul continuous_const)
  have hmem := hw.continuous.memLp_of_hasCompactSupport (μ := dr) (p := 2) hc
  obtain ⟨L,T,u,v,_,hm⟩ := mesh_duals h e he r w hw h0 (total r w) (by rintro rfl; simp [total,G,scaleG])
  let a := step r w u
  let b := step r w v
  have ha : MemLp a 2 dr := step_mem _ hw.continuous hc _
  have hb : MemLp b 2 dr := step_mem _ hw.continuous hc _
  let J := total r w + overlap r u v
  have hj : (∫ x, G r x*(a x+b x) ∂dr) = J := total_eq ha hb
  obtain ⟨hi,hs⟩ := cost_split r hw h0 hc hA u v L T
  have ht := integrated_tail r hmem (fun _ => screen_le h _) u v L J hi
  have hx := exchange_all r hb T
  let d : ℝ := if r then 24/10000 else 0
  have hgw : Integrable (fun x => 2*L*(G r x*w x)) dr := ((G_mem r).integrable_mul hmem).const_mul (2*L)
  have ib : Integrable (fun x => b x^2) dr := hb.integrable_sq
  have hf : actual r A w a b = fun x => withSource r A w a b L x - 2*L*(G r x*w x) + d*b x^2 := by
    funext x; unfold actual withSource scalar G surcharge d; ring
  have hi' : Integrable (actual r A w a b) dr := by
    rw [hf]; exact (hi.sub hgw).add (ib.const_mul d)
  refine ⟨a,b,ha,hb,hi',?_⟩
  change 0 ≤ (∫ x, actual r A w a b x ∂dr) - penaltyX r hb - 2*(∫ x, G r x*(a x+b x) ∂dr)^2
  have hz : Integrable (withSource r A w a b L) dr := hi
  have hz' : Integrable (fun x => withSource r A w a b L x - 2*L*(G r x*w x)) dr := hi.sub hgw
  rw [hj,hf,integral_add hz' (ib.const_mul d),integral_sub hz hgw, integral_const_mul,integral_const_mul,hg,mul_zero,sub_zero]; unfold J at hj ht ⊢
  unfold a b d at ⊢; unfold A at hs ⊢; linarith only [ht,hx,hs,hm]
def combine {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : Rad := toRad ha + Complex.I • toRad hb
theorem combine_ae {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : ∀ᵐ x ∂dr, combine ha hb x = (a x:ℂ) + Complex.I * (b x:ℂ) := by
  filter_upwards [Lp.coeFn_add (toRad ha) (Complex.I • toRad hb),Lp.coeFn_smul Complex.I (toRad hb), toRad_ae ha,toRad_ae hb] with x h₁ h₂ h₃ h₄
  exact h₁.trans (by simp only [Pi.add_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₄])
theorem exchange_combine {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : Xcost (combine ha hb) = Xcost (toRad ha) + Xcost (toRad hb) := by
  change (∫ z, LiMesh.integrand (combine ha hb) z ∂LiMesh.twoRad) = (∫ z, LiMesh.integrand (toRad ha) z ∂LiMesh.twoRad) +
    ∫ z, LiMesh.integrand (toRad hb) z ∂LiMesh.twoRad
  rw [← integral_add (LiMesh.integrand_int _) (LiMesh.integrand_int _)]
  apply integral_congr_ae
  have he := ((combine_ae ha hb).and (toRad_ae ha)).and (toRad_ae hb)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he, Measure.quasiMeasurePreserving_snd.ae he] with z h₁ h₂
  simp [LiMesh.integrand,LiMesh.pairing,h₁.1.1,h₁.1.2,h₁.2,h₂.1.1,h₂.1.2,h₂.2, Complex.mul_re,Complex.mul_im,mul_add]
theorem G_pair (r : Bool) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) (hc : MemLp c 2 dr) (hd : MemLp d 2 dr) :
    ‖∫ x, (G r x : ℂ)*(combine ha hb x + combine hc hd x) ∂dr‖^2 = (∫ x, G r x*(a x+c x) ∂dr)^2 + (∫ x, G r x*(b x+d x) ∂dr)^2 := by
  have h : Integrable (fun x => (G r x : ℂ)*(combine ha hb x + combine hc hd x)) dr :=
    (G_mem r).ofReal.integrable_mul ((Lp.memLp (combine ha hb)).add (Lp.memLp (combine hc hd)))
  rw [Complex.sq_norm,Complex.normSq_apply,← RCLike.re_eq_complex_re,← RCLike.im_eq_complex_im, ← integral_re h,← integral_im h,← sq,← sq]
  refine congrArg₂ (· + ·) (congrArg (· ^ 2) (integral_congr_ae ?_)) (congrArg (· ^ 2) (integral_congr_ae ?_)) <;>
    filter_upwards [combine_ae ha hb,combine_ae hc hd] with x hx hy <;>
    simp [hx,hy,Complex.mul_re,Complex.mul_im]
theorem G_parts (r : Bool) (w : RadialTestComplex) (hg : r = true → (∫ x, (ground x : ℂ) * w.val x ∂dr) = 0) :
    (∫ x, G r x*(radialRe w).val x ∂dr) = 0 ∧ (∫ x, G r x*(radialIm w).val x ∂dr) = 0 := by
  have ht : (∫ x, (G r x : ℂ) * w.val x ∂dr) = 0 := by
    cases r
    · simp [G,scaleG]
    exact hg rfl
  have h : Integrable (fun x => (G r x : ℂ) * w.val x) dr :=
    (G_mem r).ofReal.integrable_mul (w.property.1.continuous.memLp_of_hasCompactSupport (p := 2) w.property.2.1)
  have hr := integral_re h
  have hi := integral_im h
  rw [ht] at hr hi
  simpa [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im,Complex.mul_re,Complex.mul_im, radialRe,radialIm,radialPart] using And.intro hr hi

theorem combine_integral (r : Bool) (A : ℝ → ℝ) (w : RadialTestComplex) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr)
    (hc : MemLp c 2 dr) (hd : MemLp d 2 dr)
    (hi : Integrable (actual r A (radialRe w).val a c) dr)
    (hj : Integrable (actual r A (radialIm w).val b d) dr) :
    let U := combine ha hb
    let V := combine hc hd
    (∫ x, ‖deriv w.val x‖^2 / 2 - potential r x * ‖w.val x‖^2 + 2 * (star (w.val x) * (U x + V x)).re - A x * (‖U x‖^2 + ‖V x‖^2) -
      loss r x * ‖V x‖^2 ∂dr) = (∫ x, actual r A (radialRe w).val a c x ∂dr) + ∫ x, actual r A (radialIm w).val b d x ∂dr := by
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [combine_ae ha hb,combine_ae hc hd] with x hx hy
  have hD (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p w).val x = p (deriv w.val x) :=
    (p.hasFDerivAt.comp_hasDerivAt x ((w.property.1.differentiable (by simp) x).hasDerivAt)).deriv
  simp only [hx,hy,actual,radialRe,radialIm,hD,Complex.sq_norm,Complex.normSq_apply]
  simp [radialPart,Complex.mul_re,Complex.mul_im]; ring
theorem combine_penalty (r : Bool) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) (hc : MemLp c 2 dr) (hd : MemLp d 2 dr) :
    (if r then Xcost (combine hc hd) + 2 * ‖∫ x, (ground x:ℂ)*(combine ha hb x + combine hc hd x) ∂dr‖^2 else 0) = penaltyX r hc + penaltyX r hd +
      2*((∫ x, G r x*(a x+c x) ∂dr)^2 + (∫ x, G r x*(b x+d x) ∂dr)^2) := by
  cases r with
  | false => simp [penaltyX,G,scaleG]
  | true =>
    simp only [penaltyX,↓reduceIte,exchange_combine,← G_pair true ha hb hc hd]; rfl

end LiModes

open LiModes in
theorem li_mode_duals {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1) (r : Bool) (w : Profile) (hw : allowed r w) :
    ∃ a b : Rad, 0 ≤ mode (fun x => liA φ (x • e)) r w a b := by
  let W : RadialTestComplex := ⟨w,hw.1,hw.2.1,hw.2.2.1⟩
  obtain ⟨hr,hi⟩ := G_parts r W hw.2.2.2
  have solve (p : RadialTestReal) := real_mode h e he r p.val (p.property.1.of_le (by simp)) p.property.2.1 p.property.2.2
  obtain ⟨a,c,ha,hc,h₁,h₂⟩ := solve (radialRe W) hr
  obtain ⟨b,d,hb,hd,h₃,h₄⟩ := solve (radialIm W) hi
  refine ⟨combine ha hb,combine hc hd,?_⟩
  change 0 ≤ mode _ r W.val _ _; unfold mode; rw [combine_integral r _ W ha hb hc hd h₁ h₃,combine_penalty r ha hb hc hd]; linarith only [h₂,h₄]
end

end W4Ionization.Unconditional
