import Stage7CClosure.Sign80Collocation
import Stage7CClosure.Sign80Panel

noncomputable section
namespace Stage7C.Sign80.Lobatto
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev target := complexScaledSmoothResidual certificate spec.alpha
def major (z : S6Box) :=
  s6PanelM certificate spec.alpha z.tb z.ud z.uc rMin false

theorem radial_bound {s : S6Band} {z : S6Box} (hb : s ∈ spec.bands)
    (hz : z ∈ s.boxes) (t : ℝ) (ht : t ∈ Set.Icc (z.ta:ℝ) z.tb) :
    AnalyticBound (target t) z.uc z.ud (s6DctRu false rMin z.uc) (major z) := by
  obtain ⟨ha,hab,hb',hc,hcd⟩ := corners hb hz
  rcases lt_or_eq_of_le ht.2 with h|rfl'
  · have he := complexScaledSmoothResidual_holomorphic_envelope certificate false
      (by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le : (0:ℝ) ≤ spec.alpha)
      (ha.trans_le ht.1) h hb' hc hcd (by norm_num [rMin] : 0 < rMin)
      (by intro i; change 2 * rateE i * (7/4000)^2 ≤ 1; linarith only [(rateE_range i).2])
      (by intro i; change rateY i * (7/4000) ≤ 1; linarith only [y_max i])
    have e : physNode t z.tb 16 = t := by
      norm_num [physNode,affineMap,lobattoNode,lobattoAngle,show 16*Real.pi/16 = Real.pi by ring]
      ring
    have h0 := he.2 16
    rw [e] at h0
    exact h0
  · have e : physNode z.ta z.tb 0 = t := by
      rw [rfl']
      norm_num [physNode,affineMap,lobattoNode,lobattoAngle]
      ring
    have h0 := (envelope hb hz).2 0
    rw [e] at h0
    exact h0

def expense (z : S6Box) (m n : ℕ) (M : ℝ) :=
  let x := cost m z.ta z.tb (s6DctRt z.ta) M
  let y := cost n z.uc z.ud (s6DctRu false rMin z.uc) M
  min (x + 4*y) (y + 4*x)

theorem expense_mono {z : S6Box} {M M' : ℝ} (m n : ℕ)
    (ha : 0 < (z.ta:ℝ)) (ht : (z.ta:ℝ) < z.tb) (hu : (z.uc:ℝ) < z.ud) (hh : M ≤ M') :
    expense z m n M ≤ expense z m n M' := by
  have hr := s6DctRu_pos (c := (z.uc:ℝ)) (by norm_num [rMin] : 0 < rMin) false
  have hr' : 0 < s6DctRt z.ta := div_pos ha two_pos
  have mono (a b r : ℝ) (h : a < b) (g : 0 < r) (k : ℕ) : cost k a b r M ≤ cost k a b r M' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
      (pow_nonneg (div_nonneg (sub_nonneg.mpr h.le) (by positivity)) _)
  have hx := mono _ _ _ ht hr' m
  have hy := mono _ _ _ hu hr n
  exact min_le_min (add_le_add hx (mul_le_mul_of_nonneg_left hy (by norm_num)))
    (add_le_add hy (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem charge_le {a b m : ℕ} {p : Tile} (ha : 0 < (scale a:ℝ))
    (ht : (scale a:ℝ) < scale b) (hu : (radius p.data.lo:ℝ) < radius p.data.cell.hi)
    (h : charge a b m p = true) :
    let z := p.data.box a b
    expense z m p.n (major z) + 16*Packed.real80 p.tolerance ≤ -upper p := by
  have hm := Phase.Mass.upper_le (c := p.data.lo) (d := p.data.cell.hi) (ha.trans ht)
  unfold charge at h
  have hc := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true (show _ from h))
  intro z
  refine (add_le_add (expense_mono (z := z) m p.n ha ht hu hm) (le_refl _)).trans ?_
  simp only [expense,cost,k,factor,upper,z,Phase.Data.box,box,s6DctRt,s6DctRu,rMin,
    Bool.false_eq_true,ite_false,scale,radius,Rat.cast_min,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_sub,Rat.cast_max,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    Packed.real80,unit80,Nat.cast_pow,Nat.cast_ofNat,neg_div,neg_neg] at hc ⊢
  exact hc

theorem interpolate {s : S6Band} {z : S6Box} {m n : ℕ} {w : Sample} {e U : ℝ}
    {v : ℕ → ℕ → ℝ} (hb : s ∈ spec.bands) (hz : z ∈ s.boxes)
    (gm : Good m) (gn : Good n) (hm : 7 ≤ m) (hn : 1 ≤ n) (he : 0 ≤ e)
    (hupp : ∀ i j, v i j ≤ U) (hc : expense z m n (major z) + 16*e ≤ -U)
    (hv : ∀ i j, let t := coord z.ta z.tb m i; let u := coord z.uc z.ud n j
      |target t u - (w.hat t u + surface m n v z.ta z.tb z.uc z.ud t u)| ≤ e)
    (hp : ∀ t u : ℝ, (z.ta:ℝ) < t → t ≤ z.tb → (z.uc:ℝ) < u → u ≤ z.ud →
        w.hat t u ≤ profile u + t^6 * profile (t*u)) : LeafNonpos z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,hab,_,hc₀,hcd⟩ := corners hb hz
  have ht0 := ha.trans ht
  have hu0 := hc₀.trans_lt hu
  have hr : 0 < s6DctRt z.ta := div_pos ha two_pos
  have hr' : 0 < s6DctRu false rMin z.uc := s6DctRu_pos (by norm_num [rMin]) false
  have hα : (0:ℝ) ≤ spec.alpha := by exact_mod_cast (compactInteriorOK_alpha_pos compact_ok).le
  have hM : 0 ≤ major z :=
    s6EnvM_nonneg (s6EnvOfSpec_base_nonneg certificate (ha.trans hab).le)
      (s6EnvOfSpec_slope_nonneg certificate hα (ha.trans hab).le)
      (add_nonneg (hc₀.trans hcd.le) hr'.le)
  let G := fun x y => w.hat x y + surface m n v z.ta z.tb z.uc z.ud x y
  have hT : ∀ y ∈ Set.Icc (z.uc:ℝ) z.ud, AnalyticBound (fun x => target x y) z.ta z.tb
      (s6DctRt z.ta) (major z) := (envelope hb hz).1
  have hR := radial_bound hb hz
  have hP : ∀ y, Degree m (fun x => G x y) := time_degree v w hm n _ _ _ _
  have hQ : ∀ x, Degree n (G x) := radius_degree v w hn m _ _ _ _
  have h1 := tensor_error (F := target) (G := G) gm gn hab hcd hr hr' hM he hT hR hP hQ hv
    (t := t) (u := u) ⟨ht.le,ht'⟩ ⟨hu.le,hu'⟩
  have h2 := tensor_error (F := fun y x => target x y) (G := fun y x => G x y) gn gm hcd hab
    hr' hr hM he hR hT hQ hP (fun j i => hv i j) (t := u) (u := t) ⟨hu.le,hu'⟩ ⟨ht.le,ht'⟩
  have htA := arg_mem hab (x := t) ⟨ht.le,ht'⟩
  have huA := arg_mem hcd (x := u) ⟨hu.le,hu'⟩
  have hnet : surface m n v z.ta z.tb z.uc z.ud t u ≤ U :=
    s6Bernstein_box_upper m n v U hupp _ _ htA.1 htA.2 huA.1 huA.2
  have h3 : target t u - G t u ≤ expense z m n (major z) + 16*e := by
    unfold expense
    dsimp only
    rw [← min_add_add_right]
    exact le_min (by linarith only [(abs_le.mp h1).2]) (by linarith only [(abs_le.mp h2).2])
  have hfee := hp t u ht ht' hu hu'
  rw [complexResidual_eq_scaled certificate _ profile ht0 hu0,mul_div_cancel₀ _ hu0.ne']
  unfold target G at h3
  linarith only [h3,hfee,hnet,hc]

end Stage7C.Sign80.Lobatto
