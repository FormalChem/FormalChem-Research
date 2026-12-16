import Stage7CClosure.PhaseGrid
import Stage7CClosure.PhaseYukawa

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem alpha_has : Has (point (51222766366769*2^210)) (spec.alpha:ℝ) := by
  change Has _ (damping:ℝ)
  norm_num [Has,point,Signed.point,val,damping,unit]

theorem value_has {a U : Box} {t u : ℝ} (ht : Time a t) (hu : Has U u) (hp : 0 ≤ u) :
    Has (value (frame a) U) (complexScaledSmoothResidual certificate spec.alpha t u) := by
  have hg := (gauss_has ht hu).add (screened_has ht hu hp)
  have hb := ht.1.mul (one_has.sub ((alpha_has.mul (one_has.add ht.1)).mul hu))
  have hh := (ht.1.mul ht.1).mul (hb.add (hg.scale 2))
  rw [Nat.cast_ofNat,← sq,mul_comm _ (2:ℝ)] at hh
  rw [residual_eq ht.pos]
  exact hh

def Represents (v : Prices) (s : Sample) :=
  Has v.sd s.sd ∧ Has v.yd s.yd ∧ Has v.ss s.ss ∧ Has v.ys s.ys

theorem residual_has {a U : Box} {t u : ℝ} {v : Prices} {s : Sample}
    (ht : Time a t) (hu : Has U u) (hp : 0 ≤ u) (hw : Represents v s) :
    Has (residual (frame a) U v)
      (complexScaledSmoothResidual certificate spec.alpha t u - s.hat t u) := by
  obtain ⟨hd,hy,hv,hz⟩ := hw
  have h6 := ht.1.pow 6
  have h7 := ht.1.mul h6
  have he := (value_has ht hu hp).sub
    ((hy.add (h6.mul hz)).add ((hd.add (h7.mul hv)).mul hu))
  have eq : s.hat t u =
      (s.yd+t^6*(s.ys:ℝ)) + ((s.sd:ℝ)+t*t^6*s.ss)*u := by unfold Sample.hat; ring
  rw [eq]
  exact he

theorem time_has (a b : ℕ) (i : Fin 17) :
    Has (argT a b i.val) (physNode (scale a) (scale b) i) := by
  have h (n : ℕ) : Has (rat n (2^31)) (scale n) := by
    simpa only [scale,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Nat.cast_pow,Nat.cast_ofNat,Rat.cast_ofNat] using rat_has n (show 0 < 2^31 by decide)
  exact physical_has (h a) (h b) i

theorem radial_has (p : Panel) (j : Fin 17) :
    Has (argU p j.val) (physNode (radius p.c) (radius p.d) j) := by
  have h (n : ℕ) : Has (rat n (2^17)) (radius n) := by
    simpa only [radius,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Nat.cast_pow,Nat.cast_ofNat,Rat.cast_ofNat] using rat_has n (show 0 < 2^17 by decide)
  exact physical_has (h p.c) (h p.d) j

theorem panel_pass {a b : ℕ} {ps : List Panel} {p : Panel} (hp : p ∈ ps)
    (hc : check a b ps = true) (i : Fin 17) :
    onNet p = true ∧ rowCheck (frame (argT a b i.val)) p i.val = true := by
  simp only [check,tab_eq] at hc
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc p hp)
  exact ⟨hh.1,each_lt hh.2 i.isLt⟩

def prefixCheck (r : Frame) (p : Panel) (i n : ℕ) :=
  let grid := collocate p i
  admissible r.t && each (fun j =>
    let diff := (residual r (argU p j) p.prices).add (grid j)
    decide (diff.radius ≤ 2^160)) n

theorem nodes {a b n : ℕ} {p : Panel} {s : Sample}
    (hv : Represents p.prices s) (hn : s.net = net p)
    (hu : (radius p.c:ℝ) < radius p.d) (i j : Fin 17)
    (hj : j.val < n) (hc : prefixCheck (frame (argT a b i.val)) p i.val n = true) :
    |complexScaledSmoothResidual certificate spec.alpha (physNode (scale a) (scale b) i)
      (physNode (radius p.c) (radius p.d) j) - s.hat (physNode (scale a) (scale b) i)
      (physNode (radius p.c) (radius p.d) j) - grid s.net i j| ≤ eps := by
  obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp hc
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at hh
  have ht : Time (argT a b i.val) (physNode (scale a) (scale b) i) := ⟨time_has a b i,hh⟩
  have h0 := le_trans (show (0:ℝ) ≤ radius p.c by unfold radius; positivity)
    (physNode_mem_Icc hu j).1
  have he := ((residual_has ht (radial_has p j) h0 hv).add (collocate_has p i j)).radius
  rw [hn,sub_eq_add_neg _ (grid _ _ _)]
  refine he.trans (le_trans (div_le_div_of_nonneg_right
    (Int.cast_le.mpr (Int.ofNat_le.mpr (of_decide_eq_true (each_lt hr hj)))) upos.le) ?_)
  norm_num [eps,unit]

theorem checked {a b rem : ℕ} {ps : List Panel} {p : Panel}
    {s : Sample} {band : S6Band} (hb : band ∈ spec.bands)
    (hz : box (scale a) (scale b) p.c ⟨p.d,p.top,rem⟩ ∈ band.boxes)
    (hw : Represents p.prices s) (hn : s.net = net p)
    (hd : lineOK (radius p.c) (radius p.d) s.sd s.yd = true)
    (hs : lineOK (scale a*radius p.c) (scale b*radius p.d) s.ss s.ys = true)
    (he : remainder (box (scale a) (scale b) p.c ⟨p.d,p.top,rem⟩) ≤ ((rem:ℚ)/2^100:ℚ))
    (hp : p ∈ ps) (hc : check a b ps = true) :
    LeafBound (box (scale a) (scale b) p.c ⟨p.d,p.top,rem⟩) := by
  refine leaf_of_sample hb hz (w := s) ⟨hd,hs,?_,?_,he⟩
  · intro i j
    exact nodes hw hn (corners hb hz).2.2.2.2 i j j.isLt (panel_pass hp hc i).2
  · intro i j
    rw [hn]
    simpa [box,s6Eval,s6TermEval,neg_div] using onNet_le (panel_pass hp hc i).1 i j

end Stage7C.Phase
