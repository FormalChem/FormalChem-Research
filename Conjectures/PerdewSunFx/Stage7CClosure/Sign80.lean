import Stage7CClosure.Sign80Direct
import Stage7CClosure.Sign80Cover
import Stage7CClosure.Sign80Interpolation

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem regular_has {m : ℕ} (hm : 0 < m) {a b : Box} {x y : ℝ}
    (h : Has a x) (g : Has b y) (i : Fin (m+1)) :
    Has (regular a b m i) (coord x y m i) := h.add ((g.sub h).mul (unitNode_has hm i))

theorem axisT_has {m : ℕ} (hm : 0 < m) (a b : ℕ) (i : Fin (m+1)) :
    Has (axisT a b m i) (coord (scale a) (scale b) m i) := by
  have h (n : ℕ) : Has (rat n (2^31)) (scale n) := by
    simpa only [scale,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Nat.cast_pow,Nat.cast_ofNat,Rat.cast_ofNat] using rat_has n (show 0 < 2^31 by decide)
  exact regular_has hm (h a) (h b) i

theorem axisU_has (p : Tile) (hn : 0 < p.n) (j : Fin (p.n+1)) :
    Has (axisU p j) (coord (radius p.data.lo) (radius p.data.cell.hi) p.n j) := by
  have h (n : ℕ) : Has (rat n (2^17)) (radius n) := by
    simpa only [radius,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
      Nat.cast_pow,Nat.cast_ofNat,Rat.cast_ofNat] using rat_has n (show 0 < 2^17 by decide)
  exact regular_has hn (h _) (h _) j

theorem nodes {a b m : ℕ} {ps : List Tile} {p : Tile}
    (hm : 0 < m) (hn : 0 < p.n) (i : Fin (m+1)) (j : Fin (p.n+1))
    (hd : p ∈ ps) (hv : ValidRow a b m ps i.val)
    (hu : (radius p.data.lo:ℝ) < radius p.data.cell.hi) :
    let t := coord (scale a) (scale b) m i
    let u := coord (radius p.data.lo) (radius p.data.cell.hi) p.n j
    |target t u - p.data.sample.hat t u - net m p i j| ≤ Packed.real80 p.tolerance := by
  obtain ⟨v,w,hm',ha,hf,hb⟩ := hv
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ha
  have ht : Time (axisT a b m i.val) (coord (scale a) (scale b) m i) := ⟨axisT_has hm a b i,ha⟩
  rw [Vector.restore_eq ht hm'] at hf
  have hw : w.t = axisT a b m i.val := congrArg Packed.Row.t (Packed.verified_eq hf).1
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp (each_lt (List.all_eq_true.mp hb p hd) j.isLt)
  have h0 := le_trans (show (0:ℝ) ≤ radius p.data.lo by unfold radius; positivity)
    (coord_mem hu j).1
  have hr := axisU_has p hn j
  have he := Packed.smooth_has ht (narrow_has hr) h0 hf hs
  have he' := Packed.fee_has (hw.symm ▸ ht.1 : Has w.t _) hr p.data
  have h := ((he.sub (narrow_has he')).add (narrow_has (collocate_has hm p hn i j))).radius
  dsimp only
  rw [sub_eq_add_neg _ (net _ _ _ _)]
  refine h.trans ?_
  rw [val80,Packed.real80,Int.cast_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ble_eq.mp hc)) pos80.le

theorem tile_nonpos {s : Strip} {ps : List Tile} {p : Tile} {m : ℕ}
    (hb : band s ∈ spec.bands) (hm : 7 ≤ m) (hm' : m ∈ orders)
    (hc : checks s.left s.right m ps = true)
    (hv : ∀ i : Fin (m+1), ValidRow s.left s.right m ps i)
    (hd : p ∈ ps) (hz : p.data.box s.left s.right ∈ (band s).boxes) :
    LeafNonpos (p.data.box s.left s.right) := by
  have hh := List.all_eq_true.mp hc p hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hn',hn⟩,hp⟩,hnet⟩,he⟩ := hh
  obtain ⟨ha,hab,_,hu,hu'⟩ := corners hb hz
  have gm := good (List.all_eq_true.mp all_valid _ hm')
  have gn := good (List.all_eq_true.mp all_valid _ hn')
  refine interpolate (w := p.data.sample) (v := ordinates m p) hb hz gm gn hm hn
    (Packed.nn p.tolerance) (onNet_le hnet) (charge_le ha hab hu' he) ?_ ?_
  · intro i j
    dsimp only
    rw [net_eq _ _ _ _ _ hab hu',← sub_sub]
    exact nodes (by omega) hn i j hd (hv i) hu'
  intro t u ht ht' hl hr
  have ht0 := ha.trans ht
  have hu0 := hu.trans_lt hl
  have h1 : (p.data.sd:ℝ)*u + p.data.yd ≤ profile u :=
    Packed.price_le (a := radius p.data.lo) (b := radius p.data.cell.hi) (i := p.left)
      (Bool.and_eq_true_iff.mp hp).1 hl hr hu0
  have h2 : (p.data.ss:ℝ)*(t*u) + p.data.ys ≤ profile (t*u) := by
    apply Packed.price_le (a := scale s.left * radius p.data.lo)
      (b := scale s.right * radius p.data.cell.hi)
      (i := p.right) (Bool.and_eq_true_iff.mp hp).2 _ _ (mul_pos ht0 hu0)
    · rw [Rat.cast_mul]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht hl.le ha.le hu0
    · rw [Rat.cast_mul]
      exact mul_le_mul ht' hr hu0.le (ht0.le.trans ht')
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg ht0.le 6))

theorem complete {r : Sign.Region} {ps : List Tile} {m : ℕ} (hr : r.check = true)
    (he : Packed.outstanding r = ps.map (fun p => p.data.box r.plan.1.1.1.left r.plan.1.1.1.right))
    (hm : 7 ≤ m) (hm' : m ∈ orders)
    (hc : checks r.plan.1.1.1.left r.plan.1.1.1.right m ps = true)
    (hv : ∀ i : Fin (m+1), ValidRow r.plan.1.1.1.left r.plan.1.1.1.right m ps i) :
    Sign.Complete r.plan := by
  apply Packed.complete_with hr
  intro hb z hz h
  rw [he] at h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact tile_nonpos hb hm hm' hc hv hp hz

end Stage7C.Sign80.Lobatto
