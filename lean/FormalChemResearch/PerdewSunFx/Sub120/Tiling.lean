module

public import FormalChemResearch.PerdewSunFx.Sub120.Cells

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Set
set_option maxHeartbeats 2000000

@[expose] def Axis.atRoot : Axis → ℕ
  | .empty => 0
  | .branch w _ _ => w

@[expose] def Axis.low : Axis → Axis
  | .empty => .empty
  | .branch _ l _ => l

@[expose] def Axis.high : Axis → Axis
  | .empty => .empty
  | .branch _ _ r => r

structure Good (ms : Modes) (x : Axis) (i h : ℕ) : Prop where
  floor : bounds floorRow x i h = true
  chord : bounds (secantRow ms) x i h = true

theorem Good.root {ms : Modes} {x : Axis} {i h : ℕ} (g : Good ms x i h)
    (hw : x.atRoot ≠ 0) :
    floorRow x.atRoot i h = true ∧ secantRow ms x.atRoot i h = true := by
  obtain ⟨hl,hr⟩ := g
  cases x with
  | empty => exact (hw rfl).elim
  | branch w l r =>
    change w ≠ 0 at hw
    simp only [bounds,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hl hr
    exact ⟨hl.1.1.resolve_left hw,hr.1.1.resolve_left hw⟩

theorem Good.split {ms : Modes} {x : Axis} {i h : ℕ} (g : Good ms x i h) :
    Good ms x.low i (h/2) ∧ Good ms x.high (i+h/2) (h/2) := by
  obtain ⟨hl,hr⟩ := g
  cases x with
  | empty => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | branch w l r =>
    simp only [bounds,Bool.and_eq_true] at hl hr
    exact ⟨⟨hl.1.2,hr.1.2⟩,⟨hl.2,hr.2⟩⟩

inductive Tiles where
  | outside
  | distant
  | test (corners : Bool)
  | split (ll lr rl rr : Tiles)

/-- A base-eight preorder stream. All unused tags decode as an exclusion,
which still requires an arithmetic check. -/
@[expose] def unpack : ℕ → ℕ → Tiles × ℕ
  | 0, w => (.outside,w)
  | n+1, w =>
    let r := w / 8
    match w % 8 with
    | 1 => (.distant,r)
    | 2 => (.test false,r)
    | 3 => (.test true,r)
    | 4 =>
      let a := unpack n r
      let b := unpack n a.2
      let c := unpack n b.2
      let d := unpack n c.2
      (.split a.1 b.1 c.1 d.1,d.2)
    | _ => (.outside,r)

@[expose] def far (i j : ℕ) : Bool :=
  0 < i && 112970458669771*(131072:ℤ)^2 ≤
    ((i:ℤ)+j-131072)*i*56822417326080

@[expose] def verify (s : Wedge) : Tiles → Axis → Axis → ℕ → ℕ → ℕ → Bool
  | .outside, _, _, i, j, h =>
    i+h ≤ j || (i+h)*s.u ≤ j*s.v || (j+h)*s.m ≤ i*s.l
  | .distant, _, _, i, j, _ => far i j
  | .test strong, x, y, i, j, h =>
    x.atRoot != 0 && y.atRoot != 0 &&
    (if strong then vertices else straight) s i j h x.atRoot y.atRoot
  | .split ll lr rl rr, x, y, i, j, h =>
    let d := h/2
    h == d+d &&
    verify s ll x.low y.low i j d && verify s lr x.low y.high i (j+d) d &&
    verify s rl x.high y.low (i+d) j d && verify s rr x.high y.high (i+d) (j+d) d

private theorem distant_sound {i j : ℕ} (h : far i j = true) {a b : ℝ}
    (hb : 0 < b) (ha : b ≤ a) (hi : grid i ≤ a) (hj : grid j ≤ b) : target a b := by
  simp only [far,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ := hb.trans_le ha
  have h₁ : 112970458669771*(131072:ℝ)^2 ≤ ((i:ℝ)+j-131072)*i*56822417326080 :=
    by exact_mod_cast h.2
  unfold grid at hi hj
  have hi' : (0:ℝ) < i := by exact_mod_cast h.1
  have he : 112970458669771 / (56822417326080:ℝ) / (i/131072:ℝ) ≤
      i/131072 + (j:ℝ)/131072 - 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁]
  have hg : G a b ≤ 112970458669771 / (56822417326080:ℝ) / a :=
    (le_div_iff₀ h₀).mpr (by rw [mul_comm]; exact tail_bound h₀ hb)
  have ht := hg.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hi).trans he)
  have hn : 1-b-a+G a b ≤ 0 := by linarith
  have hn' := curve_nonnegative (0,657925) knots
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ b^3*a^3) hn).trans
    (add_nonneg (mul_nonneg (by positivity) (hn' b)) (mul_nonneg (by positivity) (hn' a)))

private theorem bisect {x : ℝ} {i h : ℕ} (he : h = h/2+h/2)
    (hx : x ∈ Ico (grid i) (grid (i+h))) :
    x ∈ Ico (grid i) (grid (i+h/2)) ∨ x ∈ Ico (grid (i+h/2)) (grid (i+h/2+h/2)) := by
  rw [show i+h/2+h/2 = i+h by omega]
  exact (lt_or_ge x (grid (i+h/2))).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)

theorem verify_sound {s : Wedge} (hm : 0 < s.m) (hv : 0 < s.v)
    {a b : ℝ} (hp : 0 < b) (hba : b ≤ a) (hu : a < 2) (hs : s.contains a b)
    (he : 2^33 * G a b = signal s.left a + signal s.right b)
    (tiles : Tiles) {x y : Axis} {i j h : ℕ}
    (gx : Good s.left x i h) (gy : Good s.right y j h)
    (ok : verify s tiles x y i j h = true)
    (ha : a ∈ Ico (grid i) (grid (i+h))) (hb : b ∈ Ico (grid j) (grid (j+h))) :
    target a b := by
  induction tiles generalizing x y i j h with
  | outside =>
    simp only [verify,Bool.or_eq_true,decide_eq_true_eq] at ok
    have ap := hp.trans_le hba
    have mp : (0:ℝ) < s.m := by positivity
    have vp : (0:ℝ) < s.v := by positivity
    simp only [mem_Ico,grid,Nat.cast_add] at ha hb
    rcases ok with (h₁|h₂)|h₃
    · have ht : (i:ℝ)+h ≤ j := by exact_mod_cast h₁
      linarith
    · have ht : ((i:ℝ)+h)*s.u ≤ j*s.v := by exact_mod_cast h₂
      have up : (0:ℝ) < s.u := pos_of_mul_pos_left
        ((mul_pos vp hp).trans_le hs.2) ap.le
      linarith only [ht,mul_lt_mul_of_pos_right ha.2 up,mul_le_mul_of_nonneg_right hb.1 vp.le,hs.2]
    · have ht : ((j:ℝ)+h)*s.m ≤ i*s.l := by exact_mod_cast h₃
      linarith only [ht,mul_lt_mul_of_pos_right hb.2 mp,
        mul_le_mul_of_nonneg_right ha.1 (Nat.cast_nonneg (α := ℝ) s.l),hs.1]
  | distant => exact distant_sound ok hp hba ha.1 hb.1
  | test strong =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨fx,cx⟩ := gx.root ok.1.1
    obtain ⟨fy,cy⟩ := gy.root ok.1.2
    apply cell_bound hp hba hu hs he ha hb fx fy cx cy
    cases strong
    · exact .inl ok.2
    · exact .inr ok.2
  | split ll lr rl rr ill ilr irl irr =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨eq,a₁⟩,a₂⟩,a₃⟩,a₄⟩ := ok
    obtain ⟨xl,xr⟩ := gx.split
    obtain ⟨yl,yr⟩ := gy.split
    rcases bisect eq ha with l|r <;> rcases bisect eq hb with b₁|b₂
    · exact ill xl yl a₁ l b₁
    · exact ilr xl yr a₂ l b₂
    · exact irl xr yl a₃ r b₁
    · exact irr xr yr a₄ r b₂

@[expose] def checked (s : Wedge) (x y : Axis) (word : ℕ) :=
  bounds floorRow x 0 262144 && bounds floorRow y 0 262144 &&
  verify s (unpack 20 word).1 x y 0 0 262144

@[expose] def Certified (s : Wedge) : Prop :=
  ∃ x y word, (chords s.left x && chords s.right y) = true ∧ checked s x y word = true

theorem Certified.bound {s : Wedge} (cert : Certified s) (hm : 0 < s.m) (hv : 0 < s.v)
    {a b : ℝ} (hp : 0 < b) (hba : b ≤ a) (hu : a < 2) (hs : s.contains a b)
    (he : 2^33 * G a b = signal s.left a + signal s.right b) : target a b := by
  obtain ⟨x,y,w,hc,h⟩ := cert
  simp only [checked,Bool.and_eq_true] at h
  rw [Bool.and_eq_true] at hc
  apply verify_sound hm hv hp hba hu hs he _ (x := x) (y := y)
    ⟨h.1.1,hc.1⟩ ⟨h.1.2,hc.2⟩ h.2
  · norm_num [grid]
    exact ⟨hp.le.trans hba,hu⟩
  · norm_num [grid]
    exact ⟨hp.le,hba.trans_lt hu⟩

end FormalChemResearch.PerdewSunFx.Sub120
