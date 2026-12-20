import Stage8Universal.Analytic.AxisLinks

noncomputable section
namespace Stage8Universal.D128.Basis.AxisCheck
open Stage8Universal.Core Bernstein Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem grid_ok {z : Interval} {c h : ℤ} (hv : validGrid z c h = true) :
    (c:ℝ)*Q = ((z.1:ℝ)+z.2)*gridScale ∧
    (h:ℝ)*Q = ((z.2:ℝ)-z.1)*gridScale ∧
    |(c:ℝ)| ≤ 2*gridScale ∧ z.1 ≤ Q ∧ z.2 ≤ Q := by
  simp only [validGrid,decide_eq_true_eq] at hv
  obtain ⟨hc,hh,hm,hr,ht⟩ := hv
  refine ⟨by exact_mod_cast hc,by exact_mod_cast hh,?_,hr,ht⟩
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast hm

private def extendR (c : ℤ) (h : ℕ) (f : Table) : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (f 0, f 1)
  | k+1 =>
    let t := extendR c h f k
    (t.2, radialStep c h t.1 t.2)

private theorem extendR_eq {c : ℤ} {h : ℕ} {f : Table}
    (hs : every (radStep c h f) 257 = true) :
    ∀ i ≤ 258, ∀ p ≤ 60, (extendR c h f i).1 p = f i p := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intros; rfl
  | one => intros; rfl
  | more i hi hj =>
    intro hidx p hp
    have hstep := every_of_lt hs (show i < 257 by omega)
    unfold radStep at hstep
    have hh := every_of_lt hstep (show p < 61 by omega)
    rw [beq_iff_eq] at hh
    change radialStep c h (extendR c h f i).1 (extendR c h f (i+1)).1 p = f (i+2) p
    rw [hh,radialStep,hi (by omega) p hp,hj (by omega) p hp]
    cases p with
    | zero => rfl
    | succ p => rw [prev,old,hj (by omega) p (by omega)]

theorem radial_sound {z : Box} {f : Table}
    (h : radialOK (z.r,z.t) f = true)
    (hb : ∀ k < 130, ∀ p < 61, |evenRows f k p| ≤ 2^97) :
    Radial 128 60 2101268 z (project ws (evenRows f)) := by
  let c := (grid (z.r,z.t)).1
  let d := (grid (z.r,z.t)).2.toNat
  simp only [radialOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hinit⟩,hs⟩,he⟩ := h
  obtain ⟨hc,hd,_,hr,ht⟩ := grid_ok hv
  let g : Table := fun i => (extendR c d f i).1
  have hg : ∀ i ≤ 258, ∀ p ≤ 60, g i p = f i p := extendR_eq hs
  have hi (p : ℕ) (hp : p < 61) := every_of_lt hinit hp
  simp only [Bool.and_eq_true,beq_iff_eq] at hi
  apply radial_table_of (c := c) (h := d) g hc (by simpa only [Int.cast_natCast] using hd) hr ht
  · intro t
    unfold eval
    rw [sum_eq_single_of_mem 0 (by simp)]
    · rw [hg 0 (by omega) 0 (by omega),(hi 0 (by omega)).1]
      norm_num
    · intro p hp hn
      have := mem_range.mp hp
      rw [hg 0 (by omega) p (by omega),(hi p this).1]
      simp [hn]
  · intro t
    unfold eval
    rw [sum_range_succ', sum_eq_single_of_mem 0 (by simp)]
    · rw [hg 1 (by omega) 0 (by omega), hg 1 (by omega) 1 (by omega),
        (hi 0 (by omega)).2,(hi 1 (by omega)).2]
      simp only [↓reduceIte,one_ne_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Int.cast_natCast,pow_zero]
      unfold c d
      ring
    · intro p hp hn
      have := mem_range.mp hp
      rw [hg 1 (by omega) (p+1) (by omega),(hi (p+1) (by omega)).2]
      simp [hn]
  · intro i
    rfl
  · intro k hk p hp
    rw [hg (2*k) (by omega) p hp]
    exact hb k hk p (by omega)
  · intro k hk p hp
    have hh := projection (evenRows f) k (hb k hk) p hp
    have ee : ∀ i ∈ range 61,
        (g (2*k) i:ℝ)/2^79*((bern p i:ℝ)/2^94) =
        (evenRows f k i:ℝ)/2^79*((bern p i:ℝ)/2^94) := by
      intro i hi
      rw [hg (2*k) (by omega) i (by have := mem_range.mp hi; omega)]
      rfl
    rwa [sum_congr rfl ee]
  · unfold radCharge at he
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at he
    refine le_trans (le_of_eq (sum_congr rfl ?_)) he
    intro i hi
    have := mem_range.mp hi
    rw [hg (i+1) (by omega) 60 le_rfl]

private def rotate (c : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((v.1*initialU c-v.2*initialV c).tdiv (initialD c),
   (v.2*initialU c+v.1*initialV c).tdiv (initialD c))

private def centres (c : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2^79,0)
  | i+1 => rotate c (centres c i)

private theorem centres_eq {c h : ℤ} {a b : Table}
    (hs : every (angStep c h a b) 258 = true) :
    ∀ i ≤ 258, centres c i = (initX a i,initY b i) := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro hi
    have hh := every_of_lt hs (show i < 258 by omega)
    simp only [angStep,Bool.and_eq_true,beq_iff_eq] at hh
    rw [centres,ih (by omega)]
    change _ = (a i 0,b i 0)
    exact Prod.ext hh.1.1.1.1.1.1.symm hh.1.1.1.1.1.2.symm

private theorem tail_zero {c h : ℤ} {a b : Table} {k : ℕ}
    (hs : angStep c h a b k = true) :
    angularRemainder c h (k+1:ℕ) (a k) (b k) 60 = 0 := by
  simp only [angStep,Bool.and_eq_true,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hd⟩,_⟩ := hs
  simp [angularRemainder,tailDefect,prev,ha,hb,hc,hd]

theorem angular_sound {z : Box} {a b : Table}
    (h : angularOK (z.u,z.v) a b = true)
    (hb : ∀ k < 258, ∀ p < 61, |b k p| ≤ 2^97) :
    Angular 128 60 7836 z (orient z.inv (project ws b)) := by
  let c := (grid (z.u,z.v)).1
  let d := (grid (z.u,z.v)).2
  simp only [angularOK, Bool.and_eq_true] at h
  obtain ⟨hv,hs⟩ := h
  obtain ⟨hc,hd,hm,_,_⟩ := grid_ok hv
  have he := centres_eq hs
  have step (k : ℕ) (hk : k < 258) (i : ℕ) (hi : i < 60) :
      a k (i+1) = angleCoeff c d (k+1:ℕ) i (a k i) (prev (a k) i) (-(b k i)) ∧
      b k (i+1) = angleCoeff c d (k+1:ℕ) i (b k i) (prev (b k) i) (a k i) := by
    have hh := every_of_lt hs hk
    simp only [angStep,Bool.and_eq_true] at hh
    have hv' := every_of_lt hh.2 hi
    simp only [Bool.and_eq_true,beq_iff_eq] at hv'
    cases i <;> exact hv'
  have eq : orient z.inv (project ws b) = oriented z.inv (project ws b) := by
    funext k p
    cases z.inv <;> rfl
  rw [eq]
  refine angular_table_of (c := c) (h := d) a b (fun i => (centres c i).1)
    (fun i => (centres c i).2) hc hd hm rfl rfl (fun _ => rfl) (fun _ => rfl)
    ?_ ?_ (fun k hk i hi => (step k hk i hi).1) (fun k hk i hi => (step k hk i hi).2)
    (fun k hk i hi => hb k hk i (by omega)) _ (fun k hk => projection b k (hb k hk)) ?_
  · intro k hk
    exact (congrArg Prod.fst (he (k+1) hk)).symm
  · intro k hk
    exact (congrArg Prod.snd (he (k+1) hk)).symm
  · intro k hk
    rw [tail_zero (every_of_lt hs hk), zero_div]
    have hkr : ((k+1:ℕ):ℝ) ≤ 258 := by exact_mod_cast hk
    linarith

end Stage8Universal.D128.Basis.AxisCheck

namespace Stage8Universal.D128.Basis.AxisCheck
open Stage8Universal.Core Contraction Bernstein
set_option maxHeartbeats 1800000

def RadialCertificate (i : ℕ) :=
  ∃ a : Table, xrow i = front a ∧ (∀ k < 130, ∀ p < 61, |a k p| ≤ 2^59) ∧
    ∀ z : Box, (z.r,z.t) = xcell i → Radial 128 60 2101268 z a

def AngularCertificate (j : ℕ) :=
  ∃ b : Table, yrow j = back 258 b ∧ (∀ k < 258, ∀ p < 61, |b k p| ≤ 2^59) ∧
    (∀ k < 130, ∀ p < 61, |intermediate b k p| ≤ 2^58) ∧
    ∀ z : Box, (z.u,z.v) = ycell j → z.inv = flip j → Angular 128 60 7836 z b

theorem radial_certificate (i : ℕ) {f : Table} {vs : PackedRows}
    (hr : radialOK (xcell i) f = true)
    (hl : link 130 false false (evenRows f) vs ws (xrow i) = true) :
    RadialCertificate i := by
  obtain ⟨he,hf,hb⟩ := link_sound hl
  refine ⟨project ws (evenRows f), ?_, hb, ?_⟩
  · exact he
  intro z hz
  exact radial_sound (hz.symm ▸ hr) hf

theorem angular_certificate (j : ℕ) {a b : Table} {vs : PackedRows}
    (hr : angularOK (ycell j) a b = true)
    (hl : link 258 true (flip j) b vs ws (yrow j) = true)
    (hm : intermediateOK (yrow j) = true) :
    AngularCertificate j := by
  obtain ⟨he,hf,hb⟩ := link_sound hl
  have eq : yrow j = back 258 (orient (flip j) (project ws b)) := he
  refine ⟨_,eq,hb,intermediate_bound eq hb hm,?_⟩
  intro z hz hi
  rw [← hi]
  exact angular_sound (a := a) (hz.symm ▸ hr) hf

end Stage8Universal.D128.Basis.AxisCheck
