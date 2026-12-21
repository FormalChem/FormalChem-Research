import Stage8Universal.D512.Analytic.Decode

noncomputable section
namespace Stage8Universal.D512.Basis.AxisCheck
open Stage8Universal.Core Stage8Universal.Bernstein Stage8Universal.D512.Bernstein
open Stage8Universal.D512.Basis Finset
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

private theorem grid_second_nonneg (z : Interval) : 0 ≤ (grid z).2 := by
  unfold grid
  exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

private theorem grid_toNat_cast (z : Interval) :
    (((grid z).2.toNat : Nat) : Int) = (grid z).2 :=
  Int.toNat_of_nonneg (grid_second_nonneg z)

private def extendR (c : ℤ) (h : ℕ) (f : Table) : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (f 0, f 1)
  | k+1 =>
    let t := extendR c h f k
    (t.2, radialStep c h t.1 t.2)

private theorem extendR_eq {c : ℤ} {h : ℕ} {f : Table}
    (hs : every (radStep c h f) 1025 = true) :
    ∀ i ≤ 1026, ∀ p ≤ 60, (extendR c h f i).1 p = f i p := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intros; rfl
  | one => intros; rfl
  | more i hi hj =>
    intro hidx p hp
    have hstep := every_of_lt hs (show i < 1025 by omega)
    unfold radStep at hstep
    have hh := every_of_lt hstep (show p < 61 by omega)
    rw [beq_iff_eq] at hh
    change radialStep c h (extendR c h f i).1 (extendR c h f (i+1)).1 p = f (i+2) p
    rw [hh, radialStep, hi (by omega) p hp, hj (by omega) p hp]
    cases p with
    | zero => rfl
    | succ p => rw [prev,old,hj (by omega) p (by omega)]

private theorem conversion_close {f : Table} {k : ℕ} {g : ℕ → ℤ}
    (hf : ∀ i < 61, |f k i| ≤ 2^97)
    (hclose : ∀ p < 61, |g p - project ws f k p| ≤ 1) :
    Conversion (f k) g := by
  intro p hp
  have hproj := projection_le f k hf p (by omega)
  have hc := hclose p (by omega)
  have hcR : |((g p : Int) : ℝ) - ((project ws f k p : Int) : ℝ)| ≤ 1 := by
    exact_mod_cast hc
  have hdiff : |(g p:ℝ)/2^58 - (project ws f k p:ℝ)/2^58| ≤ 1/2^58 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^58)]
    exact div_le_div_of_nonneg_right hcR (by positivity)
  calc |(g p:ℝ)/2^58 - ∑ i ∈ range 61, (f k i:ℝ)/2^79 * ((bern p i:ℝ)/2^94)|
      = |((g p:ℝ)/2^58 - (project ws f k p:ℝ)/2^58) +
          ((project ws f k p:ℝ)/2^58 -
            ∑ i ∈ range 61, (f k i:ℝ)/2^79 * ((bern p i:ℝ)/2^94))| := by ring_nf
    _ ≤ |(g p:ℝ)/2^58 - (project ws f k p:ℝ)/2^58| +
          |(project ws f k p:ℝ)/2^58 -
            ∑ i ∈ range 61, (f k i:ℝ)/2^79 * ((bern p i:ℝ)/2^94)| := abs_add_le _ _
    _ ≤ 1/2^58 + 1/2^58 := add_le_add hdiff hproj
    _ = 2/2^58 := by norm_num

private theorem neg_one_sq_pow (k : ℕ) : ((-1:Int)^k) * ((-1:Int)^k) = 1 := by
  have h : ((-1:Int)^k) * ((-1:Int)^k) = (-1:Int)^(k+k) := by rw [← pow_add]
  rw [h]
  apply Even.neg_one_pow
  exact ⟨k, by omega⟩

private theorem oriented_unorient (inv : Bool) (a : Table) :
    oriented inv (fun k p => if inv then (-1:Int)^k * a k p else a k p) = a := by
  funext k p
  unfold oriented
  cases inv with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    rw [← mul_assoc, neg_one_sq_pow k, one_mul]

private theorem unorient_close {f out : Table} (inv : Bool) (k : ℕ)
    (hclose : ∀ p < 61, |out k p - orient inv (project ws f) k p| ≤ 1) :
    ∀ p < 61, |(if inv then (-1:Int)^k * out k p else out k p) - project ws f k p| ≤ 1 := by
  intro p hp
  have hc := hclose p hp
  cases inv with
  | false => simpa [orient] using hc
  | true =>
    have hsq := neg_one_sq_pow k
    have hmul : |((-1:Int)^k) * out k p - project ws f k p| ≤ 1 := by
      calc |((-1:Int)^k) * out k p - project ws f k p|
          = |((-1:Int)^k) * (out k p - ((-1:Int)^k) * project ws f k p)| := by
            congr 1
            rw [mul_sub, ← mul_assoc, hsq, one_mul]
        _ = |(-1:Int)^k| * |out k p - ((-1:Int)^k) * project ws f k p| := abs_mul _ _
        _ = |out k p - ((-1:Int)^k) * project ws f k p| := by
            rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ 1 := hc
    simpa [orient] using hmul

private theorem radial_sound {z : Box} {f : Table} {a : Table}
    (h : radialOK (z.r,z.t) f = true)
    (hb : ∀ k < 514, ∀ p < 61, |evenRows f k p| ≤ 2^97)
    (hconv : ∀ k < 514, Conversion (evenRows f k) (a k)) :
    Radial 512 60 35883151 z a := by
  let c := (grid (z.r,z.t)).1
  let hnat := (grid (z.r,z.t)).2.toNat
  simp only [radialOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hinit⟩,hs⟩,he⟩ := h
  have hv' : validGrid (z.r,z.t) c (grid (z.r,z.t)).2 = true := by
    have hc := grid_toNat_cast (z.r,z.t)
    change validGrid (z.r,z.t) c (((grid (z.r,z.t)).2.toNat : Nat) : Int) = true at hv
    rwa [hc] at hv
  obtain ⟨hc,hd,_,hr,ht⟩ := grid_ok hv'
  have hnatReal : ((hnat : ℕ) : ℝ) = ((grid (z.r,z.t)).2 : ℝ) := by
    exact_mod_cast (grid_toNat_cast (z.r,z.t)).symm
  have hd' : ((hnat : ℕ) : ℝ)*Q = ((z.t:ℝ)-z.r)*gridScale := by
    simpa only [hnatReal] using hd
  let g : Table := fun i => (extendR c hnat f i).1
  have hg : ∀ i ≤ 1026, ∀ p ≤ 60, g i p = f i p := extendR_eq hs
  have hi (p : ℕ) (hp : p < 61) :
      f 0 p = (if p = 0 then 2^79 else 0) ∧
      f 1 p = (if p = 0 then 2^64*c else if p = 1 then (2:ℤ)^64*(hnat:ℤ) else 0) := by
    have h := every_of_lt hinit hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  refine radial_table_of (c := c) (h := hnat) g hc hd' hr ht ?_ ?_ ?_ ?_
    a (fun j hj => by
      intro p hp
      have h := hconv j hj p hp
      have hfun : ∀ k ∈ range 61, g (2*j) k = evenRows f j k := by
        intro k hk
        have hk' := mem_range.mp hk
        exact hg (2*j) (by omega) k (by omega)
      rw [show (∑ k ∈ range 61, ((g (2*j)) k : ℝ)/2^79 * ((bern p k:ℝ)/2^94)) =
              ∑ k ∈ range 61, ((evenRows f j) k : ℝ)/2^79 * ((bern p k:ℝ)/2^94) by
            apply sum_congr rfl; intro k hk; rw [hfun k hk]]
      exact h) ?_
  · intro t
    unfold eval
    rw [sum_eq_single_of_mem 0 (by simp)]
    · rw [hg 0 (by omega) 0 (by omega), (hi 0 (by omega)).1]
      norm_num
    · intro p hp hn
      have := mem_range.mp hp
      rw [hg 0 (by omega) p (by omega), (hi p (by omega)).1]
      simp [hn]
  · intro t
    unfold eval
    rw [sum_range_succ', sum_eq_single_of_mem 0 (by simp)]
    · rw [hg 1 (by omega) 0 (by omega), hg 1 (by omega) 1 (by omega),
        (hi 0 (by omega)).2, (hi 1 (by omega)).2]
      simp only [↓reduceIte, one_ne_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, pow_zero]
      unfold c hnat
      ring
    · intro p hp hn
      have := mem_range.mp hp
      rw [hg 1 (by omega) (p+1) (by omega), (hi (p+1) (by omega)).2]
      simp [hn]
  · intro i
    rfl
  · intro k hk p hp
    rw [hg (2*k) (by omega) p hp]
    exact hb k hk p (by omega)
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
    (hs : every (angStep c h a b) 1026 = true) :
    ∀ i ≤ 1026, centres c i = (initX a i,initY b i) := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro hi
    have hh := every_of_lt hs (show i < 1026 by omega)
    simp only [angStep,Bool.and_eq_true,beq_iff_eq] at hh
    rcases hh with ⟨⟨⟨⟨⟨⟨ha0,hb0⟩,_⟩,_⟩,_⟩,_⟩,_⟩
    rw [centres,ih (by omega)]
    change _ = (a i 0,b i 0)
    exact Prod.ext ha0.symm hb0.symm

private theorem tail_zero {c h : ℤ} {a b : Table} {k : ℕ}
    (hs : angStep c h a b k = true) :
    angularRemainder c h (k+1:ℕ) (a k) (b k) 60 = 0 := by
  simp only [angStep,Bool.and_eq_true,beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨_,_⟩,ha59⟩,hb59⟩,ha60⟩,hb60⟩,_⟩
  simp [angularRemainder,tailDefect,prev,ha59,hb59,ha60,hb60]

private theorem old_eq_prev (f : ℕ → ℤ) : old f = prev f := by
  funext i; cases i <;> rfl

private theorem angular_sound {z : Box} {a b out : Table}
    (h : angularOK (z.u,z.v) a b = true)
    (hb : ∀ k < 1026, ∀ p < 61, |b k p| ≤ 2^97)
    (inv : Bool) (hinv : z.inv = inv)
    (hconv : ∀ k < 1026, Conversion (b k) (fun p => if inv then (-1:Int)^k * out k p else out k p)) :
    Angular 512 60 9372 z out := by
  let c := (grid (z.u,z.v)).1
  let d := (grid (z.u,z.v)).2
  simp only [angularOK, Bool.and_eq_true] at h
  obtain ⟨hv,hs⟩ := h
  obtain ⟨hc,hd,hm,_,_⟩ := grid_ok hv
  have he := centres_eq hs
  have step (k : ℕ) (hk : k < 1026) (i : ℕ) (hi : i < 60) :
      a k (i+1) = angleCoeff c d (k+1:ℕ) i (a k i) (prev (a k) i) (-(b k i)) ∧
      b k (i+1) = angleCoeff c d (k+1:ℕ) i (b k i) (prev (b k) i) (a k i) := by
    have hh := every_of_lt hs hk
    simp only [angStep,Bool.and_eq_true,beq_iff_eq] at hh
    rcases hh with ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,hsteps⟩
    have hv' := every_of_lt hsteps hi
    simp only [Bool.and_eq_true,beq_iff_eq] at hv'
    constructor
    · unfold c d
      rw [← old_eq_prev (a k), ← hv'.1]
    · unfold c d
      rw [← old_eq_prev (b k), ← hv'.2]
  have hres := angular_table_of (c := c) (h := d) a b (fun i => (centres c i).1)
    (fun i => (centres c i).2) hc hd hm rfl rfl (fun _ => rfl) (fun _ => rfl)
    (by intro k hk; exact (congrArg Prod.fst (he (k+1) hk)).symm)
    (by intro k hk; exact (congrArg Prod.snd (he (k+1) hk)).symm)
    (fun k hk i hi => (step k hk i hi).1)
    (fun k hk i hi => (step k hk i hi).2)
    (fun k hk i hi => hb k hk i (by omega))
    (fun k p => if inv then (-1:Int)^k * out k p else out k p) hconv
    (by
      intro k hk
      rw [tail_zero (every_of_lt hs hk), zero_div]
      have hkr : ((k+1:ℕ):ℝ) ≤ 1026 := by exact_mod_cast hk
      linarith)
  have heq : oriented z.inv (fun k p => if inv then (-1:Int)^k * out k p else out k p) = out := by
    rw [hinv]
    exact oriented_unorient inv out
  rwa [heq] at hres

def RadialCertificate (i : ℕ) :=
  ∃ a : Table, xrow i = front a ∧ (∀ k < 514, ∀ p < 61, |a k p| ≤ (2^60 + 1 : ℤ)) ∧
    ∀ z : Box, (z.r,z.t) = xcell i → Radial 512 60 35883151 z a

def AngularCertificate (j : ℕ) :=
  ∃ b : Table, yrow j = back 1026 b ∧ (∀ k < 1026, ∀ p < 61, |b k p| ≤ (2^60 + 1 : ℤ)) ∧
    (∀ k < 514, ∀ p < 61, |intermediate b k p| ≤ (2^61 : ℤ)) ∧
    ∀ z : Box, (z.u,z.v) = ycell j → z.inv = flip j → Angular 512 60 9372 z b

theorem radial_certificate (i : ℕ) {f : Table} {vs : PackedRows}
    (hr : radialOK (xcell i) f = true)
    (hl : link 514 false false (evenRows f) vs ws (xrow i) = true) :
    RadialCertificate i := by
  obtain ⟨he,hf,_,hclose,hbound⟩ := link_sound (n := 514) (by decide) hl
  refine ⟨fun k p => rowVal ((xrow i)[p]?.getD (0,0)) k, ?_, ?_, ?_⟩
  · conv_lhs => rw [he]
    simp only [encoded, front, Bool.false_eq_true, ↓reduceIte]
  · intro k hk p hp
    have := hbound k hk p hp
    simpa using this
  intro z hz
  have hconv : ∀ k < 514, Conversion (evenRows f k) (fun p => rowVal ((xrow i)[p]?.getD (0,0)) k) := by
    intro k hk
    apply conversion_close (f := evenRows f) (k := k)
    · intro p hp; exact hf k hk p hp
    · intro p hp
      have hc := hclose k hk p hp
      simpa [orient, project] using hc
  exact radial_sound (hz.symm ▸ hr) hf hconv

theorem angular_certificate (j : ℕ) {a b : Table} {vs : PackedRows}
    (hr : angularOK (ycell j) a b = true)
    (hl : link 1026 true (flip j) b vs ws (yrow j) = true)
    (hmid : intermediateOK (yrow j) = true) :
    AngularCertificate j := by
  obtain ⟨he,hf,hproj,hclose,hbound⟩ := link_sound (n := 1026) (by decide) hl
  let out : Table := fun k p => rowVal ((yrow j)[p]?.getD (0,0)) (1026 - 1 - k)
  have he' : yrow j = back 1026 out := by
    conv_lhs => rw [he]
    simp only [encoded, back, ↓reduceIte]
    rfl
  refine ⟨out, he', ?_, ?_, ?_⟩
  · intro k hk p hp
    simpa [out] using hbound k hk p hp
  · exact intermediate_bound he' (by intro k hk p hp; simpa [out] using hbound k hk p hp) hmid
  intro z hz hinv
  have hconv : ∀ k < 1026, Conversion (b k)
      (fun p => if flip j then (-1:Int)^k * out k p else out k p) := by
    intro k hk
    apply conversion_close (f := b) (k := k)
    · intro p hp; exact hf k hk p hp
    · intro p hp
      have hc := hclose k hk p hp
      have hc' : ∀ q < 61, |out k q - orient (flip j) (project ws b) k q| ≤ 1 := by
        intro q hq
        simpa [out, orient] using hclose k hk q hq
      exact unorient_close (flip j) k hc' p hp
  exact angular_sound (hz.symm ▸ hr) hf (flip j) hinv hconv

end Stage8Universal.D512.Basis.AxisCheck
