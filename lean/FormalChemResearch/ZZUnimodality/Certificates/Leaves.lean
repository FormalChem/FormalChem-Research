module

public import FormalChemResearch.ZZUnimodality.Certificates.Slabs
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace FormalChemResearch.ZZ.Certificate

/-- Occupancy and mean excess coincide at a leaf. All arguments to the
integer scan are scaled by 100000. The last bucket uses the limiting price. -/
def admissible (p : Panel) (n x : ℕ) (b : Box) : Bool :=
  b.nodes == 1 && b.merged == (p.tail && n > 1) && b.exposed == 0 &&
  b.pLo ≤ x && b.xLo ≤ (x : ℤ) &&
  (if p.tail then
    if n = 17 then 7*b.full + 500000 ≤ 7*x
    else 7*(1+2*n)*b.full + 1000000*n ≤ 7*(1+2*n)*x
  else 100000*b.full + 100000*x ≤ x*(p.cap+x))

def advance (p : Panel) (n x : ℕ) (b : Box) : ℕ :=
  if admissible p n x b then max x (min b.pHi b.xHi.toNat) else x

def scan (p : Panel) (n x y : ℕ) : List Box → Bool
  | [] => false
  | b :: bs => let z := advance p n x b
               (x < z && y ≤ z) || scan p n z y bs

def lower (p : Panel) (n : ℕ) := 100000*(n*p.lo) / (100000+n*p.lo)
def upper (p : Panel) (n : ℕ) :=
  if n = 17 then 100000 else (100000*(n*p.hi) + (100000+n*p.hi)-1) / (100000+n*p.hi)

def leafRows (p : Panel) := p.cells.takeWhile fun b => b.nodes == 1

def leavesOK (p : Panel) : Bool :=
  (List.range 17).all fun i =>
    scan p (i+1) (lower p (i+1)) (upper p (i+1)) (leafRows p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem allLeaves : panels.all leavesOK = true := by decide +kernel

theorem scan_sound {p : Panel} {n x y : ℕ} {bs : List Box} {q : ℝ}
    (h : scan p n x y bs) (hl : x ≤ q) (hu : q ≤ y) :
    ∃ b ∈ bs, ∃ a : ℕ, admissible p n a b ∧ a ≤ q ∧ q ≤ b.pHi ∧ q ≤ b.xHi := by
  induction bs generalizing x with
  | nil => simp [scan] at h
  | cons b bs ih =>
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hs : x < advance p n x b ∧ q ≤ advance p n x b
    · unfold advance at hs
      split at hs
      next ha =>
        have hx := lt_of_not_ge (show ¬ min b.pHi b.xHi.toNat ≤ x from
          fun h' => (not_lt_of_ge (max_le le_rfl h')) hs.1)
        rw [max_eq_right hx.le] at hs
        have hpos : 0 < b.xHi := by omega
        have hq := hs.2
        rw [Nat.cast_min, le_min_iff, ← Int.cast_natCast (R := ℝ) b.xHi.toNat, Int.toNat_of_nonneg hpos.le] at hq
        exact ⟨b,List.mem_cons_self,x,ha,hl,hq⟩
      next => exact (lt_irrefl _ hs.1).elim
    · have hr := h.resolve_left fun ⟨h1,h2⟩ => hs ⟨h1,hu.trans (by exact_mod_cast h2)⟩
      have ha : (advance p n x b : ℝ) ≤ q := by
        by_cases he : advance p n x b ≤ x
        · exact le_trans (by exact_mod_cast he) hl
        · exact le_of_not_ge fun he' => hs ⟨lt_of_not_ge he, he'⟩
      obtain ⟨c,hc,hc'⟩ := ih hr ha
      exact ⟨c,List.mem_cons_of_mem _ hc,hc'⟩

def LeafBound (p : Panel) (n : ℕ) (q : ℝ) (b : Box) : Prop :=
  b.nodes = 1 ∧ b.merged = (p.tail && n > 1) ∧ b.exposed = 0 ∧
  b.pLo ≤ q ∧ q ≤ b.pHi ∧ b.xLo ≤ q ∧ q ≤ b.xHi ∧
  (if p.tail then
    if n = 17 then 7*(b.full : ℝ) + 500000 ≤ 7*q
    else 7*(1+2*(n : ℝ))*b.full + 1000000*n ≤ 7*(1+2*(n : ℝ))*q
  else 100000*(b.full : ℝ) ≤ q*(p.cap+q-100000))

theorem leaf_bound {p : Panel} (hp : p ∈ panels) {i : ℕ} (hi : i < 17)
    {q : ℝ} (hl : lower p (i+1) ≤ q) (hu : q ≤ upper p (i+1)) :
    ∃ b ∈ p.cells, LeafBound p (i+1) q b := by
  have hc : leavesOK p := List.all_eq_true.mp allLeaves p hp
  have hs := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  obtain ⟨b,hb,a,ha,hq,hu',hx⟩ := scan_sound hs hl hu
  simp only [admissible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨hn,hm⟩,he⟩,hp'⟩,hl'⟩,hf⟩ := ha
  refine ⟨b, List.takeWhile_subset (fun b : Box => b.nodes == 1) hb, hn,hm,he,le_trans (by exact_mod_cast hp') hq,
    hu',le_trans (by exact_mod_cast hl') hq,hx,?_⟩
  split_ifs at hf ⊢ <;> simp only [decide_eq_true_eq] at hf
  · have ht : 7*(b.full : ℝ)+500000 ≤ 7*a := by exact_mod_cast hf
    linarith
  · have ht : 7*(1+2*((i:ℝ)+1))*b.full + 1000000*(i+1:ℝ) ≤
        7*(1+2*((i:ℝ)+1))*a := by exact_mod_cast hf
    push_cast
    exact ht.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  · have ht : 100000*(b.full:ℝ)+100000*a ≤ (a:ℝ)*(p.cap+a) := by exact_mod_cast hf
    have hp0 : 0 < (b.full:ℝ) := by
      exact_mod_cast floors hp (List.takeWhile_subset (fun b : Box => b.nodes == 1) hb)
    have hpos : 0 ≤ (p.cap:ℝ)+a-100000 := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) a) h.le]
    exact le_trans (show 100000*(b.full:ℝ) ≤ (a:ℝ)*(p.cap+a-100000) by linarith)
      (mul_le_mul hq (by linarith) hpos ((Nat.cast_nonneg a).trans hq))

def endpoints (p : Panel) (n : ℕ) : Bool :=
  lower p n ≤ 100000 && lower p n * (100000+n*p.lo) ≤ 100000*(n*p.lo) &&
  upper p n ≤ 100000 && 100000*(n*p.hi) ≤ upper p n * (100000+n*p.hi)

theorem allEndpoints : panels.all (fun p => (List.range 17).all
    (fun i => endpoints p (i+1))) = true := by decide +kernel

/-- At length 16 the upper endpoint is 1, including every longer chain. -/
theorem leaf_activity {p : Panel} (hp : p ∈ panels) {i : ℕ} (hi : i < 17)
    {t q : ℝ} (ht : AtActivity p t)
    (hq : (i+1:ℝ)*t / (1+(i+1:ℝ)*t) ≤ q)
    (hu : q ≤ 1) (he : i < 16 → q = (i+1:ℝ)*t / (1+(i+1:ℝ)*t)) :
    ∃ b ∈ p.cells, LeafBound p (i+1) (100000*q) b := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp allEndpoints p hp) i (List.mem_range.mpr hi)
  simp only [endpoints, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨l,hlo⟩,u⟩,hhi⟩ := hh
  have h0 : 0 ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) p.lo]
  have h1 : 0 < 1+(i+1:ℝ)*t := by positivity
  apply leaf_bound hp hi
  · have ha : (lower p (i+1):ℝ)*(100000+(i+1:ℝ)*p.lo) ≤ 100000*((i+1:ℝ)*p.lo) := by
      exact_mod_cast hlo
    have hb : (lower p (i+1):ℝ) ≤ 100000 := by exact_mod_cast l
    apply le_trans _ (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 100000))
    rw [← mul_div_assoc, le_div_iff₀ h1]
    linarith [mul_nonneg (sub_nonneg.mpr hb)
      (mul_nonneg (show 0 ≤ (i+1:ℝ) by positivity) (sub_nonneg.mpr ht.1))]
  · by_cases hj : i < 16
    · have ha : 100000*((i+1:ℝ)*p.hi) ≤ (upper p (i+1):ℝ)*(100000+(i+1:ℝ)*p.hi) := by
        exact_mod_cast hhi
      have hb : (upper p (i+1):ℝ) ≤ 100000 := by exact_mod_cast u
      rw [he hj, ← mul_div_assoc, div_le_iff₀ h1]
      linarith [mul_nonneg (sub_nonneg.mpr hb)
        (mul_nonneg (show 0 ≤ (i+1:ℝ) by positivity) (sub_nonneg.mpr ht.2))]
    · rw [show i = 16 by omega]
      norm_num [upper]
      linarith

end FormalChemResearch.ZZ.Certificate
