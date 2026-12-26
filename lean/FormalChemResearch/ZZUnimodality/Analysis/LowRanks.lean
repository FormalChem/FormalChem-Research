module

public import FormalChemResearch.ZZUnimodality.Analysis.Moments

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis

structure RankInterval where
  k : ℕ
  lo : ℚ
  hi : ℚ
  A : ℚ
  d : ℚ
  e : ℚ
  w : ℚ
  cut : ℕ
  deriving DecidableEq

namespace RankInterval

def muLo (b : RankInterval) := b.k * b.hi / (b.hi - 1)
def muHi (b : RankInterval) := b.k * b.lo / (b.lo - 1)
def numerator (b : RankInterval) (i : ℕ) : ℚ :=
  i.choose b.k - b.w * i.choose (b.k-1) - (1-b.w) * i.choose (b.k+1)
def upper (b : RankInterval) (i : ℕ) :=
  max (b.d * (i-b.muLo)) (b.d * (i-b.muHi)) +
    b.e * (b.A*b.muHi - (max 0 (max (b.muLo-i) (i-b.muHi)))^2)
def lower (b : RankInterval) (i : ℕ) :=
  b.numerator i / (if 0 ≤ b.numerator i then b.hi else b.lo)^i
def tailLower (b : RankInterval) (i : ℕ) : ℚ :=
  -((i.choose (b.k-1) : ℚ) + i.choose (b.k+1)) / b.lo^i

def Valid (b : RankInterval) : Prop :=
  1 < b.lo ∧ b.lo ≤ b.hi ∧ 0 ≤ b.A ∧ 0 ≤ b.e ∧ 0 ≤ b.w ∧ b.w ≤ 1 ∧
  b.k+1 ≤ b.cut ∧ b.muHi ≤ b.cut ∧ b.d ≤ 2*b.e*(b.cut-b.muHi) ∧
  (b.cut+1 : ℚ) ≤ b.lo*(b.cut-b.k) ∧ b.upper b.cut < b.tailLower b.cut ∧
  ∀ i : Fin b.cut, b.upper i < b.lower i
instance (b : RankInterval) : Decidable b.Valid := by unfold Valid; infer_instance

end RankInterval
end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis

def rank1Boxes : List RankInterval :=
  [⟨1, 4/3, 29/20, 18/25, 3739461/25000000, 241737/2500000, 1, 11⟩,
   ⟨1, 29/20, 47/30, 18/25, 2763783/20000000, 13270707/100000000, 1, 8⟩,
   ⟨1, 47/30, 101/60, 18/25, 2502429/12500000, 2622749/20000000, 1, 7⟩,
   ⟨1, 101/60, 209/120, 18/25, 2915017/12500000, 12887347/100000000, 1, 7⟩,
   ⟨1, 209/120, 85/48, 18/25, 12330019/50000000, 12756821/100000000, 1, 7⟩,
   ⟨1, 85/48, 857/480, 18/25, 25266301/100000000, 12689013/100000000, 1, 6⟩,
   ⟨1, 857/480, 9/5, 18/25, 13449647/100000000, 516333/2500000, 1, 5⟩,
   ⟨1, 9/5, 19/10, 3/5, -19765393/100000000, 3652301/25000000, 0, 5⟩,
   ⟨1, 19/10, 2, 3/5, -116267/800000, 3287311/25000000, 0, 4⟩,
   ⟨1, 2, 43/20, 13/25, -9992337/100000000, 2903179/25000000, 0, 4⟩,
   ⟨1, 43/20, 23/10, 23/50, -1597407/25000000, 2019947/20000000, 0, 4⟩,
   ⟨1, 23/10, 49/20, 12/25, -1007303/25000000, 4432133/50000000, 0, 4⟩,
   ⟨1, 49/20, 13/5, 7/16, -488541/20000000, 122537/1562500, 0, 4⟩,
   ⟨1, 13/5, 10/3, 3/7, -22820693/100000000, 7006691/25000000, 0, 3⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rank1_boxes_valid : ∀ b ∈ rank1Boxes, RankInterval.Valid b := by
  decide +kernel

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis

def rank2Boxes : List RankInterval :=
  [⟨2, 4/3, 29/20, 18/25, 5463981/50000000, 5447681/100000000, 1, 19⟩,
   ⟨2, 29/20, 47/30, 18/25, 1082141/10000000, 4787247/100000000, 1, 15⟩,
   ⟨2, 47/30, 101/60, 18/25, 10274701/100000000, 475521/10000000, 1, 12⟩,
   ⟨2, 101/60, 9/5, 18/25, 2304167/25000000, 5085893/100000000, 1, 11⟩,
   ⟨2, 9/5, 37/20, 3/5, 9654929/100000000, 290297/6250000, 1, 10⟩,
   ⟨2, 37/20, 19/10, 3/5, 5649099/100000000, 716967/20000000, 79388327/100000000, 9⟩,
   ⟨2, 19/10, 39/20, 3/5, 6706739/100000000, 349079/10000000, 20914109/25000000, 9⟩,
   ⟨2, 39/20, 2, 3/5, 2609849/100000000, 4423881/100000000, 35412381/50000000, 8⟩,
   ⟨2, 2, 43/20, 13/25, -3094351/50000000, 1798069/50000000, 0, 7⟩,
   ⟨2, 43/20, 23/10, 23/50, -3441789/100000000, 680031/25000000, 0, 7⟩,
   ⟨2, 23/10, 49/20, 12/25, -952427/50000000, 2095339/100000000, 0, 7⟩,
   ⟨2, 49/20, 13/5, 7/16, -5779577/100000000, 571463/12500000, 0, 6⟩,
   ⟨2, 13/5, 10/3, 3/7, -2209281/100000000, 2969291/100000000, 0, 6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rank2_boxes_valid : ∀ b ∈ rank2Boxes, RankInterval.Valid b := by
  decide +kernel

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis

def rank3Boxes : List RankInterval :=
  [⟨3, 4/3, 29/20, 18/25, 3872129/25000000, 6544449/100000000, 1, 26⟩,
   ⟨3, 29/20, 47/30, 18/25, 11820673/100000000, 4503699/100000000, 1, 20⟩,
   ⟨3, 47/30, 101/60, 18/25, 9580131/100000000, 1752463/50000000, 1, 17⟩,
   ⟨3, 101/60, 209/120, 18/25, 8312887/100000000, 2756227/100000000, 1, 15⟩,
   ⟨3, 209/120, 9/5, 18/25, 7597197/100000000, 2649647/100000000, 1, 14⟩,
   ⟨3, 9/5, 37/20, 3/5, 906141/12500000, 72351/3125000, 1, 14⟩,
   ⟨3, 37/20, 19/10, 3/5, 6879401/100000000, 1019887/50000000, 1, 13⟩,
   ⟨3, 19/10, 39/20, 3/5, 21437/781250, 844947/50000000, 148369/200000, 12⟩,
   ⟨3, 39/20, 2, 3/5, -45601/12500000, 4291/390625, 20619907/50000000, 12⟩,
   ⟨3, 2, 83/40, 13/25, -2094959/100000000, 1520087/100000000, 39617/125000, 10⟩,
   ⟨3, 83/40, 43/20, 13/25, -84151/2500000, 351617/25000000, 0, 10⟩,
   ⟨3, 43/20, 23/10, 23/50, -391063/20000000, 51511/5000000, 0, 10⟩,
   ⟨3, 23/10, 49/20, 12/25, -358809/12500000, 377277/25000000, 0, 8⟩,
   ⟨3, 49/20, 13/5, 7/16, -345167/20000000, 285377/25000000, 0, 8⟩,
   ⟨3, 13/5, 10/3, 3/7, -9653/2500000, 270961/50000000, 0, 8⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rank3_boxes_valid : ∀ b ∈ rank3Boxes, RankInterval.Valid b := by
  decide +kernel

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis

def lowRankTable (k : ℕ) : List RankInterval :=
  match k with
  | 1 => rank1Boxes
  | 2 => rank2Boxes
  | 3 => rank3Boxes
  | _ => []

private def chain (k : ℕ) (endpt : ℚ) : ℚ → List RankInterval → Bool
  | left, [] => decide (left = endpt)
  | left, b :: bs => decide (b.k = k ∧ left = b.lo ∧ b.lo ≤ b.hi) &&
      chain k endpt b.hi bs

private theorem covered {k : ℕ} {q : ℚ} (bs : List RankInterval) {l : ℚ} {t : ℝ}
    (ok : chain k q l bs) (lo : (l:ℝ) ≤ t) (hi : t ≤ q) (hne : bs ≠ []) :
    ∃ b ∈ bs, b.k = k ∧ (b.lo:ℝ) ≤ t ∧ t ≤ b.hi := by
  induction bs generalizing l with
  | nil => contradiction
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨rk,rfl,_⟩,tail⟩ := ok
    by_cases h : t ≤ b.hi
    · exact ⟨b,List.mem_cons_self,rk,lo,h⟩
    · cases bs with
      | nil =>
        simp [chain] at tail
        exact (h (tail ▸ hi)).elim
      | cons c cs =>
        obtain ⟨v,hv,hk,hlo,hhi⟩ := ih tail (le_of_not_ge h) (by simp)
        exact ⟨v,List.mem_cons_of_mem _ hv,hk,hlo,hhi⟩

theorem rank_boxes_cover {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ} (lo : 4/3 ≤ t) (hi : t ≤ 10/3) :
    ∃ b ∈ lowRankTable k, b.Valid ∧ b.k = k ∧ (b.lo:ℝ) ≤ t ∧ t ≤ b.hi := by
  have ok : chain k (10/3) (4/3) (lowRankTable k) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide +kernel
  have ne : lowRankTable k ≠ [] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  obtain ⟨b,hb,br,lh,rh⟩ := covered (t := t) (lowRankTable k) ok (by simpa using lo) (by simpa using hi) ne
  refine ⟨b,hb,?_,br,lh,rh⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact rank1_boxes_valid b hb
  · exact rank2_boxes_valid b hb
  · exact rank3_boxes_valid b hb

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
namespace RankInterval

private theorem quadratic_upper (b : RankInterval) {i : ℕ} {μ : ℝ}
    (hm : (b.muLo : ℝ) ≤ μ) (hM : μ ≤ b.muHi) (he : 0 ≤ b.e) (hA : 0 ≤ b.A) :
    (b.d : ℝ)*(i-μ) + b.e*(b.A*μ-(i-μ)^2) ≤ (b.upper i : ℝ) := by
  unfold upper
  push_cast
  have hd : (b.d : ℝ)*(i-μ) ≤ max (b.d*(i-(b.muLo:ℝ))) (b.d*(i-(b.muHi:ℝ))) := by
    rcases le_total (0:ℝ) b.d with h | h
    · exact (mul_le_mul_of_nonneg_left (by linarith) h).trans (le_max_left ..)
    · exact (mul_le_mul_of_nonpos_left (by linarith) h).trans (le_max_right ..)
  have hdist : max 0 (max ((b.muLo:ℝ)-i) (i-(b.muHi:ℝ))) ≤ |(i:ℝ)-μ| := by
    apply max_le (abs_nonneg _)
    exact max_le (by linarith [neg_le_abs ((i:ℝ)-μ)]) (by linarith [le_abs_self ((i:ℝ)-μ)])
  have sq := pow_le_pow_left₀ (le_max_left 0 _) hdist 2
  rw [sq_abs] at sq
  apply add_le_add hd
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast he)
  exact sub_le_sub (mul_le_mul_of_nonneg_left hM (by exact_mod_cast hA)) sq

private theorem normalized_choose_step {l : ℚ} {i r : ℕ} (hl : 0 < l) (hr : r ≤ i)
    (ratio : (i+1 : ℚ) ≤ l*(i+1-r)) :
    ((i+1).choose r : ℚ) / l^(i+1) ≤ (i.choose r : ℚ) / l^i := by
  have eq := Nat.choose_mul_succ_eq i r
  have castEq : (i.choose r : ℚ)*(i+1) = ((i+1).choose r : ℚ)*(i+1-r) := by
    have eq' := congrArg (fun n : ℕ => (n : ℚ)) eq
    push_cast [Nat.cast_sub (by omega : r ≤ i+1)] at eq'
    exact eq'
  have pos : (0:ℚ) < i+1-r := by
    apply sub_pos.mpr
    exact_mod_cast (show r < i+1 by omega)
  rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hl _) hl) (pow_pos hl _)]
  have step : ((i+1).choose r : ℚ) ≤ i.choose r * l := by
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [← castEq]
    nlinarith only [mul_le_mul_of_nonneg_left ratio (by positivity : (0:ℚ) ≤ i.choose r)]
  convert mul_le_mul_of_nonneg_right step (pow_nonneg hl.le i) using 1; ring

theorem pointwise (b : RankInterval) (hv : b.Valid) {t : ℝ} (lo : (b.lo : ℝ) ≤ t)
    (hi : t ≤ b.hi) (i : ℕ) :
    let μ := b.k*t/(t-1)
    (b.numerator i : ℝ)/t^i >
      (b.d : ℝ)*(i-μ) + b.e*(b.A*μ-(i-μ)^2) := by
  rcases hv with ⟨hl,_,hA,he,hw,hw',hk,hcut,hd,hr,htail,hfinite⟩
  let μ := b.k*t/(t-1)
  change _ > b.d*(i-μ) + b.e*(b.A*μ-(i-μ)^2)
  have hl' : (1:ℝ) < b.lo := by exact_mod_cast hl
  have tp : 0 < t-1 := by linarith
  have lp : 0 < (b.lo:ℝ)-1 := by linarith
  have hp : 0 < (b.hi:ℝ)-1 := by linarith
  have hm : (b.muLo : ℝ) ≤ μ := by
    unfold muLo μ
    push_cast
    rw [div_le_div_iff₀ hp tp]
    nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ b.k)]
  have hM : μ ≤ b.muHi := by
    unfold muHi μ
    push_cast
    rw [div_le_div_iff₀ tp lp]
    nlinarith only [mul_le_mul_of_nonneg_left lo (by positivity : (0:ℝ) ≤ b.k)]
  have tl : 0 < t := by linarith
  have lpos : (0:ℝ) < b.lo := by linarith
  by_cases hc : i < b.cut
  · apply (quadratic_upper b hm hM he hA).trans_lt
    apply lt_of_lt_of_le (by exact_mod_cast hfinite ⟨i,hc⟩ : (b.upper i : ℝ) < b.lower i)
    unfold lower
    split
    next hn =>
      push_cast
      exact div_le_div_of_nonneg_left (by exact_mod_cast hn) (pow_pos tl _) (pow_le_pow_left₀ tl.le hi _)
    next hn =>
      push_cast
      rw [div_le_div_iff₀ (pow_pos lpos _) (pow_pos tl _)]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ lpos.le lo _) (by exact_mod_cast (le_of_not_ge hn))
  · have ci : b.cut ≤ i := by omega
    have cR : (b.cut:ℝ) ≤ i := by exact_mod_cast ci
    have cb : (b.muHi:ℝ) ≤ b.cut := by exact_mod_cast hcut
    have db : (b.d:ℝ) ≤ 2*b.e*(b.cut-(b.muHi:ℝ)) := by exact_mod_cast hd
    have eR : (0:ℝ) ≤ b.e := by exact_mod_cast he
    have dμ : (b.d:ℝ) ≤ b.e*((i:ℝ)+b.cut-2*μ) := by
      nlinarith only [db, mul_nonneg eR (sub_nonneg.mpr hM),mul_nonneg eR (sub_nonneg.mpr cR)]
    have qu := quadratic_upper (i := b.cut) b hm hM he hA
    have qi : (b.d:ℝ)*(i-μ)+b.e*(b.A*μ-(i-μ)^2) ≤ (b.upper b.cut : ℝ) := by
      nlinarith only [qu, mul_nonneg (sub_nonneg.mpr dμ) (sub_nonneg.mpr cR)]
    apply qi.trans_lt
    apply lt_of_lt_of_le (by exact_mod_cast htail : (b.upper b.cut : ℝ) < b.tailLower b.cut)
    have norm (r : ℕ) (hkr : r ≤ b.k+1) :
        (i.choose r : ℚ)/b.lo^i ≤ (b.cut.choose r : ℚ)/b.lo^b.cut := by
      clear hc cR dμ qi
      induction i, ci using Nat.le_induction with
      | base => rfl
      | succ j cj ih =>
        apply le_trans (normalized_choose_step (by linarith) (by omega) ?_) ih
        have jr : (b.cut:ℚ) ≤ j := by exact_mod_cast cj
        have kr : (r:ℚ) ≤ b.k+1 := by exact_mod_cast hkr
        nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr jr),
          mul_nonneg (by linarith : 0 ≤ b.lo) (sub_nonneg.mpr kr)]
    have tail : b.tailLower b.cut ≤ b.tailLower i := by
      unfold tailLower
      simp only [neg_div, add_div]
      linarith only [norm (b.k-1) (by omega),norm (b.k+1) le_rfl]
    apply (by exact_mod_cast tail : (b.tailLower b.cut : ℝ) ≤ b.tailLower i).trans
    unfold tailLower numerator
    push_cast
    have w0 : (0:ℝ) ≤ b.w := by exact_mod_cast hw
    have w1 : (b.w:ℝ) ≤ 1 := by exact_mod_cast hw'
    apply le_trans _ (div_le_div_of_nonneg_right (b := (i.choose b.k:ℝ) - b.w*i.choose (b.k-1) -
        (1-(b.w:ℝ))*i.choose (b.k+1)) (a := -((i.choose (b.k-1):ℝ)+i.choose (b.k+1))) ?_ (pow_nonneg tl.le i))
    · rw [div_le_div_iff₀ (pow_pos lpos _) (pow_pos tl _)]
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ lpos.le lo _) (neg_nonpos.mpr (by positivity))
    · nlinarith only [show (0:ℝ) ≤ i.choose b.k by positivity,
        mul_nonneg (sub_nonneg.mpr w1) (by positivity : (0:ℝ) ≤ i.choose (b.k-1)),
        mul_nonneg w0 (by positivity : (0:ℝ) ≤ i.choose (b.k+1))]

end RankInterval
end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open Polynomial FormalChemResearch.ZZ.Tilt

/-- Unnormalized first and centered rawSecond moments permit arbitrary real coefficients. -/
theorem box_shift_gap (b : RankInterval) (hv : b.Valid) (s : Finset ℕ) (a : ℕ → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hnz : ∃ i ∈ s, 0 < a i) {t : ℝ}
    (lo : (b.lo:ℝ) ≤ t) (hi : t ≤ b.hi) :
    let μ := b.k*t/(t-1)
    let m := fun i : ℕ => a i*t^i
    let coeff := fun k : ℕ => ∑ i ∈ s, a i*i.choose k
    (∑ i ∈ s, m i * i) = (∑ i ∈ s, m i)*μ →
    (∑ i ∈ s, m i*((i:ℝ)-μ)^2) ≤ (∑ i ∈ s, m i)*(b.A*μ) →
    coeff b.k > b.w*coeff (b.k-1)+(1-(b.w:ℝ))*coeff (b.k+1) := by
  dsimp only
  let μ := (b.k:ℝ)*t/(t-1)
  let m i := a i*t^i
  intro hmean hvar
  change (∑ i ∈ s, m i*i) = (∑ i ∈ s, m i)*μ at hmean
  change (∑ i ∈ s, m i*((i:ℝ)-μ)^2) ≤ (∑ i ∈ s, m i)*(b.A*μ) at hvar
  have epos : (0:ℝ) ≤ b.e := by exact_mod_cast hv.2.2.2.1
  have tp : 0 < t := by
    have hl : (1:ℝ) < b.lo := by exact_mod_cast hv.1
    linarith
  let rhs (i : ℕ) := (b.d:ℝ)*(i-μ)+b.e*(b.A*μ-((i:ℝ)-μ)^2)
  have point (i : ℕ) : rhs i < (b.numerator i:ℝ)/t^i := b.pointwise hv lo hi i
  have pos : ∑ i ∈ s, m i * rhs i < ∑ i ∈ s, a i*(b.numerator i:ℝ) := by
    have iden i : m i*((b.numerator i:ℝ)/t^i) = a i*b.numerator i := by
      dsimp [m]; field_simp
    apply Finset.sum_lt_sum
    · intro i hi
      rw [← iden]; exact mul_le_mul_of_nonneg_left (point i).le (mul_nonneg (hn i hi) (pow_nonneg tp.le _))
    · obtain ⟨i,hi,ha⟩ := hnz
      exact ⟨i,hi,iden i ▸ mul_lt_mul_of_pos_left (point i) (mul_pos ha (pow_pos tp _))⟩
  have rhsSum : ∑ i ∈ s, m i*rhs i = (b.d:ℝ)*((∑ i ∈ s, m i*i) - (∑ i ∈ s, m i)*μ) +
      b.e*((∑ i ∈ s, m i)*(b.A*μ)-(∑ i ∈ s, m i*((i:ℝ)-μ)^2)) := by
    simp only [Finset.sum_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp [rhs]; ring
  rw [rhsSum,hmean,sub_self,mul_zero,zero_add] at pos
  have strict := lt_of_le_of_lt (mul_nonneg epos (sub_nonneg.mpr hvar)) pos
  have expand : ∑ i ∈ s, a i*(b.numerator i:ℝ) =
      (∑ i ∈ s, a i*i.choose b.k) - (b.w:ℝ)*(∑ i ∈ s, a i*i.choose (b.k-1)) -
        (1-(b.w:ℝ))*(∑ i ∈ s, a i*i.choose (b.k+1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    unfold RankInterval.numerator; push_cast; ring
  rw [expand] at strict
  linarith

theorem low_rank_shift_gap (P : ℕ[X]) {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ}
    (lo : 4/3 ≤ t) (hi : t ≤ 10/3) (tune : (t-1)/t*expectation t P = k)
    (bound : ∀ b ∈ lowRankTable k, (b.lo:ℝ) ≤ t → t ≤ b.hi → dispersion t P ≤ b.A*expectation t P) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, let c := (P.comp (X+1)).coeff
      w*c (k-1)+(1-w)*c (k+1) < c k := by
  obtain ⟨b,mem,valid,rfl,bl,bh⟩ := rank_boxes_cover hk lo hi
  have tp : 0 < t := by linarith
  have ne : P ≠ 0 := by
    rintro rfl
    simp [expectation,first] at tune
    have hz : b.k = 0 := by exact_mod_cast tune.symm
    simp [hz] at hk
  have zp := partition_pos_of_ne_zero ne tp
  have mu : (b.k:ℝ)*t/(t-1) = expectation t P := by
    apply (div_eq_iff (by linarith : t-1 ≠ 0)).mpr
    field_simp at tune; linarith only [tune]
  have st := box_shift_gap b valid P.support (fun i => (P.coeff i:ℝ)) (fun _ _ => by positivity)
    (by obtain ⟨i,hi⟩ := support_nonempty.mpr ne
        exact ⟨i,hi,by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hi)⟩) bl bh
  dsimp only at st
  rw [mu] at st
  have firstEq : first t P = partition t P*expectation t P := by unfold expectation; field_simp
  have secEq := centered_sum P t zp.ne'
  specialize st (by simpa only [first_sum, partition_sum, tiltedMass] using firstEq)
    (by have h := secEq.trans_le (mul_le_mul_of_nonneg_left (bound b mem bl bh) zp.le)
        simpa only [partition_sum, tiltedMass] using h)
  refine ⟨b.w,⟨by exact_mod_cast valid.2.2.2.2.1, by exact_mod_cast valid.2.2.2.2.2.1⟩,?_⟩
  simp only [FormalChemResearch.ZZ.coeff_shift, Nat.cast_sum, Nat.cast_mul]
  exact st

end FormalChemResearch.ZZ.Analysis

namespace FormalChemResearch.ZZ.Analysis
open FormalChemResearch.ZZ.Tilt

private def rationalBands : List (ℚ × ℚ × ℚ) :=
  [(1,9/5,18/25),(9/5,2,3/5),(2,43/20,13/25),(43/20,23/10,23/50),
   (23/10,49/20,12/25),(49/20,13/5,7/16),(13/5,10/3,3/7)]

private def fits (b : RankInterval) := rationalBands.any (fun (l,h,A) =>
  decide (l ≤ b.lo ∧ b.hi ≤ h ∧ A = b.A))

private theorem fits_all {k : ℕ} (hk : k ∈ [1,2,3]) : ∀ b ∈ lowRankTable k, fits b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl <;> decide +kernel

theorem box_band {k : ℕ} (hk : k ∈ [1,2,3]) {b : RankInterval} (hb : b ∈ lowRankTable k)
    {t : ℝ} (hl : (b.lo:ℝ) ≤ t) (hr : t ≤ b.hi) : inBand t b.A := by
  obtain ⟨⟨l,h,A⟩,mem,ok⟩ := List.any_eq_true.mp (fits_all hk b hb)
  simp only [decide_eq_true_eq] at ok
  obtain ⟨ll,rr,eq⟩ := ok
  have L := (by exact_mod_cast ll : (l:ℝ) ≤ b.lo).trans hl
  have H := hr.trans (by exact_mod_cast rr : (b.hi:ℝ) ≤ h)
  rw [← eq]
  simp only [rationalBands,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  unfold inBand
  rcases mem with m|m|m|m|m|m|m <;> obtain ⟨rfl,rfl,rfl⟩ := m <;>
    norm_num at L H ⊢ <;> tauto

end FormalChemResearch.ZZ.Analysis
