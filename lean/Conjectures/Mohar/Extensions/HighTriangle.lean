import Batteries.Tactic.OpenPrivate
import Conjectures.Mohar.General.ReflectiveChecker
import Conjectures.Mohar.Extensions.NonProjectivePlaneGaps

open Polynomial
namespace MoharGeneral.Reflective
open private realDual Index polynomials weight rNet pEval checkLocal localLower localLower_sound
  checkPacket checkCover packet_properties from Conjectures.Mohar.General.ReflectiveChecker
open private lower_median_gt_of_tail_count from Conjectures.Mohar.Extensions.NonProjectivePlaneGaps

set_option maxHeartbeats 1200000

private def packetCut (c : CertData) (i : Index c) : Bool :=
  let p := c.packets[i]
  let skip := fun j => decide (j = i)
  let data := fun k : Fin p.roots.length => ⟨false, p.logs[k.val]?.getD []⟩
  decide (0 ≤ sumFin p.roots.length (fun k =>
    localLower c p.roots[k] (data k) skip 0 - if p.roots[k].left ≤ c.split then 1 else 0))

/-- The ordinary checker handles the logarithms, with the unit penalty
for the closed tail applied separately, including on every root packet. -/
def checkHigh (c : CertData) (m : ℚ) : Bool :=
  let u := c.dual
  decide (u.h = 0 ∧ u.j = 0 ∧ 0 ≤ u.c ∧ 0 ≤ u.e ∧ 0 ≤ u.g ∧
    u.objective c.degree - u.g*m < 1/2 ∧ -(c.degree:ℚ) < c.split) &&
  allFin c.packets.length (fun i => decide (0 ≤ weight c i)) &&
  allFin c.packets.length (fun i =>
    allFin c.packets.length (fun j => decide (i < j → c.packets[i].coeffs ≠ c.packets[j].coeffs))) &&
  allFin c.packets.length (checkPacket c) &&
  allFin c.packets.length (packetCut c) &&
  checkCover c (-1) c.split (-(c.degree:ℚ)) c.left &&
  checkCover c 0 c.degree c.split c.right

private noncomputable def cutNet (c : CertData) (x : ℝ) :=
  rNet c x - if x ≤ (c.split:ℝ) then 1 else 0

private theorem zero_phi (c : CertData) (hh : c.dual.h = 0) (x : ℝ) :
    (realDual c.dual).q c.degree x + ((0 : ℚ) : ℝ) ≤ (realDual c.dual).phi c.degree x := by
  simp [Dual.phi, realDual, hh]

private theorem cover (c : CertData) (hh : c.dual.h = 0)
    (hw : ∀ i, 0 ≤ weight c i) (off r : ℚ) (ls : List Leaf) (l : ℚ)
    (h : checkCover c off r l ls = true) {x : ℝ} (hl : (l:ℝ) < (r:ℝ) ∨ ls ≠ [])
    (hx : x ∈ Set.Icc (l:ℝ) (r:ℝ)) (hne : ∀ i, pEval c i x ≠ 0) :
    0 ≤ rNet c x + (off:ℝ) := by
  induction ls generalizing l with
  | nil =>
    have h' : l = r := of_decide_eq_true h
    simp [h'] at hl
  | cons leaf rest ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hle, hc⟩, hlow⟩, hr⟩ := h
    by_cases hb : x ≤ (leaf.right:ℝ)
    · let b : Box := ⟨l,leaf.right⟩
      have hloc := localLower_sound c b leaf.proofData (fun _ => false) 0
        ⟨hx.1,hb⟩ hw hc (fun _ e => by simp at e) (fun i _ => hne i) (zero_phi c hh x)
      have he : 0 ≤ localLower c b leaf.proofData (fun _ => false) 0 + off := by
        change 0 ≤ localLower c b leaf.proofData (fun _ => false) off at hlow
        unfold localLower at *
        linarith
      have he' := (Rat.cast_nonneg (K := ℝ)).mpr he
      rw [Rat.cast_add] at he'
      linarith
    exact ih _ hr (Or.inl ((lt_of_not_ge hb).trans_le hx.2)) ⟨(lt_of_not_ge hb).le,hx.2⟩

theorem high_sound (c : CertData) (m : ℚ) (h : checkHigh c m = true)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ c.degree)
    (hm : (m:ℝ)*Fintype.card V ≤ ∑ i, eigenvalue G i ^ 3) :
    (c.split:ℝ) < (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  classical
  simp only [checkHigh, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hs,hw⟩,hdist⟩,hpack⟩,hcut⟩,hleft⟩,hright⟩ := h
  simp only [allFin_true, decide_eq_true_eq] at hs hw hdist
  obtain ⟨hh,hj,hc,he,hg,hobj,hspl⟩ := hs
  have hpos (i : Index c) : 0 < (polynomials c i).natDegree := by
    obtain ⟨_, _, _, hp, _⟩ := packet_properties c hpack i
    exact hp
  have hmon (i : Index c) : (polynomials c i).Monic := monic_monicPoly _
  have hir (i : Index c) : Irreducible ((polynomials c i).map (Int.castRingHom ℚ)) := by
    obtain ⟨_, _, _, _, hi⟩ := packet_properties c hpack i
    exact hi
  have hinj : Function.Injective (polynomials c) := by
    intro i j hij
    have heq := monicPoly_injective hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hdist i j h heq).elim
    · exact h
    · exact (hdist j i h heq.symm).elim
  have hcontinuous (x : ℝ) (hx : |x| ≤ (c.degree : ℝ)) (hne : ∀ i, pEval c i x ≠ 0) :
      0 ≤ cutNet c x := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    unfold cutNet
    split
    · rename_i hle
      have hl' : ((-(c.degree:ℚ)):ℝ) < c.split := by exact_mod_cast hspl
      have h := cover c hh hw _ _ _ _ hleft (Or.inl hl')
        ⟨by simpa using hl,hle⟩ hne
      simpa [sub_eq_add_neg] using h
    · rename_i hgt
      have hr' : x ≤ ((c.degree:ℚ):ℝ) := by simpa
      have h := cover c hh hw _ _ _ _ hright (Or.inl ((not_le.mp hgt).trans_le hr'))
        ⟨(not_le.mp hgt).le,hr'⟩ hne
      simpa using h
  have hpacket (i : Index c) : 0 ≤ ((realPoly c.packets[i].coeffs).roots.map (cutNet c)).sum := by
    obtain ⟨xs, hxs, hr, _, _⟩ := packet_properties c hpack i
    let p := c.packets[i]
    let skip : Index c → Bool := fun j => decide (j = i)
    let data (k : Fin p.roots.length) : LocalData := ⟨false, p.logs[k.val]?.getD []⟩
    let low (k : Fin p.roots.length) : ℚ :=
      localLower c p.roots[k] (data k) skip 0 - if p.roots[k].left ≤ c.split then 1 else 0
    have hhpack := allFin_true.mp hpack i
    simp only [checkPacket, Bool.and_eq_true, decide_eq_true_eq, allFin_true] at hhpack
    obtain ⟨⟨_, hloc⟩,_⟩ := hhpack
    have hlow := allFin_true.mp hcut i
    simp only [packetCut, decide_eq_true_eq, sumFin_eq] at hlow
    change 0 ≤ ∑ k, low k at hlow
    have hcast : (0 : ℝ) ≤ ∑ k, (low k : ℝ) := by
      rw [← Rat.cast_sum]
      exact_mod_cast hlow
    rw [hr, Multiset.map_map]
    change 0 ≤ ∑ k, cutNet c (xs k)
    refine hcast.trans (Finset.sum_le_sum fun k _ => ?_)
    have hz : pEval c i (xs k) = 0 := by
      apply (mem_roots ((hmon i).map (Int.castRingHom ℝ)).ne_zero).mp
      change xs k ∈ (realPoly c.packets[i].coeffs).roots
      rw [hr]
      exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
    have hloc' := localLower_sound c p.roots[k] (data k) skip 0 (hxs k) hw (hloc k)
      (fun j hj => by have heq : j = i := of_decide_eq_true hj; rwa [heq])
      (fun j hj => pR_no_common_root (polynomials c) hmon hir hinj
        (show i ≠ j from fun eq => by simp [skip, eq] at hj) hz) (zero_phi c hh _)
    unfold low cutNet
    rw [Rat.cast_sub]
    apply sub_le_sub hloc'
    split_ifs with hx he <;> norm_num
    exact (not_le.mp (show ¬ (p.roots[k].left:ℝ) ≤ c.split by exact_mod_cast he)).not_ge
      ((hxs k).1.trans hx)
  let f := (G.adjMatrix ℤ).charpoly
  have hsplit : (f.map (Int.castRingHom ℝ)).Splits := int_charpoly_map G |>.symm ▸ (adjHermitian G).splits_charpoly
  have hr := charpoly_roots_eq_eigenvalues G
  have hb : ∀ x ∈ (f.map (Int.castRingHom ℝ)).roots, |x| ≤ (c.degree:ℝ) := by
    intro x hx
    rw [hr] at hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_eigenvalue_le G hdeg v
  have hn := sum_net_nonneg (polynomials c) hmon hir c.degree (cutNet c) hpos f
    (Matrix.charpoly_monic _) hsplit hb hcontinuous hpacket
  rw [hr, Multiset.map_map] at hn
  change 0 ≤ ∑ v, cutNet c (eigenvalue G v) at hn
  have hlogs : 0 ≤ ∑ i, (weight c i : ℝ) *
      (∑ v, Real.log (((polynomials c i).map (Int.castRingHom ℝ)).eval (eigenvalue G v))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hw i)
      (sum_eigenvalue_logs_nonneg (polynomials c) hmon hir G hpos i)
  simp only [cutNet, rNet, net, Finset.sum_sub_distrib] at hn
  rw [Finset.sum_comm] at hn
  simp only [← Finset.mul_sum] at hn
  have hsum : (∑ v, if eigenvalue G v ≤ (c.split:ℝ) then (1:ℝ) else 0) ≤
      ∑ v, (realDual c.dual).phi c.degree (eigenvalue G v) := by linarith
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  simp only [Dual.phi, Dual.q, realDual, hj, hh, Rat.cast_zero, ite_self, zero_mul, add_zero,
    sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_eigenvalue, mul_zero] at hsum
  have h2 := mul_le_mul_of_nonneg_left (sum_eigenvalue_sq_le G hdeg)
    (by exact_mod_cast hc : 0 ≤ (c.dual.c:ℝ))
  have h4 := mul_le_mul_of_nonneg_left (sum_eigenvalue_moment_bound G c.degree)
    (by exact_mod_cast he : 0 ≤ (c.dual.e:ℝ))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  have h3 := mul_le_mul_of_nonneg_left hm (by exact_mod_cast hg : 0 ≤ (c.dual.g:ℝ))
  have ho := Rat.cast_lt (K := ℝ) |>.mpr hobj
  simp [Dual.objective, hj, hh] at ho
  have hmul := mul_lt_mul_of_pos_right ho (show 0 < (Fintype.card V:ℝ) by positivity)
  apply lower_median_gt_of_tail_count
  rw [Fintype.card_subtype]
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  linarith only [hmul,h2,h3,h4,hsum]

end MoharGeneral.Reflective
