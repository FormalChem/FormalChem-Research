import Conjectures.Mohar.Extensions.LaplacianBound

namespace MoharGeneral.Laplacian
open Finset hiding diag
open scoped Classical
open private symm nn diag row common bs br energy_nn bound full regular_neighbor plane cost_eq
  from Conjectures.Mohar.Extensions.LaplacianBound
open private twoWalk twoWalk_excess_nonneg sum_fourth_excess
  from Conjectures.Mohar.General.GraphMoments
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def supp (v : V) := univ.filter fun u => 0 < W G v u
private def Far (d : ℕ) (v : V) := R G v = (d:ℤ)^2 ∧ ∀ u ∈ supp G v, R G u = (d:ℤ)^2
private def Bad (v : V) := ∃ u, u ≠ v ∧ 2 ≤ W G v u
private def Closed (v : V) := ∀ u ∈ supp G v, supp G u ⊆ supp G v
private def Exceptional (d : ℕ) (v : V) := Far G d v ∧ ¬ Bad G v ∧ Closed G v

private theorem mem (u v : V) : u ∈ supp G v ↔ 0 < W G v u := by simp [supp]

private theorem via (v u : V) (hu : u ∈ supp G v) : ∃ z, G.Adj v z ∧ G.Adj u z := by
  by_contra! h
  have hzero : W G v u = 0 := by
    rw [W, pow_two, G.adjMatrix_mul_apply]
    exact sum_eq_zero fun z hz => by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm z u, h z ((G.mem_neighborFinset _ _).mp hz)]
  exact ((mem G u v).mp hu).ne' hzero

private def ball (z : V) :=
  insert z ((G.neighborFinset z).biUnion fun u =>
    insert u (((G.neighborFinset u).erase z).biUnion fun w =>
      insert w ((G.neighborFinset w).erase u)))

private theorem in_ball {z u w v : V} (hzu : G.Adj z u) (huw : G.Adj u w)
    (hwv : v = w ∨ G.Adj w v) : v ∈ ball G z := by
  by_cases hv : v = z
  · exact mem_insert.mpr (Or.inl hv)
  have adj {a : V} (ha : G.Adj z a) : a ∈ ball G z :=
    mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨a, (G.mem_neighborFinset _ _).mpr ha,
      mem_insert_self ..⟩))
  by_cases hw : w = z
  · rcases hwv with rfl|he
    · exact (hv hw).elim
    exact adj (hw ▸ he)
  refine mem_insert.mpr (Or.inr (mem_biUnion.mpr
    ⟨u, (G.mem_neighborFinset _ _).mpr hzu, mem_insert.mpr ?_⟩))
  by_cases he : v = u
  · exact Or.inl he
  exact Or.inr (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hw,(G.mem_neighborFinset _ _).mpr huw⟩,
    mem_insert.mpr (hwv.imp_right fun h => mem_erase.mpr ⟨he,(G.mem_neighborFinset _ _).mpr h⟩)⟩)

variable {d : ℕ} (hd : 4 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
include hdeg

private theorem ball_bound (z : V) (hz : G.degree z < d) :
    (ball G z).card ≤ 1+(d-1)+(d-1)^2+(d-1)^3 := by
  let q := d-1
  have erase (a b : V) (h : G.Adj b a) : ((G.neighborFinset a).erase b).card ≤ q := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm), G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hdeg a) 1
  unfold ball
  refine (card_insert_le ..).trans ?_
  refine le_trans (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ (q*(q+1)+1) ?_) 1) ?_
  swap
  · rw [G.card_neighborFinset_eq_degree]
    have hz' : G.degree z ≤ q := by unfold q; omega
    refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ hz') 1).trans ?_
    unfold q; exact le_of_eq (by ring)
  intro u hu
  refine (card_insert_le ..).trans ?_
  apply Nat.add_le_add_right
  refine (card_biUnion_le_card_mul _ _ (q+1) ?_).trans
    (Nat.mul_le_mul_right _ (erase _ _ ((G.mem_neighborFinset _ _).mp hu)))
  intro w hw
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (erase _ _ ((G.mem_neighborFinset _ _).mp (mem_erase.mp hw).2)) 1)

private theorem deficient (v : V) (hv : R G v ≠ (d:ℤ)^2) :
    ∃ z, G.degree z < d ∧ (v = z ∨ G.Adj z v) := by
  by_contra! hh
  have h (u : V) (hu : u = v ∨ G.Adj u v) : G.degree u = d := by
    apply (hdeg u).eq_of_not_lt
    intro hl
    rcases hu with e|e
    · exact (hh u hl).1 e.symm
    exact (hh u hl).2 e
  apply hv
  rw [row, sum_congr rfl (fun u hu => congrArg (Nat.cast : ℕ → ℤ)
    (h u (Or.inr ((G.mem_neighborFinset _ _).mp hu).symm))), sum_const,
    G.card_neighborFinset_eq_degree, h v (Or.inl rfl), nsmul_eq_mul, pow_two]

include hd in
private theorem near_count :
    ((univ.filter fun v => ¬ Far G d v).card : ℝ) ≤
      (1+((d:ℝ)-1)+(d-1:ℝ)^2+(d-1:ℝ)^3) *
        ((d:ℝ)*Fintype.card V - ∑ i, eigenvalue G i ^ 2) := by
  classical
  let Z := univ.filter fun z => G.degree z < d
  have cover : (univ.filter fun v => ¬ Far G d v) ⊆ Z.biUnion (ball G) := by
    intro v hv
    have hf := (mem_filter.mp hv).2
    by_cases hr : R G v = (d:ℤ)^2
    · have : ¬ ∀ u ∈ supp G v, R G u = (d:ℤ)^2 := fun h => hf ⟨hr,h⟩
      push Not at this
      obtain ⟨u,hu,he⟩ := this
      obtain ⟨z,hz,hzu⟩ := deficient G hdeg u he
      obtain ⟨w,hvw,huw⟩ := via G v u hu
      refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩, ?_⟩
      rcases hzu with rfl|e
      · exact in_ball G huw hvw.symm (Or.inl rfl)
      exact in_ball G e huw (Or.inr hvw.symm)
    obtain ⟨z,hz,hzv⟩ := deficient G hdeg v hr
    refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩, mem_insert.mpr ?_⟩
    exact hzv.imp_right fun h => mem_biUnion.mpr
      ⟨v,(G.mem_neighborFinset _ _).mpr h,mem_insert_self ..⟩
  have hn := (card_le_card cover).trans (card_biUnion_le_card_mul Z (ball G)
    (1+(d-1)+(d-1)^2+(d-1)^3) (fun z hz => ball_bound G hdeg z (mem_filter.mp hz).2))
  have hz : (Z.card : ℝ) ≤ (d:ℝ)*Fintype.card V - ∑ i, eigenvalue G i ^ 2 := by
    have hh := sum_le_sum (s := univ) (f := fun z => if z ∈ Z then (1:ℝ) else 0)
      (g := fun z => (d:ℝ)-G.degree z) (by
        intro z _
        split
        · rename_i he
          rw [le_sub_iff_add_le, add_comm]
          exact_mod_cast (show G.degree z + 1 ≤ d from (mem_filter.mp he).2)
        · exact sub_nonneg.mpr (by exact_mod_cast hdeg z))
    rw [sum_eigenvalue_sq]
    simpa [sum_sub_distrib, mul_comm] using hh
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hn
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hcast
  refine hcast.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hz (by
    have hpos : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega))
    positivity)

private theorem bad_count :
    2*((univ.filter (Bad G)).card : ℝ) ≤ fourthSlack G d := by
  classical
  have ex (v : V) : (if Bad G v then (2:ℝ) else 0) ≤
      ∑ w ∈ univ.erase v, (twoWalk G v w ^ 2 - twoWalk G v w) := by
    split
    · rename_i h
      obtain ⟨u,hne,hu⟩ := h
      have he : (W G v u : ℝ) = twoWalk G v u := by
        unfold W twoWalk
        rw [← pow_two, SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
          SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Int.cast_natCast]
      have ht : 2 ≤ twoWalk G v u := by rw [← he]; exact_mod_cast hu
      refine le_trans ?_ (single_le_sum (f := fun w => twoWalk G v w ^ 2 - twoWalk G v w)
        (fun w _ => twoWalk_excess_nonneg G v w) (mem_erase.mpr ⟨hne,mem_univ u⟩))
      nlinarith
    exact sum_nonneg fun w _ => twoWalk_excess_nonneg G v w
  have h := sum_le_sum (s := univ) fun v _ => ex v
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have hh (v : V) : 0 ≤ 2*(d:ℝ)*(d-1) - (4*(d:ℝ)-3)*G.degree v +
      (2*(G.degree v : ℝ)^2-G.degree v) := by
    rcases (hdeg v).eq_or_lt with he|he
    · rw [he]; exact le_of_eq (by ring)
    have ht : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast he
    nlinarith
  have hs := sum_nonneg (s := univ) fun v _ => hh v
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [fourthSlack, sum_fourth_excess, sum_eigenvalue_sq]
  simp only [sum_sub_distrib, ← mul_sum] at h ⊢
  linarith

include hd

private theorem cut_lower (v : V) (hf : Far G d v) (ho : ¬Closed G v) :
    2*((d:ℤ)-1) ≤ ∑ u ∈ supp G v, ∑ w ∈ (supp G v)ᶜ, W G u w := by
  let S := supp G v
  let A := G.adjMatrix ℤ
  let k (z : V) := ∑ u ∈ S, A z u
  have ha (z u : V) : 0 ≤ A z u := by simp only [A, SimpleGraph.adjMatrix_apply]; split <;> simp
  have hn (z : V) : 0 ≤ k z := sum_nonneg fun _ _ => ha _ _
  have ht (z : V) : ∑ u, A z u = (G.degree z:ℤ) := by
    simpa [Matrix.mulVec, dotProduct, A] using
      G.adjMatrix_mulVec_const_apply (α := ℤ) (a := 1) (v := z)
  have hreg (z : V) (hz : 0 < k z) : G.degree z = d := by
    by_contra h
    have hzero : k z = 0 := by
      apply sum_eq_zero
      intro u hu
      have ne : ¬ G.Adj z u := fun e => h (regular_neighbor G hd hdeg u (hf.2 u hu) z e.symm)
      simp [A, SimpleGraph.adjMatrix_apply, ne]
    omega
  have hk (z : V) : k z ≤ d := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => ha z i)).trans ?_
    rw [ht]; exact_mod_cast hdeg z
  have hsym (z u : V) : A z u = A u z := (G.isSymm_adjMatrix (α := ℤ)).apply _ _
  have hdvd : (d:ℤ) ∣ ∑ z, k z := by
    unfold k
    erw [sum_comm]
    have he (u : V) (hu : u ∈ S) : ∑ z, A z u = (d:ℤ) := by
      simp_rw [fun z => hsym z u, ht, full G hd hdeg u (by rw [hf.2 u hu]; omega)]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
    exact dvd_mul_left _ _
  have hcut : ∑ u ∈ S, ∑ w ∈ Sᶜ, W G u w = ∑ z, k z * (d-k z) := by
    have hw (u w : V) : W G u w = ∑ z, A z u * A z w := by
      rw [W, pow_two, Matrix.mul_apply]
      exact sum_congr rfl fun z _ => congrArg (· * A z w) (hsym u z)
    simp_rw [hw, sum_comm (s := Sᶜ), ← mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul]
    change k z * _ = _
    rcases (hn z).eq_or_lt with e|e
    · rw [← e, zero_mul, zero_mul]
    have hh := sum_add_sum_compl S (A z)
    rw [ht, hreg z e] at hh
    exact congrArg (k z * ·) (eq_sub_of_add_eq' hh)
  have hp : 0 < ∑ z, k z * (d-k z) := by
    rw [← hcut]
    unfold Closed at ho
    push Not at ho
    obtain ⟨u,hu,hsub⟩ := ho
    obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp hsub
    exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => nn G _ _)
      ⟨u,hu,sum_pos' (fun _ _ => nn G _ _) ⟨w,mem_compl.mpr hw',(mem G w u).mp hw⟩⟩
  have pos (z : V) : 0 ≤ k z * (d-k z) := mul_nonneg (hn z) (sub_nonneg.mpr (hk z))
  have mix (z : V) (hz : 0 < k z * (d-k z)) : 0 < k z ∧ k z < d ∧
      (d:ℤ)-1 ≤ k z * (d-k z) := by
    have h1 := pos_of_mul_pos_left hz (sub_nonneg.mpr (hk z))
    have h2 := pos_of_mul_pos_right hz (hn z)
    refine ⟨h1,by omega,?_⟩
    nlinarith [mul_nonneg (show 0 ≤ k z-1 by omega) (show 0 ≤ (d:ℤ)-k z-1 by omega)]
  obtain ⟨z,hz⟩ : ∃ z, 0 < k z * (d-k z) := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun z _ => h z)
  have hex : ∃ y ∈ univ.erase z, 0 < k y * (d-k y) := by
    by_contra! h
    have hh : (d:ℤ) ∣ ∑ y ∈ univ.erase z, k y := by
      apply dvd_sum
      intro y hy
      have he : k y * (d-k y) = 0 := le_antisymm (h y hy) (pos y)
      rcases mul_eq_zero.mp he with e|e
      · rw [e]; exact dvd_zero _
      rw [← sub_eq_zero.mp e]
    rw [← sum_erase_add _ _ (mem_univ z)] at hdvd
    have hdz := (dvd_add_right hh).mp hdvd
    exact (mix z hz).2.1.not_ge (Int.le_of_dvd (mix z hz).1 hdz)
  obtain ⟨y,hy,hy'⟩ := hex
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => k i * (d-k i))
    (subset_univ ({y,z} : Finset V)) (fun i _ _ => pos i)
  rw [sum_pair (mem_erase.mp hy).1] at hh
  rw [hcut]
  linarith [(mix z hz).2.2, (mix y hy').2.2]

private theorem self_mem (v : V) (h : R G v = (d:ℤ)^2) : v ∈ supp G v := by
  rw [mem, diag, full G hd hdeg v (by omega)]; omega

private theorem open_lower (v : V) (hf : Far G d v) (ho : ¬ Closed G v) :
    4*((d:ℤ)-1) ≤ ∑ u, E G d v u := by
  have hc := cut_lower G hd hdeg v hf ho
  refine le_trans (b := 2 * ∑ u ∈ supp G v, ∑ w ∈ (supp G v)ᶜ, W G u w) (by linarith) ?_
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => energy_nn G d v i)
  intro u hu
  have h1 : 1 ≤ W G v u := (mem G u v).mp hu
  have hnorm : 0 ≤ normSq (B G d v - B G d u) := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := normSq (B G d v - B G d u)) ?_
    (by unfold E; nlinarith)
  have hdiff : ∑ w, (B G d v w - B G d u w) = 0 := by
    rw [sum_sub_distrib, br, br, hf.1, hf.2 u hu, sub_self]
  rw [← sub_zero (normSq _), ← hdiff, normSq, ← sum_sub_distrib,
    mul_sum]
  rw [← show univ.filter (fun w => w ∈ (supp G v)ᶜ) = (supp G v)ᶜ by ext; simp, sum_filter]
  apply sum_le_sum
  intro w _
  rw [Pi.sub_apply]
  split
  · rename_i hw
    have hv : v ≠ w := fun e => mem_compl.mp hw (e ▸ self_mem G hd hdeg v hf.1)
    have hne : u ≠ w := fun e => mem_compl.mp hw (e ▸ hu)
    have hz : W G v w = 0 := le_antisymm (not_lt.mp fun h =>
      mem_compl.mp hw ((mem G w v).mpr h)) (nn G _ _)
    simp only [B, ite_eq_right hv, ite_eq_right hne, hz]
    have := nn G u w
    nlinarith
  nlinarith [sq_nonneg (2*(B G d v w - B G d u w)-1)]

omit hd hdeg in
private theorem row_sum (v : V) (h : R G v = (d:ℤ)^2) :
    ∑ i, B G d v i = 1 + (d:ℤ)*(d-1) := by rw [br, h]; ring

private theorem indicator (v : V) (h : R G v = (d:ℤ)^2) (hb : ¬ Bad G v) (u : V) :
    B G d v u = if u ∈ supp G v then 1 else 0 := by
  by_cases e : v = u
  · subst u
    rw [B, diag, full G hd hdeg v (by omega),
      ite_eq_left (self_mem G hd hdeg v h), ite_eq_left rfl]; omega
  have hh : ¬2 ≤ W G v u := fun h => hb ⟨u,Ne.symm e,h⟩
  rw [B, ite_eq_right e, sub_zero]; simp only [mem]
  have := nn G v u
  split <;> omega

private theorem size (v : V) (hv : Exceptional G d v) :
    ((supp G v).card:ℤ) = 1 + (d:ℤ)*(d-1) := by
  have hh := row_sum G v hv.1.1
  simpa [indicator G hd hdeg v hv.1.1 hv.2.1] using hh

private theorem same (v : V) (hv : Exceptional G d v) (u : V) (hu : u ∈ supp G v)
    (hb : ¬Bad G u) : B G d v = B G d u := by
  have he : supp G u = supp G v := by
    apply eq_of_subset_of_card_le (hv.2.2 u hu)
    have hh := row_sum G u (hv.1.2 u hu)
    simp [indicator G hd hdeg u (hv.1.2 u hu) hb] at hh
    exact_mod_cast ((size G hd hdeg v hv).trans hh.symm).le
  funext i
  rw [indicator G hd hdeg v hv.1.1 hv.2.1, indicator G hd hdeg u (hv.1.2 u hu) hb, he]

private theorem four_bad (hnp : ¬ HasProjectivePlane (d-1)) (v : V) (hv : Exceptional G d v) :
    4 ≤ ((supp G v).filter (Bad G)).card := by
  let S := supp G v
  let C (i j : V) := B G d i j - 1
  have cs (i j : V) : C i j = C j i := by unfold C; rw [bs G d i j]
  have cd (i : V) (hi : i ∈ S) : C i i = 0 := by
    unfold C
    rw [B, diag, full G hd hdeg i (by rw [hv.1.2 i hi]; omega), ite_eq_left rfl]; omega
  have cz (i : V) (hi : i ∈ S) : ∑ j ∈ S, C i j = 0 := by
    have hout (j : V) (_ : j ∈ univ) (hj : j ∉ S) : B G d i j = 0 := by
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      have h0 : W G i j = 0 := le_antisymm (not_lt.mp fun h =>
        hj (hv.2.2 i hi ((mem G j i).mpr h))) (nn G _ _)
      simp [B,hne,h0]
    unfold C
    rw [sum_sub_distrib, sum_subset (subset_univ S) hout, row_sum G i (hv.1.2 i hi),
      sum_const, nsmul_eq_mul, mul_one, ← size G hd hdeg v hv]; exact sub_self _
  have bad (i j : V) (hi : i ∈ S) (hj : j ∈ S) (h : C i j ≠ 0) : Bad G i := by
    by_contra hn
    apply h
    unfold C
    rw [← same G hd hdeg v hv i hi hn, indicator G hd hdeg v hv.1.1 hv.2.1,
      ite_eq_left hj, sub_self]
  obtain ⟨a,ha,hba⟩ : ∃ a ∈ S, Bad G a := by
    by_contra! h
    apply hnp (plane G hd hdeg v hv.1.1 ?_)
    have hz : ∑ u, E G d v u = 0 := by
      apply sum_eq_zero
      intro u _
      by_cases hu : u ∈ S
      · rw [E, same G hd hdeg v hv u hu (h u hu), sub_self]; simp [normSq]
      have hz : W G v u = 0 := le_antisymm (not_lt.mp fun he =>
        hu ((mem G u v).mpr he)) (nn G _ _)
      simp [E,hz]
    omega
  obtain ⟨b,hba',hbw⟩ := hba
  have hb := hv.2.2 a ha ((mem G b a).mpr (by omega))
  have hab : C a b ≠ 0 := by unfold C; rw [B, ite_eq_right (Ne.symm hba')]; omega
  let T := (S.erase a).erase b
  have sumT (f : V → ℤ) : ∑ i ∈ T, f i = (∑ i ∈ S, f i) - f a - f b := by
    have e := sum_erase_add (S.erase a) f (mem_erase.mpr ⟨hba',hb⟩)
    unfold T
    linarith [sum_erase_add S f ha]
  have htot : ∑ i ∈ T, ∑ j ∈ T, C i j = 2 * C a b := by
    have hx (i : V) (hi : i ∈ T) : ∑ j ∈ T, C i j = 0 - C a i - C b i := by
      rw [sumT, cz i (mem_erase.mp (mem_erase.mp hi).2).2, cs i a, cs i b]
    rw [sum_congr rfl hx, sum_sub_distrib, sum_sub_distrib, sum_const_zero, sumT, sumT,
      cz a ha, cz b hb, cd a ha, cd b hb, cs b a]
    ring
  obtain ⟨i,hi,j,hj,hij⟩ : ∃ i ∈ T, ∃ j ∈ T, C i j ≠ 0 := by
    by_contra! he
    have hz : ∑ i ∈ T, ∑ j ∈ T, C i j = 0 := sum_eq_zero fun i hi =>
      sum_eq_zero fun j hj => he i hi j hj
    omega
  obtain ⟨hib,hia,his⟩ := show i ≠ b ∧ i ≠ a ∧ i ∈ S by simpa [T] using hi
  obtain ⟨hjb,hja,hjs⟩ := show j ≠ b ∧ j ≠ a ∧ j ∈ S by simpa [T] using hj
  have hne : i ≠ j := fun e => hij (e ▸ cd i his)
  have hh : ({i,j,b,a} : Finset V) ⊆ S.filter (Bad G) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨his,bad _ _ his hjs hij⟩
    · exact mem_filter.mpr ⟨hjs,bad _ _ hjs his (by rwa [cs])⟩
    · exact mem_filter.mpr ⟨hb,bad _ _ hb ha (by rwa [cs])⟩
    · exact mem_filter.mpr ⟨ha,bad _ _ ha hb hab⟩
  have hcard : ({i,j,b,a} : Finset V).card = 4 := by
    simp [hne,hib,hia,hjb,hja,hba']
  exact hcard ▸ card_le_card hh

private def Link (d : ℕ) (v u : V) := Exceptional G d v ∧ u ∈ supp G v ∧ Bad G u

private theorem link_energy {v u : V} (h : Link G d v u) :
    2 ≤ E G d v u ∧ 2 ≤ E G d u v := by
  obtain ⟨hv,hu,w,hw,huw⟩ := h
  have hh : B G d v w ≤ 1 := by rw [indicator G hd hdeg v hv.1.1 hv.2.1]; split <;> omega
  have hh' : 2 ≤ B G d u w := by rw [B, ite_eq_right (Ne.symm hw), sub_zero]; exact huw
  let f := B G d v - B G d u
  have hneg : f w < 0 := by dsimp [f]; omega
  have hz : ∑ i, f i = 0 := by
    simp only [f, Pi.sub_apply, sum_sub_distrib, br, hv.1.1, hv.1.2 u hu, sub_self]
  have hn : 2 ≤ normSq f := by
    have he : 2 ≤ f w ^ 2 - f w := by nlinarith
    have hs := single_le_sum (s := univ) (f := fun i => f i^2 - f i)
      (fun i _ => by nlinarith [sq_nonneg (2*f i-1)]) (mem_univ w)
    rw [sum_sub_distrib, hz, sub_zero] at hs
    exact he.trans hs
  have hw' : 1 ≤ W G v u := (mem G u v).mp hu
  have he : 2 ≤ W G v u * normSq f := by nlinarith
  refine ⟨he, ?_⟩
  rw [E, symm G u v, ← neg_sub]
  simpa only [normSq, Pi.neg_apply, neg_sq, f] using he

omit hd in
private theorem cost_ge (v : V) : ∑ u, E G d v u ≤ cost G d v := by
  have hn : 0 ≤ normSq (B G d v) := sum_nonneg fun _ _ => sq_nonneg _
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (bound G hdeg v))) hn)

omit hd in
private theorem energy_count (v : V) (S : Finset V) (he : ∀ u ∈ S, 2 ≤ E G d v u) :
    2*(S.card:ℝ) ≤ (cost G d v:ℝ) := by
  have hh := (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun u _ _ => energy_nn G d v u).trans (cost_ge G hdeg v))
  rw [sum_const, nsmul_eq_mul, mul_comm] at hh
  exact_mod_cast hh

private theorem receivers (hnp : ¬HasProjectivePlane (d-1)) (v : V) :
    ((univ.filter fun u => Link G d u v).card:ℝ) ≤ 1+(d:ℝ)*(d-1)-4 := by
  let T := univ.filter fun u => Link G d u v
  rcases T.eq_empty_or_nonempty with ht|⟨u,hu⟩
  · change (T.card:ℝ) ≤ _
    rw [ht, card_empty, Nat.cast_zero]
    have : (4:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  obtain ⟨he,hv,_⟩ := (mem_filter.mp hu).2
  let S := supp G u
  have hsub : T ⊆ S.filter (fun w => ¬ Bad G w) := by
    intro w hw
    obtain ⟨hex,hvw,_⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨he.2.2 v hv ?_, hex.2.1⟩
    rw [mem, symm G v w]
    exact (mem G v w).mp hvw
  have h4 := four_bad G hd hdeg hnp u he
  have hs := card_filter_add_card_filter_not (s := S) (Bad G)
  have ht : T.card + 4 ≤ S.card := by
    have := card_le_card hsub
    change 4 ≤ (S.filter (Bad G)).card at h4
    omega
  have hsize : (S.card : ℝ) = 1+(d:ℝ)*(d-1) := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) (size G hd hdeg u he)
    push_cast at hcast
    exact hcast
  rw [← hsize, le_sub_iff_add_le]
  exact_mod_cast ht

private noncomputable def transfer (d : ℕ) (v u : V) : ℝ :=
  if Link G d v u then 2 + max 0 ((d:ℝ)-5) else 0

private theorem local_bound (hnp : ¬ HasProjectivePlane (d-1)) (β : ℝ)
    (hb : (d:ℝ)-1 ≤ β) (hb' : (((d:ℝ)-1)/4-1)*(1+d*(d-1:ℝ))+4 ≤ β) (v : V) :
    4*((d:ℝ)-1) + (∑ u, transfer G d u v) ≤
      (cost G d v:ℝ) + (if ¬Far G d v then 4*((d:ℝ)-1) else 0) +
        (if Bad G v then 4*β else 0) + ∑ u, transfer G d v u := by
  let α := max 0 ((d:ℝ)-5)
  have hα : 0 ≤ α := le_max_left _ _
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ ∑ u, transfer G d v u := by
    apply sum_nonneg; intro u _
    unfold transfer
    split <;> first | exact le_rfl | exact add_nonneg (by norm_num) hα
  have hn : 0 ≤ (if ¬Far G d v then 4*((d:ℝ)-1) else 0) := by split <;> linarith
  by_cases hbad : Bad G v
  · let T := univ.filter fun u => Link G d u v
    have hsum : ∑ u, transfer G d u v = (T.card:ℝ)*(2+α) := by
      unfold transfer; rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he := energy_count G hdeg v T (fun u hu =>
      (link_energy G hd hdeg (mem_filter.mp hu).2).2)
    have hmax : α*(1+(d:ℝ)*(d-1)-4) ≤ 4*β-4*((d:ℝ)-1) := by
      unfold α
      rcases le_total 0 ((d:ℝ)-5) with h|h
      · rw [max_eq_right h]; linarith
      rw [max_eq_left h]; linarith
    have hh : (T.card:ℝ)*α ≤ 4*β-4*((d:ℝ)-1) := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (receivers G hd hdeg hnp v) hα).trans hmax
    rw [hsum, ite_eq_left hbad]
    linarith
  have hz : ∑ u, transfer G d u v = 0 := sum_eq_zero fun u _ =>
    ite_eq_right (fun h : Link G d u v => hbad h.2.2)
  rw [hz, ite_eq_right hbad]
  by_cases hf : Far G d v
  · by_cases hc : Closed G v
    · have he : Exceptional G d v := ⟨hf,hbad,hc⟩
      let T := (supp G v).filter (Bad G)
      have hh : ∀ u ∈ T, Link G d v u := fun _ hu => ⟨he, mem_filter.mp hu⟩
      have hsum : ∑ u, transfer G d v u = (T.card:ℝ)*(2+α) := by
        have ht : (univ.filter fun u => Link G d v u) = T := by
          ext u
          simp [T, Link, he]
        unfold transfer
        rw [← sum_filter, ht, sum_const, nsmul_eq_mul]
      have h4 : (4:ℝ) ≤ T.card := by exact_mod_cast four_bad G hd hdeg hnp v he
      have hen := energy_count G hdeg v T (fun u hu => (link_energy G hd hdeg (hh u hu)).1)
      have hα' : (d:ℝ)-5 ≤ α := le_max_right _ _
      rw [hsum]
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) hα]
    have hcost : 4*((d:ℝ)-1) ≤ (cost G d v:ℝ) := by
      have hcast := Int.cast_le (R := ℝ) |>.mpr
        ((open_lower G hd hdeg v hf hc).trans (cost_ge G hdeg v))
      push_cast at hcast
      exact hcast
    linarith
  have hcost : 0 ≤ (cost G d v:ℝ) := by
    exact_mod_cast (sum_nonneg (s := univ) fun i _ => energy_nn G d v i).trans (cost_ge G hdeg v)
  rw [ite_eq_left hf]
  linarith

/-- Combined inequality of Theorem 4.3 in unnormalized spectral sums. -/
theorem sixth_combined (hnp : ¬ HasProjectivePlane (d-1)) :
    let q := (d:ℝ)-1
    SixthCombined G d (2*q*(1+q+q^2+q^3)) (max q ((q/4-1)*(1+d*q)+4)) := by
  intro q
  let β := max q ((q/4-1)*(1+d*q)+4)
  have hq : 0 ≤ q := by
    unfold q
    have : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : 0 ≤ β := hq.trans (le_max_left _ _)
  have hs := sum_le_sum (s := univ) fun v _ =>
    local_bound G hd hdeg hnp β (le_max_left ..) (le_max_right ..) v
  have hswap : (∑ v, ∑ u, transfer G d u v) = ∑ v, ∑ u, transfer G d v u := sum_comm
  simp only [sum_add_distrib, hswap, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← Int.cast_sum, cost_eq] at hs
  have hn := mul_le_mul_of_nonneg_right (near_count G hd hdeg) (show 0 ≤ 4*q by positivity)
  have hbad := mul_le_mul_of_nonneg_right (bad_count G hdeg) hb
  change 2*q*Fintype.card V ≤ (∑ i, sixthQ d (eigenvalue G i)) +
    2*q*(1+q+q^2+q^3)*(d*Fintype.card V - ∑ i, eigenvalue G i ^ 2) + β*fourthSlack G d
  unfold q at *
  linarith only [hs,hn,hbad]

end MoharGeneral.Laplacian

namespace MoharGeneral
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Nonempty V]

theorem mohar_d7_low_triangle_gaps (hdeg : ∀ v, G.degree v ≤ 7) :
    let M₃ := (∑ i, eigenvalue G i ^ 3) / (Fintype.card V : ℝ)
    let l := (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
    (M₃ ≤ 21/4472 + 37/8944 * Real.sqrt 6 → -Real.sqrt 6 + 1/214032 < l) ∧
    (M₃ < 29658/1000000 → -Real.sqrt 6 < l) := by
  apply d7_gaps_of_sixth_combined G hdeg
  have h := Laplacian.sixth_combined G (by decide : 4 ≤ 7) hdeg not_hasProjectivePlane_six
  norm_num at h ⊢
  exact h

theorem mohar_d11_low_triangle_gaps (hplane : ¬ HasProjectivePlane 10)
    (hdeg : ∀ v, G.degree v ≤ 11) :
    let M₃ := (∑ i, eigenvalue G i ^ 3) / (Fintype.card V : ℝ)
    let l := (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
    (M₃ ≤ 55/27417 + 101/54834 * Real.sqrt 10 → -Real.sqrt 10 + 5/5917626 < l) ∧
    (M₃ < 15661/1000000 → -Real.sqrt 10 < l) := by
  apply d11_gaps_of_sixth_combined G hdeg
  have h := Laplacian.sixth_combined G (by decide : 4 ≤ 11) hdeg hplane
  norm_num at h ⊢
  exact h

end MoharGeneral
