module

public import FormalChemResearch.Morse8GlobalMin.Full.Envelope
public import FormalChemResearch.Morse8GlobalMin.Full.RankFive

@[expose] public section


/-! Seven points. We classify by the long component of the weak-pair set.
A repulsive weak pair is still in the short interval of the envelope.
This avoids any prerequisite on separation when discarding Gram roots. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

abbrev Septet := Config 3 7
noncomputable abbrev E7 := morseEnergy 3 3 7

def longSeven (r : ℝ) := 1 ≤ r ∧ -(2/5) ≤ morsePair 3 r

open scoped Classical
noncomputable def sevenGraph (X : Septet) :=
  (unorderedPairs 7).filter fun e => longSeven (morseDistance X e.1 e.2)

theorem seven_count {X : Septet} (hf : CollisionFree X) (hu : E7 X ≤ retainedFloor 1) :
    (sevenGraph X).card ≤ 5 := by
  have hw : sevenGraph X ⊆ weakPairs (morsePair 3) X (2/5) := by
    intro e he
    obtain ⟨ho,_,hh⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨ho,hh⟩
  by_contra! hn
  have h := weak_edge_count_le (morsePair 3) X (2/5) (retainedFloor 1)
    (fun r _ => morsePair_ge_neg_one _ r) hf (by norm_num) 6
    (le_trans hn (Finset.card_le_card hw)) hu
  norm_num [retainedFloor] at h

private theorem distance_rename (p : Equiv.Perm (Fin 7)) (X : Septet) (e : EdgePair 7) :
    morseDistance (relabel p.symm X) (rename p e).1 (rename p e).2 =
      morseDistance X e.1 e.2 := by
  rcases le_total (p e.1) (p e.2) with h|h
  · simp [rename,min_eq_left h,max_eq_right h,morseDistance,sqDist,relabel]
  · rw [dist_eq (relabel p.symm X)]
    simp [rename,min_eq_right h,max_eq_left h,morseDistance,sqDist,relabel]

theorem seven_relabel (p : Equiv.Perm (Fin 7)) (X : Septet) :
    sevenGraph (relabel p.symm X) = (sevenGraph X).image (rename p) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp h
    have hb : rename p (rename p.symm e) = e := restore p.symm he
    refine Finset.mem_image.mpr ⟨rename p.symm e, Finset.mem_filter.mpr
      ⟨rename_mem p.symm he,?_⟩,hb⟩
    rwa [← distance_rename p X,hb]
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨rename_mem p he,by rwa [distance_rename]⟩

def sevenWindow (m : ℕ) (e : EdgePair 7) : EdgeWindow :=
  if m.testBit (edgeIndex e) then ⟨-32164,223986,0⟩ else ⟨0,0,sevenLimit⟩

theorem seven_long_radius {r : ℝ} (hr : longSeven r) :
    ((74831/50000:ℚ):ℝ) ≤ r := by
  let a : ℚ := 74831/50000
  have hl : (a:ℝ) ≤ r := by
    by_contra! hn
    have hv : (pairRange 10 a a).2 < -(2/5) := by decide +kernel
    have hm := (morsePair_strictMonoOn (by norm_num : (0:ℝ) < 3)).monotoneOn
      hr.1 (hr.1.trans hn.le) hn.le
    have ht := (pairRange_sound 10 a a (by decide +kernel) (by decide +kernel)
      _ ⟨le_rfl,le_rfl⟩).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hv)
    push_cast at ht
    exact (not_lt_of_ge (hr.2.trans hm)) ht
  exact hl

theorem seven_long_bound {r : ℝ} (hr : longSeven r) :
    -32164/100000 ≤ tilted (3/10) r ∧ 223986/100000 ≤ r^2 := by
  let a : ℚ := 74831/50000
  have hl : (a:ℝ) ≤ r := seven_long_radius hr
  have h := outer_bound (3/10) a (225405/1000000) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (atRadius _ _ (by decide +kernel) (by decide +kernel)) r hl
  have hh : -32164/100000 ≤ outer (3/10) a (225405/1000000) := by decide +kernel
  refine ⟨by simpa using ((Rat.cast_le (K := ℝ)).mpr hh).trans h,?_⟩
  norm_num [a] at hl
  linarith only [pow_le_pow_left₀ (by norm_num) hl 2]

theorem seven_short_bound {r : ℝ} (hr : ¬longSeven r) : r ≤ fp sevenLimit := by
  let b : ℚ := 149663/100000
  have hb : 1 ≤ (b:ℝ) := by norm_num [b]
  have hl : -(2/5) ≤ (pairRange 10 b b).1 := by decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).mpr hl).trans
    (pairRange_sound 10 b b (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1
  push_cast at h
  rw [show fp sevenLimit = (b:ℝ) by norm_num [fp,unitZ,sevenLimit,b]]
  exact le_of_not_gt fun hn => hr ⟨hb.trans hn.le,h.trans
    ((morsePair_strictMonoOn (by norm_num : (0:ℝ) < 3)).monotoneOn hb (hb.trans hn.le) hn.le)⟩

noncomputable def sevenCheck (g : Envelope 7) := g.check (sevenWindow g.mask) (retainedFloor 1)

def sevenRoots : List (Envelope 7) := [
  ⟨124,[![5198686,-10556515,-10556515,3978586,3978586,3978586,3978586]]⟩,
  ⟨199,[![6917763,6917763,4979868,4979868,-7931754,-7931754,-7931754]]⟩,
  ⟨218,[![-25756,-18532,-44077,11821,11936,11936,52672],
    ![6319228,-8683099,-21,-8682975,5859384,5859384,-671901]]⟩,
  ⟨248,[![7012456,-9218890,-7824648,-7824648,5951910,5951910,5951910]]⟩,
  ⟨2264,[![6884787,-7971198,-7971198,-7971198,6883532,6883532,3261743]]⟩,
  ⟨2311,[![-3349329,-6301697,1398544,1398544,-3093533,4973735,4973736],
    ![-5041342,4186477,-7927130,-7927130,6376022,5166551,5166552]]⟩,
  ⟨2352,[![-8798588,6236228,6236228,6236228,6236228,-8073162,-8073162],
    ![0,-9683003,9683003,9683003,-9683003,0,0]]⟩,
  ⟨2353,[![10,4,-2,3,-4,832,-843],
    ![-4449261,5713035,258098,258098,8438094,-5109032,-5109032],
    ![-4923057,-5163416,10912257,10912257,-4281947,-3728047,-3728047]]⟩,
  ⟨2388,[![582420,582420,-3665970,-3665970,2486044,2486044,1195012],
    ![-7430963,7430963,3665833,-3665833,7578819,-7578819,0]]⟩,
  ⟨2416,[![0,2429902,-2429902,-3923652,3923652,0,0],
    ![-8349284,6573019,6573019,5949374,5949374,-8347750,-8347752]]⟩,
  ⟨32835,[![-100,-100,-100,-1245,-1245,1395,1395],
    ![8036159,8036159,8036159,-6827889,-6827889,-5226350,-5226349]]⟩,
  ⟨32851,[![6060382,6060382,6060382,-9053884,-9053884,2896740,-2970118]]⟩,
  ⟨33378,[![-8764588,8764588,0,0,0,8764586,-8764586],
    ![4684870,4684870,4684870,-11712171,-11712171,4684865,4684867]]⟩,
  ⟨262342,[![5494147,5494147,5494147,5494147,-9986992,-9986992,-2002604]]⟩,
  ⟨393283,[![-5,-5,-5,9799111,-9799103,-9799103,9799110],
    ![-8553362,-8553362,-8553362,6415016,6415027,6415027,6415016]]⟩]

theorem seven_checked : sevenRoots.all sevenCheck = true := by decide +kernel

structure SevenCase (m : ℕ) (X : Septet) : Prop where
  minimum : GlobalMinimizer E7 X
  stationary : Stationary E7 X
  cap : E7 X ≤ retainedFloor 1
  graph_eq : sevenGraph X = indexedGraph 7 m

theorem seven_excluded (hc : fineBox.covered fineCheck) {m : ℕ} {X : Septet}
    (h : SevenCase m X) (hm : m ∈ sevenRoots.map Envelope.mask) : False := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
  apply (not_lt_of_ge h.cap)
  refine g.sound (sevenWindow g.mask) (List.all_eq_true.mp seven_checked g hg)
    hc X h.minimum.1 h.stationary ?_
  intro e he
  have hw : g.mask.testBit (edgeIndex e) = true ↔ longSeven (morseDistance X e.1 e.2) := by
    have hm : e ∈ indexedGraph 7 g.mask ↔ g.mask.testBit (edgeIndex e) = true := by
      rw [indexedGraph,Finset.mem_filter,and_iff_right he]
    rw [← hm,← h.graph_eq,sevenGraph,Finset.mem_filter,and_iff_right he]
  unfold sevenWindow
  split
  · rename_i hh
    simpa only [EdgeWindow.contains,ite_true,Int.cast_neg,Int.cast_ofNat] using
      seven_long_bound (hw.mp hh)
  · rename_i hh
    exact seven_short_bound (mt hw.mpr hh)

def SevenRemaining (rows : List ℕ) :=
  ∀ m ∈ rows, ∀ X, SevenCase m X → (retainedFloor 1:ℝ) ≤ E7 X

theorem seven_reduction (hc : fineBox.covered fineCheck)
    (table : ℕ → Layer) (cover : ∀ n, n ≤ 5 → CoversGraphs 7 n (table n))
    (rows : List ℕ)
    (complete : ∀ n, n ≤ 5 → ∀ row ∈ table n, row.1 ∈ sevenRoots.map Envelope.mask ∨ row.1 ∈ rows)
    (rem : SevenRemaining rows) : GlobalFloor 7 (retainedFloor 1) := by
  obtain ⟨X,hmin⟩ := cluster_minimum 7
  intro Y
  refine le_trans ?_ (hmin Y)
  rcases le_total (retainedFloor 1:ℝ) (E7 X) with h|h
  · exact h
  have hd := cluster_star (b := retainedFloor 1) (r := 3/5) six_rank_floor rfl (by decide +kernel) X h
  have hf : CollisionFree X := fun i j hn =>
    Real.sqrt_pos.mp (lt_trans (by norm_num) (hd i j hn))
  obtain ⟨p,row,hr,hg⟩ := cover _ (seven_count hf h) (sevenGraph X) (Finset.filter_subset _ _) rfl
  have he : congruent X (relabel p.symm X) := by
    refine ⟨p.symm,⟨1,0⟩,?_⟩
    ext i j
    simp [RigidMotion.act,GeneralRigidityUniqueness.translate]
  have hm := (congruent_globalMinimizer (cluster_invariant 7) he).mp
    (show GlobalMinimizer E7 X from ⟨hf, fun Z _ => hmin Z⟩)
  rw [cluster_invariant 7 X _ he]
  have hy : SevenCase row.1 (relabel p.symm X) :=
    ⟨hm,global_minimizer_stationary hm (cluster_differentiable _ hm.1),
      (cluster_invariant 7 X _ he).symm.trans_le h,(seven_relabel p X).trans hg⟩
  rcases complete _ (seven_count hf h) row hr with hm|hm
  · exact (seven_excluded hc hy hm).elim
  · exact rem _ hm _ hy

theorem seven_restrict (h : GlobalFloor 7 (retainedFloor 1)) : SevenFloor := by
  intro X _ i
  simpa [retainedFloor] using h.restrict X {i} (by simp)

end Morse8
