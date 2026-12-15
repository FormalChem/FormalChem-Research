import Conjectures.CoupledCluster.CCN2RHFBranch
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesPoint
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesSymmetry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed CCRealSlaterCondonBridge
open CCN2ActiveBridge (n2068Integrals)
noncomputable section

theorem activeG_sym (R : ℝ) (z : Pair → V) (p q r s : Orb) :
    (activeG p q r s).val R z = (activeG q p r s).val R z ∧
    (activeG p q r s).val R z = (activeG r s p q).val R z := by
  constructor
  · rw [valG,valG,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [gX12]
    ring
  · let e : (Three × Three) × (Three × Three) ≃ (Three × Three) × (Three × Three) :=
      ⟨fun x => (x.2,x.1),fun x => (x.2,x.1),fun _ => rfl,fun _ => rfl⟩
    have sums : ∀ f : Three → Three → Three → Three → ℝ,
        ∑ a, ∑ b, ∑ c, ∑ d, f a b c d =
        ∑ x : (Three × Three) × (Three × Three), f x.1.1 x.1.2 x.2.1 x.2.2 := by
      intro f
      simp only [Fintype.sum_prod_type]
    rw [valG,valG,sums,sums]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    dsimp only [e,Equiv.coe_fn_mk]
    rw [gXpair]
    ring

/-- Frozen core in the orthonormal X basis. Both sigma blocks contribute
their two-dimensional occupied complements. Neither pi pair is frozen. -/
def n2ActiveIntegralsR (R : ℝ) : N2ActiveIntegralsR where
  h p := (activeH p).val R (coords R)
  g p q r t := (activeG p q r t).val R (coords R)
  symG := activeG_sym R _
  selG := activeGzero R _

theorem n2Active_xy (R : ℝ) :
    (∀ p, (n2ActiveIntegralsR R).h (xy p) = (n2ActiveIntegralsR R).h p) ∧
    ∀ p q r t, (n2ActiveIntegralsR R).g (xy p) (xy q) (xy r) (xy t) =
      (n2ActiveIntegralsR R).g p q r t :=
  ⟨activeHswap R _,activeGswap R _⟩

theorem n2Active_h_smooth (p : Orb) :
    ContDiffOn ℝ 1 (fun R => (n2ActiveIntegralsR R).h p) n2Neighborhood :=
  valSmooth (activeH p)

theorem n2Active_g_smooth (p q r t : Orb) :
    ContDiffOn ℝ 1 (fun R => (n2ActiveIntegralsR R).g p q r t) n2Neighborhood :=
  valSmooth (activeG p q r t)

theorem n2Active_eri_smooth (k : Fin 45) :
    ContDiffOn ℝ 1 (fun R => n2ERIVal (n2ActiveIntegralsR R) k) n2Neighborhood :=
  valSmooth (keyG k)

theorem n2Active_smoothAt {R : ℝ} (hR : R ∈ n2Neighborhood) :
    ContDiffAt ℝ 1 (fun z => (n2ActiveIntegralsR z).h) R ∧
    ContDiffAt ℝ 1 (fun z => (n2ActiveIntegralsR z).g) R := by
  constructor
  · exact (contDiffOn_pi.mpr n2Active_h_smooth).contDiffAt (isOpen_Ioo.mem_nhds hR)
  · exact (contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q =>
      contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr (n2Active_g_smooth p q r)).contDiffAt
        (isOpen_Ioo.mem_nhds hR)

theorem n2Active_smooth :
    ContDiffOn ℝ 1 (fun z => (n2ActiveIntegralsR z).h) n2Tube ∧
    ContDiffOn ℝ 1 (fun z => (n2ActiveIntegralsR z).g) n2Tube :=
  ⟨fun _ h => (n2Active_smoothAt (tube_subset h)).1.contDiffWithinAt,
   fun _ h => (n2Active_smoothAt (tube_subset h)).2.contDiffWithinAt⟩

theorem n2RealPoly_smooth :
    ContDiffOn ℝ 1 (fun x : ℝ × CCIntervalNorm.E 51 => n2RealPoly (n2ActiveIntegralsR x.1) x.2)
      (n2Neighborhood ×ˢ Set.univ) :=
  n2RealPoly_contDiffOn n2Active_h_smooth n2Active_eri_smooth

theorem n2Active_h_env {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (p : Orb) :
    (hEnv s p).coeff.length ≤ 8 ∧
    |(n2ActiveIntegralsR R).h p - evalSub s (hEnv s p) R| ≤ 1/200000000 := by
  have hc := hChecked s p
  simp only [checkH,N2TM.forceTM_eq,Bool.and_eq_true_iff] at hc
  have he := polyEnv_soundTol hR (approx_mem hR (activeH p)) hc.1
  exact ⟨he.1,he.2.trans (by norm_num [epsH,D])⟩

theorem n2Active_g_env {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (k : Fin 45) :
    (gEnv s k).coeff.length ≤ 8 ∧
    |n2ERIVal (n2ActiveIntegralsR R) k - evalSub s (gEnv s k) R| ≤ 1/1000000000 := by
  have hc := gChecked s k
  simp only [checkG,N2TM.forceTM_eq,Bool.and_eq_true_iff] at hc
  have he := polyEnv_soundTol hR (approx_mem hR (keyG k)) hc.1
  exact ⟨he.1,he.2.trans (by norm_num [epsG,D])⟩

theorem n2Active_quad_env {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (k : Fin 15) :
    |n2QuadERIVal (n2ActiveIntegralsR R) k - evalSub s (gEnv s (n2QuadERIIndex k)) R| ≤
      1/1000000000 := by
  rw [n2QuadERIVal_eq_n2ERIVal]
  exact (n2Active_g_env hR _).2

theorem n2Active_h_2068 (p : Orb) :
    |(n2ActiveIntegralsR (2068/1000)).h p - (ofIntegerN2 n2068Integrals).h p| ≤
      1/250000000 := by
  have hc := hChecked 0 p
  simp only [checkH,N2TM.forceTM_eq,Bool.and_eq_true_iff,
    (show ((0 : SubInt) != 0) = false by decide),Bool.false_or] at hc
  have h := pt_sound (approx_mem point_mem (activeH p)) hc.2 (pointH_checked p) (by decide)
  rw [Nat.cast_ofNat] at h
  exact h

theorem n2Active_eri_2068 (k : Fin 45) :
    |n2ERIVal (n2ActiveIntegralsR (2068/1000)) k -
      n2ERIVal (ofIntegerN2 n2068Integrals) k| ≤ 1/1000000000 := by
  have hc := gChecked 0 k
  simp only [checkG,N2TM.forceTM_eq,Bool.and_eq_true_iff,(show ((0 : SubInt) != 0) = false by decide),Bool.false_or] at hc
  let c := n2ERIKey k
  have h := pt_sound (w := gFine k) (n := n2068Integrals.g c.1 c.2.1 c.2.2.1 c.2.2.2)
    (tol := 1000000000) (approx_mem point_mem (keyG k)) hc.2 (pointG_checked k) (by decide)
  rw [Nat.cast_ofNat] at h
  exact h

private theorem n2_g_swapFirst (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g q p r s := (I.symG p q r s).1

private theorem n2_g_swapPairs (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g r s p q := (I.symG p q r s).2

private theorem n2_g_swapLast (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g p q s r := by
  rw [n2_g_swapPairs, n2_g_swapFirst I r, n2_g_swapPairs]

private theorem n2_g_eq_canon (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    let c := n2Canon4 p q r s
    I.g p q r s = I.g c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have h1 (a b c d : Fin 6) : I.g a b c d = I.g (min a b) (max a b) c d := by
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, n2_g_swapFirst I a b]
  have h2 (a b c d : Fin 6) : I.g a b c d = I.g a b (min c d) (max c d) := by
    rcases le_total c d with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, n2_g_swapLast I a b c d]
  dsimp only [n2Canon4]
  split_ifs
  · rw [h1 p q r s, h2]
  · rw [n2_g_swapPairs I p q r s, h1 r s p q, h2]


private theorem allowedKey :
    ∀ p q r s, CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
      CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s →
      ∃ k, n2ERIKey k = n2Canon4 p q r s := by decide +kernel

theorem n2Active_g_2068 (p q r t : Orb) :
    |(n2ActiveIntegralsR (2068/1000)).g p q r t - (ofIntegerN2 n2068Integrals).g p q r t| ≤
      1/1000000000 := by
  by_cases h : CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
      CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character t
  · obtain ⟨k,hk⟩ := allowedKey p q r t h
    rw [n2_g_eq_canon _ p q r t,n2_g_eq_canon (ofIntegerN2 n2068Integrals) p q r t,← hk]
    exact n2Active_eri_2068 k
  · rw [(n2ActiveIntegralsR _).selG _ _ _ _ h,(ofIntegerN2 _).selG _ _ _ _ h]
    norm_num

/-- Number of representatives after identifying the two transverse axes. -/
def keyCode (q : Orb × Orb × Orb × Orb) :=
  q.1.val * 216 + q.2.1.val * 36 + q.2.2.1.val * 6 + q.2.2.2.val

def xyCount {n : ℕ} (key : Fin n → Orb × Orb × Orb × Orb) :=
  ((List.finRange n).filter fun k =>
    let (p,q,r,t) := key k
    decide (keyCode (p,q,r,t) ≤ keyCode (n2Canon4 (xy p) (xy q) (xy r) (xy t)))).length

theorem n2Active_counts :
    ((List.finRange 6).filter fun i => decide (i ≤ xy i)).length = 4 ∧
    xyCount n2ERIKey = 28 ∧ xyCount n2QuadERIKey = 9 := by decide +kernel

/-- Public ordering matches the six h and 45 g columns of the real CCD polynomial. -/
def paramEnv (s : SubInt) : Fin 51 → CCBeH2Integrals.PolyEnv := Fin.append (hEnv s) (gEnv s)

theorem n2Param_env {s : SubInt} {R : ℝ} (hR : R ∈ subInterval s) (k : Fin 51) :
    (paramEnv s k).coeff.length ≤ 8 ∧
    |n2ParamVec (n2ActiveIntegralsR R) k - evalSub s (paramEnv s k) R| ≤ 1/200000000 := by
  have h := subInterval_subset s hR
  refine Fin.addCases (m := 6) (n := 45) ?_ ?_ k
  · intro i
    simpa only [paramEnv,n2ParamVec,Fin.append_left] using n2Active_h_env h i
  · intro i
    simp only [paramEnv,n2ParamVec,Fin.append_right]
    exact ⟨(n2Active_g_env h i).1,(n2Active_g_env h i).2.trans (by norm_num)⟩

end
end W4_CoupledCluster.CCN2RHFBranch

namespace W4_CoupledCluster.CCN2ActiveMOEnvelopes

export CCN2RHFBranch (n2ActiveIntegralsR hEnv gEnv paramEnv n2Param_env n2Active_h_env
  n2Active_g_env n2Active_quad_env n2Active_h_2068 n2Active_eri_2068 n2Active_g_2068
  n2Active_xy n2Active_counts n2Active_smoothAt n2Active_smooth n2Active_h_smooth
  n2Active_g_smooth n2Active_eri_smooth n2RealPoly_smooth)

end W4_CoupledCluster.CCN2ActiveMOEnvelopes
