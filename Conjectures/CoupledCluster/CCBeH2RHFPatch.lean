import Conjectures.CoupledCluster.CCBeH2RHFJacobianModel

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 250000
set_option Elab.async false
set_option exponentiation.threshold 60000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise
open CCBeH2Integrals CCBeH2Integrals.Packed
open CCH4PolyEnvelope (IntInterval)

noncomputable section

-- On the overlapping dyadic patches, keep the cancellation between rows
-- of P J before evaluating its polynomial part by interval Horner.
def patchBox (m : Fin 8) : I :=
  ⟨(128*(m.val:ℤ)-513)*((D:ℤ)/512), (128*(m.val:ℤ)-383)*((D:ℤ)/512)⟩

def storeInterval (u : I) : I :=
  Series.bindInt u.lo fun l => Series.bindInt u.hi fun h => ⟨l,h⟩

private theorem storeInterval_eq (u : I) : storeInterval u = u := by
  simp only [storeInterval,Series.bindInt_eq]

def evaluate (x : I) : ℕ → ℤ → I
  | 0, _ => ⟨0,0⟩
  | n+1, c => storeInterval ((⟨digit c,digit c⟩ : I).add (x.mul (evaluate x n (rest c))))

private theorem evaluate_mem {x t : ℝ} {u : I} {c m : ℤ} {n : ℕ} (hx : u.Mem x)
    (h : Packed.Rep x n c m t) (hm : m < H) : (evaluate u n c).Mem (t / D) := by
  induction n generalizing t c m with
  | zero => simp [h.2.2,evaluate,IntInterval.Mem]
  | succ n ih =>
    obtain ⟨a,b,v,rfl,rfl,hv⟩ := h
    have ha := (sub_nonneg.mp hv.nonneg).trans_lt hm
    rw [abs_lt] at ha
    have he : B = 2*H := by decide
    have hl : 0 ≤ a+(H:ℤ) := by omega
    have hu : a+(H:ℤ) < B := by omega
    have hs : digit (a+B*b) = a ∧ rest (a+B*b) = b := by
      unfold digit rest
      rw [add_right_comm a, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by decide),
        Int.emod_eq_of_lt hl hu, Int.ediv_eq_zero_of_lt hl hu]
      simp
    rw [evaluate,storeInterval_eq,hs.1,hs.2,add_div,mul_div_assoc]
    exact IntInterval.mem_add (I := ⟨a,a⟩) (by norm_num [IntInterval.Mem,D])
      (IntInterval.mem_mul hx (ih hv ((sub_le_self _ (abs_nonneg _)).trans_lt hm)))

def remainder (m : Fin 8) (i j : AO) :=
  Series.memo ((TM.exact (if i = j then D else 0)).sub
    (total fun a => (pt m i a).mul (approxJac a j))) id

def entryBound (m : Fin 8) (i j : AO) :=
  let p := remainder m i j
  let u := evaluate (patchBox m) p.n p.c
  max (-u.lo) u.hi + p.e

def sumSq (f : AO → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def patchOK (m : Fin 8) :=
  (∀ i j, (remainder m i j).tighten.ok = true) ∧
    16 * sumSq (fun i => sumSq fun j => entryBound m i j ^ 2) ≤ (D:ℤ)^2

private theorem horner_bound {x y : ℝ} {u : I} {p : TM}
    (hx : u.Mem x) (hp : p.Mem x y) (hc : p.tighten.ok = true) :
    |y*D| ≤ ((max (-(evaluate u p.n p.c).lo) (evaluate u p.n p.c).hi + p.e : ℤ):ℝ) := by
  obtain ⟨ho,hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨t,ht,he⟩ := hp ho
  have hi := evaluate_mem hx ht (of_decide_eq_true hm)
  unfold IntInterval.Mem at hi
  rw [div_mul_cancel₀ _ (by norm_num [D])] at hi
  rw [Int.cast_add, Int.cast_max, Int.cast_neg]
  have ha := abs_add_le t (y*D-t)
  rw [add_comm t,sub_add_cancel] at ha
  refine ha.trans (add_le_add (abs_le.mpr ⟨?_,hi.2.trans (le_max_right _ _)⟩) he)
  linarith only [hi.1,le_max_left (-((evaluate u p.n p.c).lo:ℝ)) ((evaluate u p.n p.c).hi:ℝ)]

theorem entry_bound (m : Fin 8) (hc : patchOK m) {z y : ℝ} (hz : z ∈ rhfPatch m) (i j : AO)
    (hp : (remainder m i j).Mem (coord z) y) : |y*D| ≤ (entryBound m i j:ℝ) := by
  have hx : (patchBox m).Mem (coord z) := by
    obtain ⟨hl,hu⟩ := hz.2
    norm_num [patchBox, IntInterval.Mem, D]
    constructor <;> linarith
  exact horner_bound hx hp (hc.1 i j)

private theorem sumSq_eq (f : AO → ℤ) : sumSq f = ∑ i, f i := by
  rw [Fin.sum_univ_seven]; rfl

theorem sum_bound (m : Fin 8) (hc : patchOK m) :
    16 * (∑ i, ∑ j, (entryBound m i j:ℝ)^2) ≤ (D:ℝ)^2 := by
  have h := hc.2
  simp only [sumSq_eq] at h
  exact_mod_cast h

end
end W4_CoupledCluster.CCBeH2RHFBranch.Precise
