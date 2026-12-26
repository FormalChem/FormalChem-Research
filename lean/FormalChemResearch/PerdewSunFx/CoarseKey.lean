module

public import FormalChemResearch.PerdewSunFx.CoarseSound

public import FormalChemResearch.PerdewSunFx.Materialized

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Partition

theorem pad_same (p q : Edge) (v : Bool) (ws : List ℕ) :
    Same (baseGrid p q v (unpackGrid ws)) (baseGrid p q v (padded ws)) := by
  intro i hi j hj
  have he : ∀ k ≤ 60, centered p (unpackGrid ws) i k = centered p (padded ws) i k := by
    intro k hk
    exact lift_eq (fun l hl => lift_eq (fun m hm => congrArg
      (fun z : ℤ => -(2^44+220+z)) (show unpackGrid ws m k = padded ws m k by
        rw [padded,ite_eq_left (by omega)])) _ _ l hl) _ _ i hi
  rw [baseGrid,baseGrid,multiplyAxis,multiplyAxis,lift_eq he _ _ j hj]
  rfl

@[expose] def CoarseDone (n : ℕ) :=
  ∃ p q, radial[n/50]? = some p ∧ angle[n%25]? = some q ∧
    polarity n = false ∧ parse (codeAt (n/50) (n%25) false) = some (.terminal 2) ∧
    signs false (.terminal 2) (root p q) (baseGrid p q false (cached (n/50) (n%25) false))

theorem mark_coarse {p q : Edge} {ws : List ℕ} {c : ℕ}
    (ok : Coarse.passes p q ws c = true) (n : ℕ)
    (hv : Valid n ws) (hr : radial[n/50]? = some p) (hq : angle[n%25]? = some q)
    (hh : polarity n = false) (ht : parse (codeAt (n/50) (n%25) false) = some (.terminal 2))
    (hc : Coarse.valid p q c = true) : CoarseDone n := by
  refine ⟨p,q,hr,hq,hh,ht,?_⟩
  have he : key (n/50) (n%25) false = n := by
    simp only [polarity,decide_eq_false_iff_not] at hh
    simp only [key,Bool.false_eq_true,↓reduceIte]; omega
  rw [← valid_eq hr hq (show Valid (key (n/50) (n%25) false) ws by rw [he];exact hv)]
  exact signs_transfer (pad_same p q false ws) (fun _ => Coarse.coarse_sign ok hc)

@[expose] def coarseIds := (List.range 1200).filter fun n =>
  codeAt (n/50) (n%25) (polarity n) == 2

@[expose] def coarseCovered (ns : List ℕ) := ∀ n ∈ ns, CoarseDone n

theorem insert_coarse {n : ℕ} {ns : List ℕ} (h : CoarseDone n)
    (hs : coarseCovered ns) : coarseCovered (n::ns) := by
  intro k hk
  rcases List.mem_cons.mp hk with e|e
  · exact e.symm ▸ h
  · exact hs k e

@[expose] def Pending (rs : List (ℕ × List ℕ)) :=
  ∀ (i j : ℕ) inv p q t ws, (key i j inv,ws) ∈ rs → codeAt i j inv ≠ 2 →
    radial[i]? = some p → angle[j]? = some q → parse (codeAt i j inv) = some t →
    signs inv t (root p q) (baseGrid p q inv (padded ws))

theorem include_coarse {rs : List (ℕ × List ℕ)} (h : coarseCovered coarseIds) (hb : Batch rs)
    (hs : Pending rs) : Positive rs := by
  intro i j inv p q t ws hw hp hq ht
  by_cases he : codeAt i j inv = 2
  · have hi := (List.getElem?_eq_some_iff.mp hp).choose.trans_le chart_grid.1.le
    have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
    have e₁ : key i j inv /50 = i := by unfold key;split <;> omega
    have e₂ : key i j inv %25 = j := by unfold key;split <;> omega
    have e₃ : polarity (key i j inv) = inv := by
      cases inv <;> simp [polarity,key] <;> omega
    have hm : key i j inv ∈ coarseIds := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩
      · unfold key; split <;> omega
      · rw [e₁,e₂,e₃,he]; rfl
    have hd := h _ hm
    rw [CoarseDone,e₁,e₂,e₃,hp,hq] at hd
    obtain ⟨p',q',ep,eq,hv,ht',hn⟩ := hd
    cases ep; cases eq; subst inv
    rw [ht] at ht'
    cases ht'
    rw [valid_eq hp hq (hb _ hw)]
    exact hn
  · exact hs i j inv p q t ws hw he hp hq ht

end Blocks

end FormalChemResearch.PerdewSunFx.D128
