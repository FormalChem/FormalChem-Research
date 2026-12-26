module

public import FormalChemResearch.PerdewSunFx.PlanSound

public import FormalChemResearch.PerdewSunFx.CoarseKey
public import FormalChemResearch.PerdewSunFx.LeafCounts

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def Resolved (n : ℕ) :=
  ∃ p q t, radial[n/50]? = some p ∧ angle[n%25]? = some q ∧
    parse (codeAt (n/50) (n%25) (polarity n)) = some t ∧
    signs (polarity n) t (root p q) (baseGrid p q (polarity n)
      (cached (n/50) (n%25) (polarity n)))

theorem resolve {p q : Edge} {v : Bool} {w : ℕ} {ws : List ℕ}
    (ha : approve p q v ws w = true) (plan : Plan)
    (hc : check v plan ⟨p.1,p.2,q.1,q.2⟩ w = true) (n : ℕ)
    (hw : Valid n ws) (hv : polarity n = v)
    (hr : radial[n/50]? = some p) (hq : angle[n%25]? = some q)
    (ht : parse (codeAt (n/50) (n%25) v) = some (shape plan))
    (h₀ : p.1 ≤ p.2 ∧ p.2 ≤ 2^40) : Resolved n := by
  obtain ⟨hb,hg⟩ := approved h₀.1 h₀.2 ha
  have he : key (n/50) (n%25) v = n := by
    rw [← hv,key,polarity]
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  refine ⟨p,q,shape plan,hr,hq,?_⟩
  rw [hv,← valid_eq hr hq (show Valid (key (n/50) (n%25) v) ws by rw [he];exact hw)]
  exact ⟨ht,signs_transfer (pad_same p q v ws) (checked_signs hb hg hc)⟩

@[expose] def Complete (ns : List ℕ) := ∀ n ∈ ns, Resolved n

theorem insert {n : ℕ} {ns : List ℕ} (h : Resolved n) (hs : Complete ns) :
    Complete (n::ns) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact h
  · exact hs k hk

theorem join {ns ms : List ℕ} (hn : Complete ns) (hm : Complete ms) : Complete (ns++ms) :=
  fun n h => (List.mem_append.mp h).elim (hn n) (hm n)

theorem all_pending (h : Complete unsolved) : Pending packets := by
  intro i j v p q t ws hw hn hp hq ht
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have e₁ : key i j v /50 = i := by unfold key;split <;> omega
  have e₂ : key i j v %25 = j := by unfold key;split <;> omega
  have e₃ : polarity (key i j v) = v := by
    cases v <;> simp [polarity,key] <;> omega
  have ho : key i j v ∈ openIds := by
    rw [← packets_complete]
    exact List.mem_map_of_mem (f:=Prod.fst) hw
  have hs : key i j v ∈ unsolved := by
    refine List.mem_filter.mpr ⟨ho,?_⟩
    rw [e₁,e₂,e₃]
    exact bne_iff_ne.mpr hn
  have hh := h _ hs
  rw [Resolved,e₁,e₂,e₃,hp,hq,ht] at hh
  obtain ⟨p',q',t',h₁,h₂,h₃,hsign⟩ := hh
  cases h₁;cases h₂;cases h₃
  rw [valid_eq hp hq (packets_valid _ hw)]
  exact hsign

end Replay

end FormalChemResearch.PerdewSunFx.D128
