module

public import FormalChemResearch.PerdewSunFx.CacheGrid

public import FormalChemResearch.PerdewSunFx.RootKey

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def singleton4 : Tree → Bool
  | .terminal 4 => true
  | _ => false

@[expose] def simpleIds := (List.range 1200).filter fun n =>
  ((parse (codeAt (n/50) (n%25) (polarity n))).map singleton4).getD false

theorem simple_size : simpleIds.length = 670 := by decide +kernel

theorem simple_member {i j : ℕ} {p q : Edge} {v : Bool} {t : Tree}
    (hp : radial[i]? = some p) (hq : angle[j]? = some q)
    (ht : parse (codeAt i j v) = some t) (hk : singleton4 t = true) :
    key i j v ∈ simpleIds := by
  have hi := (List.getElem?_eq_some_iff.mp hp).choose.trans_le chart_grid.1.le
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have e₁ : key i j v /50 = i := by unfold key;split <;> omega
  have e₂ : key i j v %25 = j := by unfold key;split <;> omega
  have e₃ : polarity (key i j v) = v := by
    cases v <;> simp [polarity,key] <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩
  · unfold key; split <;> omega
  · rw [e₁,e₂,e₃,ht,Option.map_some,Option.getD_some,hk]

@[expose] def outstanding :=
  ∀ (i j : ℕ) inv p q t, radial[i]? = some p → angle[j]? = some q →
    parse (codeAt i j inv) = some t → singleton4 t = false →
    signs inv t (root p q) (baseGrid p q inv (cached i j inv))

theorem combine (hs : Covered simpleIds) (h : outstanding) : residuals := by
  intro i j inv p q t hp hq ht
  cases he : singleton4 t with
  | true => exact done_sign (hs _ (simple_member hp hq ht he)) hp hq ht
  | false => exact (cached_tree hp hq inv t).mp (h i j inv p q t hp hq ht he)

end Blocks

end FormalChemResearch.PerdewSunFx.D128
