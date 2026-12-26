module

public import FormalChemResearch.PerdewSunFx.RootCensus

public import FormalChemResearch.PerdewSunFx.WordSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

@[expose] def Valid (n : ℕ) (ws : List ℕ) :=
  gridOK (radialCache[n/50]?.getD []) (rowsAt (n%25) (polarity n)) ws = true

@[expose] def Batch (rs : List (ℕ × List ℕ)) :=
  ∀ r ∈ rs, Valid r.1 r.2

theorem push_row (n : ℕ) (ws : List ℕ) {rs : List (ℕ × List ℕ)} (h : Valid n ws)
    (rest : Batch rs) : Batch ((n,ws)::rs) := by
  intro r hr
  rcases List.mem_cons.mp hr with e|e
  · subst r; exact h
  · exact rest _ e

theorem join_rows {rs ss : List (ℕ × List ℕ)} (a : Batch rs) (b : Batch ss) : Batch (rs++ss) :=
  fun r hr => (List.mem_append.mp hr).elim (a r) (b r)

@[expose] def padded (ws : List ℕ) (a b : ℕ) :=
  if a < 61 ∧ b < 61 then unpackGrid ws a b else 0

theorem valid_eq {i j : ℕ} {p q : Edge} {v : Bool} {ws : List ℕ} (hp : radial[i]? = some p)
    (hq : angle[j]? = some q) (ok : Valid (key i j v) ws) : padded ws = cached i j v := by
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have e₁ : key i j v /50 = i := by unfold key;split <;> omega
  have e₂ : key i j v %25 = j := by unfold key;split <;> omega
  have e₃ : polarity (key i j v) = v := by
    cases v <;> simp [polarity,key] <;> omega
  rw [Valid,e₁,e₂,e₃] at ok
  funext a b
  rw [padded]
  split
  · next hab =>
      exact (unpack_eq (x_correct hp) (rows_correct hq v) ok hab.1 hab.2).trans
        (cached_eq hp hq v hab.1 hab.2).symm
  · next hab => rw [cached,blockGrid,ite_eq_right hab]

@[expose] def openIds := (List.range 1200).filter fun n =>
  !((parse (codeAt (n/50) (n%25) (polarity n))).map singleton4).getD false

theorem open_size : openIds.length = 530 := by decide +kernel

theorem open_member {i j : ℕ} {p q : Edge} {v : Bool} {t : Tree}
    (hp : radial[i]? = some p) (hq : angle[j]? = some q)
    (ht : parse (codeAt i j v) = some t) (hk : singleton4 t = false) :
    key i j v ∈ openIds := by
  have hi := (List.getElem?_eq_some_iff.mp hp).choose.trans_le chart_grid.1.le
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have e₁ : key i j v /50 = i := by unfold key;split <;> omega
  have e₂ : key i j v %25 = j := by unfold key;split <;> omega
  have e₃ : polarity (key i j v) = v := by
    cases v <;> simp [polarity,key] <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,?_⟩
  · unfold key; split <;> omega
  · rw [e₁,e₂,e₃,ht,Option.map_some,Option.getD_some,hk]; rfl

@[expose] def Positive (rs : List (ℕ × List ℕ)) :=
  ∀ (i j : ℕ) inv p q t ws, (key i j inv,ws) ∈ rs →
    radial[i]? = some p → angle[j]? = some q → parse (codeAt i j inv) = some t →
    signs inv t (root p q) (baseGrid p q inv (padded ws))

theorem replay {rs : List (ℕ × List ℕ)} (hv : Batch rs)
    (hk : rs.map Prod.fst = openIds) (h : Positive rs) : outstanding := by
  intro i j inv p q t hp hq ht hn
  have hi := open_member hp hq ht hn
  rw [← hk] at hi
  obtain ⟨⟨k,ws⟩,hm,he⟩ := List.mem_map.mp hi
  change k = key i j inv at he
  subst k
  rw [← valid_eq hp hq (hv _ hm)]
  exact h i j inv p q t ws hm hp hq ht

end Blocks

end FormalChemResearch.PerdewSunFx.D128
