module

public import FormalChemResearch.PerdewSunFx.LimitSound

public import FormalChemResearch.PerdewSunFx.ContractCache

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

@[expose] def polarity (n : ℕ) : Bool := decide (25 ≤ n%50)

@[expose] def Done (n : ℕ) :=
  ∃ p q, radial[n/50]? = some p ∧ angle[n%25]? = some q ∧
    parse (codeAt (n/50) (n%25) (polarity n)) = some (.terminal 4) ∧
    signAt (polarity n) (root p q) (baseGrid p q (polarity n) (gridEntry p q (polarity n)))

theorem record {p q : Edge} {inv : Bool} {xs ys ms zs : List ℤ} {m : ℕ}
    (hxs : pass false (radialRows p) xs = true)
    (hys : pass true (angularRows q) ys = true)
    (hms : ms = matrixWords inv)
    (hzs : middleCheck ms ys zs = true)
    (ho : under m xs zs = true)
    (n : ℕ) (ha : polarity n = inv)
    (hr : radial[n/50]? = some p) (hq : angle[n%25]? = some q)
    (ht : parse (codeAt (n/50) (n%25) inv) = some (.terminal 4))
    (hm : room p q inv m = true) : Done n := by
  refine ⟨p,q,hr,hq,?_⟩
  rw [ha]
  exact ⟨ht,root_limit (pass_correct hxs) (middle_correct (pass_correct hys) hms hzs) ho hm⟩

@[expose] def Covered (ns : List ℕ) := ∀ n ∈ ns, Done n

theorem extend {n : ℕ} {ns : List ℕ} (h : Done n) (hs : Covered ns) : Covered (n::ns) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hk
  · exact h
  · exact hs _ hk

theorem concatenate {xs ys : List ℕ} (hx : Covered xs) (hy : Covered ys) : Covered (xs++ys) :=
  fun n hn => (List.mem_append.mp hn).elim (hx n) (hy n)

@[expose] def key (i j : ℕ) (inv : Bool) := 50*i+j+(if inv then 25 else 0)

theorem done_sign {i j : ℕ} {p q : Edge} {inv : Bool} {t : Tree}
    (h : Done (key i j inv)) (hp : radial[i]? = some p) (hq : angle[j]? = some q)
    (ht : parse (codeAt i j inv) = some t) :
    signs inv t (root p q) (baseGrid p q inv (gridEntry p q inv)) := by
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have e₁ : key i j inv /50 = i := by unfold key;split <;> omega
  have e₂ : key i j inv %25 = j := by unfold key;split <;> omega
  have e₃ : polarity (key i j inv) = inv := by
    cases inv <;> simp [polarity,key] <;> omega
  unfold Done at h
  rw [e₁,e₂,e₃,hp,hq,ht] at h
  obtain ⟨p',q',hp',hq',ht',hs⟩ := h
  cases hp';cases hq';cases ht'
  exact fun _ => hs

end Blocks

end FormalChemResearch.PerdewSunFx.D128
