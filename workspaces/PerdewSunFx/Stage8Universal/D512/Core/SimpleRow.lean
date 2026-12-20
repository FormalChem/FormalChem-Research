import Stage8Universal.Core.Partition
import Stage8Universal.D512.Core.Simple

namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- Local copy of the simple-leaf test, kept independent of the global
    grid table so that each row can be checked on its own. -/
def isSimpleRow : Tree → Bool
  | .leaf .simple => true
  | _ => false

/-- Scan one row of boxes, trees and grid tables in a single pass.
    Returns `(ok, indices)` where `indices` are the positions at which the
    box is a simple leaf satisfying `Simple.test`. -/
def scanFull (j : Nat) : List Box → List Tree → List (List Nat) → Bool × List Nat
  | [], [], [] => (true, [])
  | b :: bs, t :: ts, g :: gs =>
      if isSimpleRow t && Simple.test b g then
        let r := scanFull (j+1) bs ts gs
        (r.1, j :: r.2)
      else scanFull (j+1) bs ts gs
  | _, _, _ => (false, [])
termination_by bs => bs.length

theorem scanFull_sound (bs : List Box) (ts : List Tree) (gs : List (List Nat))
    (j : Nat) (ok : Bool) (inds : List Nat)
    (h : scanFull j bs ts gs = (ok, inds)) :
    ∀ k ∈ inds, ∃ n, n < bs.length ∧ k = j + n ∧
      (isSimpleRow (ts[n]?.getD (.leaf .simple)) &&
        Simple.test (bs[n]?.getD ⟨0,0,0,0,false⟩) (gs[n]?.getD [])) = true := by
  induction bs generalizing ts gs j ok inds with
  | nil =>
    cases ts with
    | nil =>
      cases gs with
      | nil =>
        simp only [scanFull, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      | cons _ _ => simp [scanFull] at h; obtain ⟨_, rfl⟩ := h; simp
    | cons _ _ => simp [scanFull] at h; obtain ⟨_, rfl⟩ := h; simp
  | cons b bs ih =>
    cases ts with
    | nil => simp [scanFull] at h; obtain ⟨_, rfl⟩ := h; simp
    | cons t ts =>
      cases gs with
      | nil => simp [scanFull] at h; obtain ⟨_, rfl⟩ := h; simp
      | cons g gs =>
        simp only [scanFull] at h
        cases hb : (isSimpleRow t && Simple.test b g) with
        | false =>
          simp only [hb] at h
          have hi := ih ts gs (j+1) ok inds h
          intro k hk
          obtain ⟨n, hn, hkn, ht⟩ := hi k hk
          refine ⟨n+1, by simp [hn], by omega, ?_⟩
          simpa using ht
        | true =>
          simp [hb] at h
          have hrest : j :: (scanFull (j+1) bs ts gs).snd = inds := h.2
          have hi := ih ts gs (j+1) (scanFull (j+1) bs ts gs).fst
            (scanFull (j+1) bs ts gs).snd rfl
          intro k hk
          rw [← hrest] at hk
          rcases List.mem_cons.mp hk with rfl | hk'
          · refine ⟨0, by simp, by simp, ?_⟩
            simpa using hb
          · obtain ⟨n, hn, hkn, ht⟩ := hi k hk'
            refine ⟨n+1, by simp [hn], by omega, ?_⟩
            simpa using ht

end Stage8Universal.D512
