import Stage8Universal.Core.LeavesD128_0
import Stage8Universal.Core.LeavesD128_1
import Stage8Universal.Core.LeavesD128_2
import Stage8Universal.Core.LeavesD128_3
import Stage8Universal.Core.LeavesD128_4
import Stage8Universal.Core.LeavesD128_5
import Stage8Universal.Core.LeavesD128_6
import Stage8Universal.Core.LeavesD128_7
import Stage8Universal.Core.LeavesD128_8
import Stage8Universal.Core.LeavesD128_9
import Stage8Universal.Core.LeavesD128_10
import Stage8Universal.Core.LeavesD128_11
import Stage8Universal.Core.LeavesD128_12
import Stage8Universal.Core.LeavesD128_13
import Stage8Universal.Core.LeavesD128_14
import Stage8Universal.Core.LeavesD128_15
import Stage8Universal.Core.LeavesD128_16
import Stage8Universal.Core.LeavesD128_17
import Stage8Universal.Core.LeavesD128_18
import Stage8Universal.Core.LeavesD128_19
import Stage8Universal.Core.LeavesD128_20
import Stage8Universal.Core.LeavesD128_21
import Stage8Universal.Core.LeavesD128_22
import Stage8Universal.Core.LeavesD128_23

namespace Stage8Universal.D128
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prepared_all : ∀ i < 24, ∀ j < 50, Prepared i j := by
  have h : Segment (fun i => ∀ j < 50, Prepared i j) 0 24 :=
    ⟨prep0, prep1, prep2, prep3, prep4, prep5, prep6, prep7, prep8, prep9, prep10, prep11, prep12, prep13, prep14, prep15, prep16, prep17, prep18, prep19, prep20, prep21, prep22, prep23, True.intro⟩
  exact fun i hi => fromSegment h i (Nat.zero_le _) hi

end Stage8Universal.D128

namespace Stage8Universal.D128
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def methodCount (f : Method → Nat) : Tree → Nat
  | .leaf m => f m
  | .fork _ l r => methodCount f l + methodCount f r

def leavesOf (f : Method → Nat) := (trees.map (methodCount f)).sum

theorem method_counts :
    leavesOf (fun | .simple => 1 | _ => 0) = 723 ∧
    leavesOf (fun | .coarse => 1 | _ => 0) = 246 ∧
    leavesOf (fun | .tail => 1 | _ => 0) = 25 ∧
    leavesOf (fun | .profile => 1 | _ => 0) = 3322 := by decide +kernel

end Stage8Universal.D128
