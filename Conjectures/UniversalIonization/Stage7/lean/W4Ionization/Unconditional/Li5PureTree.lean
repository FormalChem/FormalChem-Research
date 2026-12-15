import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureSound
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard01
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard02
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard03
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard04
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard05
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard06
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard07
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard08
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard09
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard10
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard11
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard12
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard13
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard14
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard15
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard16
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard17
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard18
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard19
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard20
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard21
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard22
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard23
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard24
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard25
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard26
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard27
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard28
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard29
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard30
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard31
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard32

namespace W4Ionization.Unconditional
open W4Ionization.LithiumDianion

namespace Li5Cert
private def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩

private def Good (b : PureBox) : Prop :=
  ∀ r : Fin 5 → ℝ, Monotone r → (toLi5Box b).Mem r → AngularFibreBound r (77 / 2)

private theorem join {b l u : PureBox} (i : I) (cut : Q)
    (lower : Good l) (upper : Good u)
    (hl : pureChild b i cut false = l) (hu : pureChild b i cut true = u) : Good b := by
  intro r hm hr
  rcases li5Box_child_cover _ i (val cut) r hm hr with h | h
  · exact lower r hm (by rwa [← hl, toLi5Box_child])
  · exact upper r hm (by rwa [← hu, toLi5Box_child])

private def box1 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127))⟩
private theorem node1 : Good box1 :=
  join 0 (raw 175 511) (checkMixedTreeAt_sound Shard22.box0 Shard22.tree0 Shard22.ok0) (checkMixedTreeAt_sound Shard05.box0 Shard05.tree0 Shard05.ok0) rfl rfl

private def box2 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127))⟩
private theorem node2 : Good box2 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard32.box0 Shard32.tree0 Shard32.ok0) node1 rfl rfl

private def box3 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node3 : Good box3 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard15.box0 Shard15.tree0 Shard15.ok0) (checkMixedTreeAt_sound Shard32.box1 Shard32.tree1 Shard32.ok1) rfl rfl

private def box4 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node4 : Good box4 :=
  join 0 (raw 175 1023) node3 (checkMixedTreeAt_sound Shard27.box0 Shard27.tree0 Shard27.ok0) rfl rfl

private def box5 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node5 : Good box5 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard22.box1 Shard22.tree1 Shard22.ok1) node4 rfl rfl

private def box6 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node6 : Good box6 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard20.box0 Shard20.tree0 Shard20.ok0) (checkMixedTreeAt_sound Shard12.box0 Shard12.tree0 Shard12.ok0) rfl rfl

private def box7 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node7 : Good box7 :=
  join 0 (raw 175 511) node5 node6 rfl rfl

private def box8 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node8 : Good box8 :=
  join 2 (raw 175 255) node2 node7 rfl rfl

private def box9 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 525 511) (raw 525 511) (raw 525 511)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node9 : Good box9 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard17.box0 Shard17.tree0 Shard17.ok0) (checkMixedTreeAt_sound Shard19.box0 Shard19.tree0 Shard19.ok0) rfl rfl

private def box10 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node10 : Good box10 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard18.box0 Shard18.tree0 Shard18.ok0) node9 rfl rfl

private def box11 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node11 : Good box11 :=
  join 1 (raw 525 511) node10 (checkMixedTreeAt_sound Shard19.box1 Shard19.tree1 Shard19.ok1) rfl rfl

private def box12 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node12 : Good box12 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard19.box2 Shard19.tree2 Shard19.ok2) (checkMixedTreeAt_sound Shard25.box0 Shard25.tree0 Shard25.ok0) rfl rfl

private def box13 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node13 : Good box13 :=
  join 1 (raw 525 511) node12 (checkMixedTreeAt_sound Shard26.box0 Shard26.tree0 Shard26.ok0) rfl rfl

private def box14 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node14 : Good box14 :=
  join 0 (raw 23 159) node11 node13 rfl rfl

private def box15 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node15 : Good box15 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard10.box0 Shard10.tree0 Shard10.ok0) (checkMixedTreeAt_sound Shard32.box2 Shard32.tree2 Shard32.ok2) rfl rfl

private def box16 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node16 : Good box16 :=
  join 0 (raw 23 79) node14 node15 rfl rfl

private def box17 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node17 : Good box17 :=
  join 0 (raw 23 39) node16 (checkMixedTreeAt_sound Shard22.box2 Shard22.tree2 Shard22.ok2) rfl rfl

private def box18 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node18 : Good box18 :=
  join 1 (raw 175 255) node8 node17 rfl rfl

private def box19 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node19 : Good box19 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard26.box1 Shard26.tree1 Shard26.ok1) (checkMixedTreeAt_sound Shard05.box1 Shard05.tree1 Shard05.ok1) rfl rfl

private def box20 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node20 : Good box20 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard18.box1 Shard18.tree1 Shard18.ok1) (checkMixedTreeAt_sound Shard20.box1 Shard20.tree1 Shard20.ok1) rfl rfl

private def box21 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node21 : Good box21 :=
  join 0 (raw 175 511) node19 node20 rfl rfl

private def box22 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node22 : Good box22 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard28.box0 Shard28.tree0 Shard28.ok0) node21 rfl rfl

private def box23 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node23 : Good box23 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard05.box2 Shard05.tree2 Shard05.ok2) (checkMixedTreeAt_sound Shard09.box0 Shard09.tree0 Shard09.ok0) rfl rfl

private def box24 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node24 : Good box24 :=
  join 2 (raw 525 511) node23 (checkMixedTreeAt_sound Shard22.box3 Shard22.tree3 Shard22.ok3) rfl rfl

private def box25 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node25 : Good box25 :=
  join 4 (raw 525 255) node24 (checkMixedTreeAt_sound Shard07.box0 Shard07.tree0 Shard07.ok0) rfl rfl

private def box26 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node26 : Good box26 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard09.box1 Shard09.tree1 Shard09.ok1) (checkMixedTreeAt_sound Shard12.box1 Shard12.tree1 Shard12.ok1) rfl rfl

private def box27 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node27 : Good box27 :=
  join 4 (raw 525 255) node26 (checkMixedTreeAt_sound Shard11.box0 Shard11.tree0 Shard11.ok0) rfl rfl

private def box28 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node28 : Good box28 :=
  join 0 (raw 175 1023) node25 node27 rfl rfl

private def box29 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node29 : Good box29 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard26.box2 Shard26.tree2 Shard26.ok2) node28 rfl rfl

private def box30 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 511) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node30 : Good box30 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard13.box0 Shard13.tree0 Shard13.ok0) (checkMixedTreeAt_sound Shard18.box2 Shard18.tree2 Shard18.ok2) rfl rfl

private def box31 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 511) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node31 : Good box31 :=
  join 0 (raw 525 1023) node30 (checkMixedTreeAt_sound Shard08.box0 Shard08.tree0 Shard08.ok0) rfl rfl

private def box32 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node32 : Good box32 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard23.box0 Shard23.tree0 Shard23.ok0) node31 rfl rfl

private def box33 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 511) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node33 : Good box33 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard09.box2 Shard09.tree2 Shard09.ok2) (checkMixedTreeAt_sound Shard27.box1 Shard27.tree1 Shard27.ok1) rfl rfl

private def box34 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 511) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node34 : Good box34 :=
  join 0 (raw 525 1023) node33 (checkMixedTreeAt_sound Shard20.box2 Shard20.tree2 Shard20.ok2) rfl rfl

private def box35 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node35 : Good box35 :=
  join 2 (raw 525 511) node32 node34 rfl rfl

private def box36 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 175 63))⟩
private theorem node36 : Good box36 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard28.box1 Shard28.tree1 Shard28.ok1) (checkMixedTreeAt_sound Shard30.box0 Shard30.tree0 Shard30.ok0) rfl rfl

private def box37 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node37 : Good box37 :=
  join 2 (raw 525 511) node36 (checkMixedTreeAt_sound Shard32.box3 Shard32.tree3 Shard32.ok3) rfl rfl

private def box38 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node38 : Good box38 :=
  join 4 (raw 525 255) node35 node37 rfl rfl

private def box39 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node39 : Good box39 :=
  join 0 (raw 175 511) node29 node38 rfl rfl

private def box40 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node40 : Good box40 :=
  join 2 (raw 175 255) node22 node39 rfl rfl

private def box41 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node41 : Good box41 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard06.box0 Shard06.tree0 Shard06.ok0) (checkMixedTreeAt_sound Shard05.box3 Shard05.tree3 Shard05.ok3) rfl rfl

private def box42 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node42 : Good box42 :=
  join 1 (raw 525 511) node41 (checkMixedTreeAt_sound Shard01.box0 Shard01.tree0 Shard01.ok0) rfl rfl

private def box43 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node43 : Good box43 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard16.box0 Shard16.tree0 Shard16.ok0) (checkMixedTreeAt_sound Shard04.box0 Shard04.tree0 Shard04.ok0) rfl rfl

private def box44 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node44 : Good box44 :=
  join 1 (raw 525 511) node43 (checkMixedTreeAt_sound Shard03.box0 Shard03.tree0 Shard03.ok0) rfl rfl

private def box45 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node45 : Good box45 :=
  join 0 (raw 23 159) node42 node44 rfl rfl

private def box46 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node46 : Good box46 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard19.box3 Shard19.tree3 Shard19.ok3) (checkMixedTreeAt_sound Shard24.box0 Shard24.tree0 Shard24.ok0) rfl rfl

private def box47 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node47 : Good box47 :=
  join 0 (raw 23 159) node46 (checkMixedTreeAt_sound Shard11.box1 Shard11.tree1 Shard11.ok1) rfl rfl

private def box48 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node48 : Good box48 :=
  join 4 (raw 525 255) node45 node47 rfl rfl

private def box49 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node49 : Good box49 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard09.box3 Shard09.tree3 Shard09.ok3) (checkMixedTreeAt_sound Shard21.box0 Shard21.tree0 Shard21.ok0) rfl rfl

private def box50 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node50 : Good box50 :=
  join 2 (raw 525 511) node49 (checkMixedTreeAt_sound Shard30.box1 Shard30.tree1 Shard30.ok1) rfl rfl

private def box51 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node51 : Good box51 :=
  join 1 (raw 525 511) node50 (checkMixedTreeAt_sound Shard24.box1 Shard24.tree1 Shard24.ok1) rfl rfl

private def box52 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node52 : Good box52 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard07.box1 Shard07.tree1 Shard07.ok1) (checkMixedTreeAt_sound Shard16.box1 Shard16.tree1 Shard16.ok1) rfl rfl

private def box53 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node53 : Good box53 :=
  join 1 (raw 525 511) node52 (checkMixedTreeAt_sound Shard21.box1 Shard21.tree1 Shard21.ok1) rfl rfl

private def box54 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node54 : Good box54 :=
  join 4 (raw 525 255) node51 node53 rfl rfl

private def box55 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node55 : Good box55 :=
  join 0 (raw 23 79) node48 node54 rfl rfl

private def box56 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 525 511) (raw 525 511) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node56 : Good box56 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard15.box1 Shard15.tree1 Shard15.ok1) (checkMixedTreeAt_sound Shard04.box1 Shard04.tree1 Shard04.ok1) rfl rfl

private def box57 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node57 : Good box57 :=
  join 2 (raw 525 511) node56 (checkMixedTreeAt_sound Shard22.box4 Shard22.tree4 Shard22.ok4) rfl rfl

private def box58 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node58 : Good box58 :=
  join 1 (raw 525 511) node57 (checkMixedTreeAt_sound Shard06.box1 Shard06.tree1 Shard06.ok1) rfl rfl

private def box59 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 525 511) (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 63))⟩
private theorem node59 : Good box59 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard14.box0 Shard14.tree0 Shard14.ok0) (checkMixedTreeAt_sound Shard15.box2 Shard15.tree2 Shard15.ok2) rfl rfl

private def box60 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node60 : Good box60 :=
  join 2 (raw 525 511) node59 (checkMixedTreeAt_sound Shard08.box1 Shard08.tree1 Shard08.ok1) rfl rfl

private def box61 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node61 : Good box61 :=
  join 1 (raw 525 511) node60 (checkMixedTreeAt_sound Shard14.box1 Shard14.tree1 Shard14.ok1) rfl rfl

private def box62 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node62 : Good box62 :=
  join 4 (raw 525 255) node58 node61 rfl rfl

private def box63 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node63 : Good box63 :=
  join 0 (raw 23 39) node55 node62 rfl rfl

private def box64 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node64 : Good box64 :=
  join 1 (raw 175 255) node40 node63 rfl rfl

private def box65 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node65 : Good box65 :=
  join 4 (raw 175 127) node18 node64 rfl rfl

private def box66 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node66 : Good box66 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard22.box5 Shard22.tree5 Shard22.ok5) (checkMixedTreeAt_sound Shard08.box2 Shard08.tree2 Shard08.ok2) rfl rfl

private def box67 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node67 : Good box67 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard10.box1 Shard10.tree1 Shard10.ok1) node66 rfl rfl

private def box68 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255))⟩
private theorem node68 : Good box68 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard24.box2 Shard24.tree2 Shard24.ok2) (checkMixedTreeAt_sound Shard26.box3 Shard26.tree3 Shard26.ok3) rfl rfl

private def box69 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63))⟩
private theorem node69 : Good box69 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box2 Shard14.tree2 Shard14.ok2) (checkMixedTreeAt_sound Shard10.box2 Shard10.tree2 Shard10.ok2) rfl rfl

private def box70 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63))⟩
private theorem node70 : Good box70 :=
  join 4 (raw 525 255) node68 node69 rfl rfl

private def box71 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node71 : Good box71 :=
  join 3 (raw 525 255) node70 (checkMixedTreeAt_sound Shard19.box4 Shard19.tree4 Shard19.ok4) rfl rfl

private def box72 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node72 : Good box72 :=
  join 0 (raw 175 511) node67 node71 rfl rfl

private def box73 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node73 : Good box73 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard32.box4 Shard32.tree4 Shard32.ok4) (checkMixedTreeAt_sound Shard31.box0 Shard31.tree0 Shard31.ok0) rfl rfl

private def box74 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node74 : Good box74 :=
  join 4 (raw 525 255) node73 (checkMixedTreeAt_sound Shard13.box1 Shard13.tree1 Shard13.ok1) rfl rfl

private def box75 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node75 : Good box75 :=
  join 3 (raw 525 255) node74 (checkMixedTreeAt_sound Shard09.box4 Shard09.tree4 Shard09.ok4) rfl rfl

private def box76 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node76 : Good box76 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard02.box0 Shard02.tree0 Shard02.ok0) (checkMixedTreeAt_sound Shard26.box4 Shard26.tree4 Shard26.ok4) rfl rfl

private def box77 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node77 : Good box77 :=
  join 4 (raw 525 255) node76 (checkMixedTreeAt_sound Shard17.box1 Shard17.tree1 Shard17.ok1) rfl rfl

private def box78 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node78 : Good box78 :=
  join 3 (raw 525 255) node77 (checkMixedTreeAt_sound Shard04.box2 Shard04.tree2 Shard04.ok2) rfl rfl

private def box79 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node79 : Good box79 :=
  join 0 (raw 175 1023) node75 node78 rfl rfl

private def box80 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node80 : Good box80 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard07.box2 Shard07.tree2 Shard07.ok2) node79 rfl rfl

private def box81 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 1023) (raw 875 511) (raw 525 255))⟩
private theorem node81 : Good box81 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard24.box3 Shard24.tree3 Shard24.ok3) (checkMixedTreeAt_sound Shard10.box3 Shard10.tree3 Shard10.ok3) rfl rfl

private def box82 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 1023) (raw 525 255) (raw 525 255))⟩
private theorem node82 : Good box82 :=
  join 3 (raw 875 511) node81 (checkMixedTreeAt_sound Shard20.box3 Shard20.tree3 Shard20.ok3) rfl rfl

private def box83 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node83 : Good box83 :=
  join 2 (raw 875 1023) node82 (checkMixedTreeAt_sound Shard24.box4 Shard24.tree4 Shard24.ok4) rfl rfl

private def box84 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node84 : Good box84 :=
  join 1 (raw 525 1023) node83 (checkMixedTreeAt_sound Shard32.box5 Shard32.tree5 Shard32.ok5) rfl rfl

private def box85 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 875 511) (raw 525 255))⟩
private theorem node85 : Good box85 :=
  join 2 (raw 875 1023) (checkMixedTreeAt_sound Shard03.box1 Shard03.tree1 Shard03.ok1) (checkMixedTreeAt_sound Shard17.box2 Shard17.tree2 Shard17.ok2) rfl rfl

private def box86 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node86 : Good box86 :=
  join 3 (raw 875 511) node85 (checkMixedTreeAt_sound Shard06.box2 Shard06.tree2 Shard06.ok2) rfl rfl

private def box87 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node87 : Good box87 :=
  join 0 (raw 525 1023) node84 node86 rfl rfl

private def box88 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 875 511) (raw 525 255))⟩
private theorem node88 : Good box88 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard28.box2 Shard28.tree2 Shard28.ok2) (checkMixedTreeAt_sound Shard19.box5 Shard19.tree5 Shard19.ok5) rfl rfl

private def box89 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node89 : Good box89 :=
  join 3 (raw 875 511) node88 (checkMixedTreeAt_sound Shard08.box3 Shard08.tree3 Shard08.ok3) rfl rfl

private def box90 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node90 : Good box90 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard25.box1 Shard25.tree1 Shard25.ok1) (checkMixedTreeAt_sound Shard11.box2 Shard11.tree2 Shard11.ok2) rfl rfl

private def box91 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node91 : Good box91 :=
  join 1 (raw 525 1023) node89 node90 rfl rfl

private def box92 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 875 511) (raw 525 255))⟩
private theorem node92 : Good box92 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard31.box1 Shard31.tree1 Shard31.ok1) (checkMixedTreeAt_sound Shard26.box5 Shard26.tree5 Shard26.ok5) rfl rfl

private def box93 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node93 : Good box93 :=
  join 3 (raw 875 511) node92 (checkMixedTreeAt_sound Shard29.box0 Shard29.tree0 Shard29.ok0) rfl rfl

private def box94 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node94 : Good box94 :=
  join 0 (raw 525 1023) node91 node93 rfl rfl

private def box95 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node95 : Good box95 :=
  join 2 (raw 525 511) node87 node94 rfl rfl

private def box96 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node96 : Good box96 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard07.box3 Shard07.tree3 Shard07.ok3) (checkMixedTreeAt_sound Shard25.box2 Shard25.tree2 Shard25.ok2) rfl rfl

private def box97 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node97 : Good box97 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard28.box3 Shard28.tree3 Shard28.ok3) (checkMixedTreeAt_sound Shard18.box3 Shard18.tree3 Shard18.ok3) rfl rfl

private def box98 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node98 : Good box98 :=
  join 0 (raw 525 1023) node96 node97 rfl rfl

private def box99 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node99 : Good box99 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard16.box2 Shard16.tree2 Shard16.ok2) (checkMixedTreeAt_sound Shard03.box2 Shard03.tree2 Shard03.ok2) rfl rfl

private def box100 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node100 : Good box100 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard18.box4 Shard18.tree4 Shard18.ok4) (checkMixedTreeAt_sound Shard19.box6 Shard19.tree6 Shard19.ok6) rfl rfl

private def box101 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node101 : Good box101 :=
  join 1 (raw 525 1023) node99 node100 rfl rfl

private def box102 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 875 511) (raw 175 63))⟩
private theorem node102 : Good box102 :=
  join 2 (raw 1225 1023) (checkMixedTreeAt_sound Shard20.box4 Shard20.tree4 Shard20.ok4) (checkMixedTreeAt_sound Shard07.box4 Shard07.tree4 Shard07.ok4) rfl rfl

private def box103 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node103 : Good box103 :=
  join 3 (raw 875 511) node102 (checkMixedTreeAt_sound Shard06.box3 Shard06.tree3 Shard06.ok3) rfl rfl

private def box104 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node104 : Good box104 :=
  join 0 (raw 525 1023) node101 node103 rfl rfl

private def box105 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node105 : Good box105 :=
  join 2 (raw 525 511) node98 node104 rfl rfl

private def box106 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node106 : Good box106 :=
  join 4 (raw 525 255) node95 node105 rfl rfl

private def box107 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node107 : Good box107 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard18.box5 Shard18.tree5 Shard18.ok5) (checkMixedTreeAt_sound Shard23.box1 Shard23.tree1 Shard23.ok1) rfl rfl

private def box108 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node108 : Good box108 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard11.box3 Shard11.tree3 Shard11.ok3) (checkMixedTreeAt_sound Shard18.box6 Shard18.tree6 Shard18.ok6) rfl rfl

private def box109 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node109 : Good box109 :=
  join 2 (raw 525 511) node107 node108 rfl rfl

private def box110 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node110 : Good box110 :=
  join 3 (raw 525 255) node106 node109 rfl rfl

private def box111 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node111 : Good box111 :=
  join 0 (raw 175 511) node80 node110 rfl rfl

private def box112 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node112 : Good box112 :=
  join 2 (raw 175 255) node72 node111 rfl rfl

private def box113 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node113 : Good box113 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard21.box2 Shard21.tree2 Shard21.ok2) (checkMixedTreeAt_sound Shard24.box5 Shard24.tree5 Shard24.ok5) rfl rfl

private def box114 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node114 : Good box114 :=
  join 1 (raw 525 511) node113 (checkMixedTreeAt_sound Shard11.box4 Shard11.tree4 Shard11.ok4) rfl rfl

private def box115 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node115 : Good box115 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard13.box2 Shard13.tree2 Shard13.ok2) (checkMixedTreeAt_sound Shard22.box6 Shard22.tree6 Shard22.ok6) rfl rfl

private def box116 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node116 : Good box116 :=
  join 1 (raw 525 511) node115 (checkMixedTreeAt_sound Shard07.box5 Shard07.tree5 Shard07.ok5) rfl rfl

private def box117 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node117 : Good box117 :=
  join 0 (raw 23 159) node114 node116 rfl rfl

private def box118 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node118 : Good box118 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard15.box3 Shard15.tree3 Shard15.ok3) (checkMixedTreeAt_sound Shard27.box2 Shard27.tree2 Shard27.ok2) rfl rfl

private def box119 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node119 : Good box119 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard19.box7 Shard19.tree7 Shard19.ok7) (checkMixedTreeAt_sound Shard29.box1 Shard29.tree1 Shard29.ok1) rfl rfl

private def box120 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node120 : Good box120 :=
  join 0 (raw 23 159) node118 node119 rfl rfl

private def box121 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node121 : Good box121 :=
  join 4 (raw 525 255) node117 node120 rfl rfl

private def box122 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node122 : Good box122 :=
  join 3 (raw 525 255) node121 (checkMixedTreeAt_sound Shard25.box3 Shard25.tree3 Shard25.ok3) rfl rfl

private def box123 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node123 : Good box123 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard13.box3 Shard13.tree3 Shard13.ok3) (checkMixedTreeAt_sound Shard04.box3 Shard04.tree3 Shard04.ok3) rfl rfl

private def box124 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node124 : Good box124 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard04.box4 Shard04.tree4 Shard04.ok4) (checkMixedTreeAt_sound Shard18.box7 Shard18.tree7 Shard18.ok7) rfl rfl

private def box125 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node125 : Good box125 :=
  join 2 (raw 525 511) node123 node124 rfl rfl

private def box126 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node126 : Good box126 :=
  join 1 (raw 525 511) node125 (checkMixedTreeAt_sound Shard15.box4 Shard15.tree4 Shard15.ok4) rfl rfl

private def box127 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node127 : Good box127 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard06.box4 Shard06.tree4 Shard06.ok4) (checkMixedTreeAt_sound Shard06.box5 Shard06.tree5 Shard06.ok5) rfl rfl

private def box128 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node128 : Good box128 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard03.box3 Shard03.tree3 Shard03.ok3) node127 rfl rfl

private def box129 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node129 : Good box129 :=
  join 2 (raw 525 511) node128 (checkMixedTreeAt_sound Shard22.box7 Shard22.tree7 Shard22.ok7) rfl rfl

private def box130 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node130 : Good box130 :=
  join 1 (raw 525 511) node129 (checkMixedTreeAt_sound Shard21.box3 Shard21.tree3 Shard21.ok3) rfl rfl

private def box131 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node131 : Good box131 :=
  join 4 (raw 525 255) node126 node130 rfl rfl

private def box132 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 875 1023) (raw 875 1023) (raw 175 63) (raw 175 63))⟩
private theorem node132 : Good box132 :=
  join 3 (raw 1225 511) (checkMixedTreeAt_sound Shard11.box5 Shard11.tree5 Shard11.ok5) (checkMixedTreeAt_sound Shard27.box3 Shard27.tree3 Shard27.ok3) rfl rfl

private def box133 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 875 1023) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node133 : Good box133 :=
  join 2 (raw 875 1023) node132 (checkMixedTreeAt_sound Shard14.box3 Shard14.tree3 Shard14.ok3) rfl rfl

private def box134 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node134 : Good box134 :=
  join 1 (raw 875 1023) node133 (checkMixedTreeAt_sound Shard20.box5 Shard20.tree5 Shard20.ok5) rfl rfl

private def box135 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node135 : Good box135 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard01.box1 Shard01.tree1 Shard01.ok1) node134 rfl rfl

private def box136 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node136 : Good box136 :=
  join 2 (raw 525 511) node135 (checkMixedTreeAt_sound Shard31.box2 Shard31.tree2 Shard31.ok2) rfl rfl

private def box137 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node137 : Good box137 :=
  join 1 (raw 525 511) node136 (checkMixedTreeAt_sound Shard29.box2 Shard29.tree2 Shard29.ok2) rfl rfl

private def box138 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node138 : Good box138 :=
  join 3 (raw 525 255) node131 node137 rfl rfl

private def box139 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node139 : Good box139 :=
  join 0 (raw 23 79) node122 node138 rfl rfl

private def box140 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node140 : Good box140 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard10.box4 Shard10.tree4 Shard10.ok4) (checkMixedTreeAt_sound Shard23.box2 Shard23.tree2 Shard23.ok2) rfl rfl

private def box141 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node141 : Good box141 :=
  join 3 (raw 525 255) node140 (checkMixedTreeAt_sound Shard14.box4 Shard14.tree4 Shard14.ok4) rfl rfl

private def box142 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node142 : Good box142 :=
  join 0 (raw 23 39) node139 node141 rfl rfl

private def box143 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node143 : Good box143 :=
  join 1 (raw 175 255) node112 node142 rfl rfl

private def box144 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node144 : Good box144 :=
  join 3 (raw 175 127) node65 node143 rfl rfl

private def box145 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node145 : Good box145 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard08.box5 Shard08.tree5 Shard08.ok5) (checkMixedTreeAt_sound Shard29.box3 Shard29.tree3 Shard29.ok3) rfl rfl

private def box146 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node146 : Good box146 :=
  join 3 (raw 525 255) node145 (checkMixedTreeAt_sound Shard25.box4 Shard25.tree4 Shard25.ok4) rfl rfl

private def box147 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node147 : Good box147 :=
  join 2 (raw 525 255) node146 (checkMixedTreeAt_sound Shard24.box6 Shard24.tree6 Shard24.ok6) rfl rfl

private def box148 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node148 : Good box148 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard28.box4 Shard28.tree4 Shard28.ok4) (checkMixedTreeAt_sound Shard32.box6 Shard32.tree6 Shard32.ok6) rfl rfl

private def box149 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node149 : Good box149 :=
  join 3 (raw 525 255) node148 (checkMixedTreeAt_sound Shard01.box2 Shard01.tree2 Shard01.ok2) rfl rfl

private def box150 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node150 : Good box150 :=
  join 2 (raw 525 255) node149 (checkMixedTreeAt_sound Shard19.box8 Shard19.tree8 Shard19.ok8) rfl rfl

private def box151 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node151 : Good box151 :=
  join 0 (raw 175 1023) node147 node150 rfl rfl

private def box152 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node152 : Good box152 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard08.box4 Shard08.tree4 Shard08.ok4) node151 rfl rfl

private def box153 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 511) (raw 875 511) (raw 525 255))⟩
private theorem node153 : Good box153 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard22.box8 Shard22.tree8 Shard22.ok8) (checkMixedTreeAt_sound Shard17.box3 Shard17.tree3 Shard17.ok3) rfl rfl

private def box154 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node154 : Good box154 :=
  join 3 (raw 875 511) node153 (checkMixedTreeAt_sound Shard09.box5 Shard09.tree5 Shard09.ok5) rfl rfl

private def box155 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node155 : Good box155 :=
  join 2 (raw 875 511) node154 (checkMixedTreeAt_sound Shard14.box5 Shard14.tree5 Shard14.ok5) rfl rfl

private def box156 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node156 : Good box156 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard30.box2 Shard30.tree2 Shard30.ok2) (checkMixedTreeAt_sound Shard20.box6 Shard20.tree6 Shard20.ok6) rfl rfl

private def box157 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node157 : Good box157 :=
  join 2 (raw 875 511) node156 (checkMixedTreeAt_sound Shard22.box9 Shard22.tree9 Shard22.ok9) rfl rfl

private def box158 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node158 : Good box158 :=
  join 1 (raw 525 1023) node155 node157 rfl rfl

private def box159 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node159 : Good box159 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard14.box6 Shard14.tree6 Shard14.ok6) (checkMixedTreeAt_sound Shard15.box5 Shard15.tree5 Shard15.ok5) rfl rfl

private def box160 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node160 : Good box160 :=
  join 2 (raw 875 511) node159 (checkMixedTreeAt_sound Shard23.box3 Shard23.tree3 Shard23.ok3) rfl rfl

private def box161 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node161 : Good box161 :=
  join 0 (raw 525 1023) node158 node160 rfl rfl

private def box162 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 525 1023) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node162 : Good box162 :=
  join 2 (raw 875 511) (checkMixedTreeAt_sound Shard16.box3 Shard16.tree3 Shard16.ok3) (checkMixedTreeAt_sound Shard22.box10 Shard22.tree10 Shard22.ok10) rfl rfl

private def box163 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 875 511) (raw 525 255) (raw 175 63))⟩
private theorem node163 : Good box163 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard29.box4 Shard29.tree4 Shard29.ok4) (checkMixedTreeAt_sound Shard27.box4 Shard27.tree4 Shard27.ok4) rfl rfl

private def box164 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node164 : Good box164 :=
  join 2 (raw 875 511) node163 (checkMixedTreeAt_sound Shard07.box6 Shard07.tree6 Shard07.ok6) rfl rfl

private def box165 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node165 : Good box165 :=
  join 1 (raw 525 1023) node162 node164 rfl rfl

private def box166 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 875 511) (raw 525 255) (raw 175 63))⟩
private theorem node166 : Good box166 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard23.box4 Shard23.tree4 Shard23.ok4) (checkMixedTreeAt_sound Shard12.box2 Shard12.tree2 Shard12.ok2) rfl rfl

private def box167 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node167 : Good box167 :=
  join 2 (raw 875 511) node166 (checkMixedTreeAt_sound Shard26.box6 Shard26.tree6 Shard26.ok6) rfl rfl

private def box168 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node168 : Good box168 :=
  join 0 (raw 525 1023) node165 node167 rfl rfl

private def box169 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node169 : Good box169 :=
  join 4 (raw 525 255) node161 node168 rfl rfl

private def box170 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node170 : Good box170 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box7 Shard14.tree7 Shard14.ok7) (checkMixedTreeAt_sound Shard14.box8 Shard14.tree8 Shard14.ok8) rfl rfl

private def box171 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node171 : Good box171 :=
  join 2 (raw 875 511) (checkMixedTreeAt_sound Shard24.box7 Shard24.tree7 Shard24.ok7) (checkMixedTreeAt_sound Shard16.box4 Shard16.tree4 Shard16.ok4) rfl rfl

private def box172 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node172 : Good box172 :=
  join 0 (raw 525 1023) node170 node171 rfl rfl

private def box173 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node173 : Good box173 :=
  join 3 (raw 525 255) node169 node172 rfl rfl

private def box174 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node174 : Good box174 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard05.box4 Shard05.tree4 Shard05.ok4) (checkMixedTreeAt_sound Shard14.box9 Shard14.tree9 Shard14.ok9) rfl rfl

private def box175 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node175 : Good box175 :=
  join 2 (raw 525 255) node173 node174 rfl rfl

private def box176 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node176 : Good box176 :=
  join 0 (raw 175 511) node152 node175 rfl rfl

private def box177 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node177 : Good box177 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard08.box6 Shard08.tree6 Shard08.ok6) (checkMixedTreeAt_sound Shard05.box5 Shard05.tree5 Shard05.ok5) rfl rfl

private def box178 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node178 : Good box178 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard28.box5 Shard28.tree5 Shard28.ok5) node177 rfl rfl

private def box179 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node179 : Good box179 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard15.box6 Shard15.tree6 Shard15.ok6) (checkMixedTreeAt_sound Shard03.box4 Shard03.tree4 Shard03.ok4) rfl rfl

private def box180 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node180 : Good box180 :=
  join 4 (raw 525 255) node178 node179 rfl rfl

private def box181 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node181 : Good box181 :=
  join 3 (raw 525 255) node180 (checkMixedTreeAt_sound Shard13.box4 Shard13.tree4 Shard13.ok4) rfl rfl

private def box182 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node182 : Good box182 :=
  join 2 (raw 525 255) node181 (checkMixedTreeAt_sound Shard18.box8 Shard18.tree8 Shard18.ok8) rfl rfl

private def box183 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node183 : Good box183 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard21.box4 Shard21.tree4 Shard21.ok4) (checkMixedTreeAt_sound Shard26.box7 Shard26.tree7 Shard26.ok7) rfl rfl

private def box184 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node184 : Good box184 :=
  join 1 (raw 525 511) node183 (checkMixedTreeAt_sound Shard32.box7 Shard32.tree7 Shard32.ok7) rfl rfl

private def box185 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node185 : Good box185 :=
  join 4 (raw 525 255) node184 (checkMixedTreeAt_sound Shard09.box6 Shard09.tree6 Shard09.ok6) rfl rfl

private def box186 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node186 : Good box186 :=
  join 3 (raw 525 255) node185 (checkMixedTreeAt_sound Shard06.box6 Shard06.tree6 Shard06.ok6) rfl rfl

private def box187 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node187 : Good box187 :=
  join 2 (raw 525 255) node186 (checkMixedTreeAt_sound Shard18.box9 Shard18.tree9 Shard18.ok9) rfl rfl

private def box188 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node188 : Good box188 :=
  join 0 (raw 23 79) node182 node187 rfl rfl

private def box189 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node189 : Good box189 :=
  join 0 (raw 23 39) node188 (checkMixedTreeAt_sound Shard24.box8 Shard24.tree8 Shard24.ok8) rfl rfl

private def box190 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node190 : Good box190 :=
  join 1 (raw 175 255) node176 node189 rfl rfl

private def box191 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node191 : Good box191 :=
  join 2 (raw 175 127) node144 node190 rfl rfl

private def box192 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node192 : Good box192 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard10.box5 Shard10.tree5 Shard10.ok5) (checkMixedTreeAt_sound Shard30.box3 Shard30.tree3 Shard30.ok3) rfl rfl

private def box193 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node193 : Good box193 :=
  join 3 (raw 525 255) node192 (checkMixedTreeAt_sound Shard04.box5 Shard04.tree5 Shard04.ok5) rfl rfl

private def box194 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node194 : Good box194 :=
  join 2 (raw 525 255) node193 (checkMixedTreeAt_sound Shard01.box3 Shard01.tree3 Shard01.ok3) rfl rfl

private def box195 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node195 : Good box195 :=
  join 0 (raw 23 79) node194 (checkMixedTreeAt_sound Shard22.box11 Shard22.tree11 Shard22.ok11) rfl rfl

private def box196 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node196 : Good box196 :=
  join 0 (raw 23 39) node195 (checkMixedTreeAt_sound Shard12.box3 Shard12.tree3 Shard12.ok3) rfl rfl

private def box197 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node197 : Good box197 :=
  join 1 (raw 2 0) node196 (checkMixedTreeAt_sound Shard25.box5 Shard25.tree5 Shard25.ok5) rfl rfl

private def box198 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node198 : Good box198 :=
  join 1 (raw 175 127) node191 node197 rfl rfl

private def box199 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node199 : Good box199 :=
  join 0 (raw 23 19) node198 (checkMixedTreeAt_sound Shard09.box7 Shard09.tree7 Shard09.ok7) rfl rfl

private def box200 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node200 : Good box200 :=
  join 0 (raw 175 127) node199 (checkMixedTreeAt_sound Shard30.box4 Shard30.tree4 Shard30.ok4) rfl rfl

private def box201 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node201 : Good box201 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard03.box5 Shard03.tree5 Shard03.ok5) (checkMixedTreeAt_sound Shard03.box6 Shard03.tree6 Shard03.ok6) rfl rfl

private def box202 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node202 : Good box202 :=
  join 0 (raw 175 511) node201 (checkMixedTreeAt_sound Shard27.box5 Shard27.tree5 Shard27.ok5) rfl rfl

private def box203 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node203 : Good box203 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard23.box5 Shard23.tree5 Shard23.ok5) node202 rfl rfl

private def box204 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 127))⟩
private theorem node204 : Good box204 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard25.box6 Shard25.tree6 Shard25.ok6) (checkMixedTreeAt_sound Shard10.box6 Shard10.tree6 Shard10.ok6) rfl rfl

private def box205 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node205 : Good box205 :=
  join 4 (raw 525 127) node204 (checkMixedTreeAt_sound Shard29.box5 Shard29.tree5 Shard29.ok5) rfl rfl

private def box206 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node206 : Good box206 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box6 Shard23.tree6 Shard23.ok6) node205 rfl rfl

private def box207 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node207 : Good box207 :=
  join 0 (raw 175 511) node206 (checkMixedTreeAt_sound Shard16.box5 Shard16.tree5 Shard16.ok5) rfl rfl

private def box208 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node208 : Good box208 :=
  join 2 (raw 175 255) node203 node207 rfl rfl

private def box209 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 127))⟩
private theorem node209 : Good box209 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard22.box12 Shard22.tree12 Shard22.ok12) (checkMixedTreeAt_sound Shard19.box9 Shard19.tree9 Shard19.ok9) rfl rfl

private def box210 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node210 : Good box210 :=
  join 4 (raw 525 127) node209 (checkMixedTreeAt_sound Shard32.box8 Shard32.tree8 Shard32.ok8) rfl rfl

private def box211 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node211 : Good box211 :=
  join 0 (raw 23 79) node210 (checkMixedTreeAt_sound Shard16.box6 Shard16.tree6 Shard16.ok6) rfl rfl

private def box212 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node212 : Good box212 :=
  join 0 (raw 23 39) node211 (checkMixedTreeAt_sound Shard23.box7 Shard23.tree7 Shard23.ok7) rfl rfl

private def box213 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node213 : Good box213 :=
  join 1 (raw 175 255) node208 node212 rfl rfl

private def box214 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node214 : Good box214 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard10.box7 Shard10.tree7 Shard10.ok7) (checkMixedTreeAt_sound Shard13.box5 Shard13.tree5 Shard13.ok5) rfl rfl

private def box215 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node215 : Good box215 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard07.box7 Shard07.tree7 Shard07.ok7) node214 rfl rfl

private def box216 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node216 : Good box216 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard12.box4 Shard12.tree4 Shard12.ok4) (checkMixedTreeAt_sound Shard05.box6 Shard05.tree6 Shard05.ok6) rfl rfl

private def box217 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node217 : Good box217 :=
  join 0 (raw 175 511) node215 node216 rfl rfl

private def box218 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node218 : Good box218 :=
  join 3 (raw 525 255) (checkMixedTreeAt_sound Shard06.box7 Shard06.tree7 Shard06.ok7) (checkMixedTreeAt_sound Shard31.box3 Shard31.tree3 Shard31.ok3) rfl rfl

private def box219 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node219 : Good box219 :=
  join 0 (raw 175 1023) node218 (checkMixedTreeAt_sound Shard08.box8 Shard08.tree8 Shard08.ok8) rfl rfl

private def box220 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node220 : Good box220 :=
  join 4 (raw 525 127) node219 (checkMixedTreeAt_sound Shard03.box7 Shard03.tree7 Shard03.ok7) rfl rfl

private def box221 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node221 : Good box221 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard08.box7 Shard08.tree7 Shard08.ok7) node220 rfl rfl

private def box222 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 127))⟩
private theorem node222 : Good box222 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard10.box8 Shard10.tree8 Shard10.ok8) (checkMixedTreeAt_sound Shard09.box8 Shard09.tree8 Shard09.ok8) rfl rfl

private def box223 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node223 : Good box223 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard21.box5 Shard21.tree5 Shard21.ok5) (checkMixedTreeAt_sound Shard08.box9 Shard08.tree9 Shard08.ok9) rfl rfl

private def box224 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node224 : Good box224 :=
  join 2 (raw 525 511) node222 node223 rfl rfl

private def box225 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node225 : Good box225 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard32.box9 Shard32.tree9 Shard32.ok9) (checkMixedTreeAt_sound Shard25.box7 Shard25.tree7 Shard25.ok7) rfl rfl

private def box226 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node226 : Good box226 :=
  join 3 (raw 525 255) node224 node225 rfl rfl

private def box227 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node227 : Good box227 :=
  join 4 (raw 525 127) node226 (checkMixedTreeAt_sound Shard12.box5 Shard12.tree5 Shard12.ok5) rfl rfl

private def box228 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node228 : Good box228 :=
  join 0 (raw 175 511) node221 node227 rfl rfl

private def box229 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node229 : Good box229 :=
  join 2 (raw 175 255) node217 node228 rfl rfl

private def box230 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node230 : Good box230 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard28.box6 Shard28.tree6 Shard28.ok6) (checkMixedTreeAt_sound Shard02.box1 Shard02.tree1 Shard02.ok1) rfl rfl

private def box231 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node231 : Good box231 :=
  join 3 (raw 525 255) node230 (checkMixedTreeAt_sound Shard27.box6 Shard27.tree6 Shard27.ok6) rfl rfl

private def box232 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node232 : Good box232 :=
  join 4 (raw 525 127) node231 (checkMixedTreeAt_sound Shard28.box7 Shard28.tree7 Shard28.ok7) rfl rfl

private def box233 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node233 : Good box233 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard08.box10 Shard08.tree10 Shard08.ok10) (checkMixedTreeAt_sound Shard16.box7 Shard16.tree7 Shard16.ok7) rfl rfl

private def box234 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node234 : Good box234 :=
  join 1 (raw 525 511) node233 (checkMixedTreeAt_sound Shard31.box4 Shard31.tree4 Shard31.ok4) rfl rfl

private def box235 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 525 127))⟩
private theorem node235 : Good box235 :=
  join 4 (raw 875 255) (checkMixedTreeAt_sound Shard03.box8 Shard03.tree8 Shard03.ok8) (checkMixedTreeAt_sound Shard21.box6 Shard21.tree6 Shard21.ok6) rfl rfl

private def box236 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node236 : Good box236 :=
  join 2 (raw 525 511) node235 (checkMixedTreeAt_sound Shard09.box9 Shard09.tree9 Shard09.ok9) rfl rfl

private def box237 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node237 : Good box237 :=
  join 1 (raw 525 511) node236 (checkMixedTreeAt_sound Shard15.box7 Shard15.tree7 Shard15.ok7) rfl rfl

private def box238 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node238 : Good box238 :=
  join 3 (raw 525 255) node234 node237 rfl rfl

private def box239 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node239 : Good box239 :=
  join 4 (raw 525 127) node238 (checkMixedTreeAt_sound Shard29.box6 Shard29.tree6 Shard29.ok6) rfl rfl

private def box240 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node240 : Good box240 :=
  join 0 (raw 23 79) node232 node239 rfl rfl

private def box241 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node241 : Good box241 :=
  join 0 (raw 23 39) node240 (checkMixedTreeAt_sound Shard13.box6 Shard13.tree6 Shard13.ok6) rfl rfl

private def box242 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node242 : Good box242 :=
  join 1 (raw 175 255) node229 node241 rfl rfl

private def box243 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node243 : Good box243 :=
  join 3 (raw 175 127) node213 node242 rfl rfl

private def box244 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node244 : Good box244 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard14.box10 Shard14.tree10 Shard14.ok10) (checkMixedTreeAt_sound Shard01.box5 Shard01.tree5 Shard01.ok5) rfl rfl

private def box245 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node245 : Good box245 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard01.box6 Shard01.tree6 Shard01.ok6) (checkMixedTreeAt_sound Shard15.box8 Shard15.tree8 Shard15.ok8) rfl rfl

private def box246 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node246 : Good box246 :=
  join 0 (raw 175 1023) node244 node245 rfl rfl

private def box247 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node247 : Good box247 :=
  join 4 (raw 525 127) node246 (checkMixedTreeAt_sound Shard20.box7 Shard20.tree7 Shard20.ok7) rfl rfl

private def box248 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node248 : Good box248 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard01.box4 Shard01.tree4 Shard01.ok4) node247 rfl rfl

private def box249 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 127))⟩
private theorem node249 : Good box249 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box11 Shard14.tree11 Shard14.ok11) (checkMixedTreeAt_sound Shard07.box8 Shard07.tree8 Shard07.ok8) rfl rfl

private def box250 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 127))⟩
private theorem node250 : Good box250 :=
  join 0 (raw 525 1023) node249 (checkMixedTreeAt_sound Shard12.box6 Shard12.tree6 Shard12.ok6) rfl rfl

private def box251 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node251 : Good box251 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard28.box8 Shard28.tree8 Shard28.ok8) (checkMixedTreeAt_sound Shard29.box7 Shard29.tree7 Shard29.ok7) rfl rfl

private def box252 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node252 : Good box252 :=
  join 0 (raw 525 1023) node251 (checkMixedTreeAt_sound Shard18.box10 Shard18.tree10 Shard18.ok10) rfl rfl

private def box253 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node253 : Good box253 :=
  join 3 (raw 525 255) node250 node252 rfl rfl

private def box254 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node254 : Good box254 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard10.box9 Shard10.tree9 Shard10.ok9) (checkMixedTreeAt_sound Shard23.box8 Shard23.tree8 Shard23.ok8) rfl rfl

private def box255 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node255 : Good box255 :=
  join 0 (raw 525 1023) node254 (checkMixedTreeAt_sound Shard20.box8 Shard20.tree8 Shard20.ok8) rfl rfl

private def box256 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node256 : Good box256 :=
  join 2 (raw 525 255) node253 node255 rfl rfl

private def box257 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node257 : Good box257 :=
  join 4 (raw 525 127) node256 (checkMixedTreeAt_sound Shard12.box7 Shard12.tree7 Shard12.ok7) rfl rfl

private def box258 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node258 : Good box258 :=
  join 0 (raw 175 511) node248 node257 rfl rfl

private def box259 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node259 : Good box259 :=
  join 3 (raw 525 255) (checkMixedTreeAt_sound Shard03.box9 Shard03.tree9 Shard03.ok9) (checkMixedTreeAt_sound Shard30.box5 Shard30.tree5 Shard30.ok5) rfl rfl

private def box260 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node260 : Good box260 :=
  join 2 (raw 525 255) node259 (checkMixedTreeAt_sound Shard20.box9 Shard20.tree9 Shard20.ok9) rfl rfl

private def box261 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node261 : Good box261 :=
  join 4 (raw 525 127) node260 (checkMixedTreeAt_sound Shard30.box6 Shard30.tree6 Shard30.ok6) rfl rfl

private def box262 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node262 : Good box262 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard13.box7 Shard13.tree7 Shard13.ok7) (checkMixedTreeAt_sound Shard06.box8 Shard06.tree8 Shard06.ok8) rfl rfl

private def box263 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node263 : Good box263 :=
  join 4 (raw 525 127) node262 (checkMixedTreeAt_sound Shard09.box10 Shard09.tree10 Shard09.ok10) rfl rfl

private def box264 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node264 : Good box264 :=
  join 0 (raw 23 79) node261 node263 rfl rfl

private def box265 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node265 : Good box265 :=
  join 0 (raw 23 39) node264 (checkMixedTreeAt_sound Shard13.box8 Shard13.tree8 Shard13.ok8) rfl rfl

private def box266 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node266 : Good box266 :=
  join 1 (raw 175 255) node258 node265 rfl rfl

private def box267 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node267 : Good box267 :=
  join 2 (raw 175 127) node243 node266 rfl rfl

private def box268 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node268 : Good box268 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard05.box7 Shard05.tree7 Shard05.ok7) (checkMixedTreeAt_sound Shard20.box10 Shard20.tree10 Shard20.ok10) rfl rfl

private def box269 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node269 : Good box269 :=
  join 4 (raw 525 127) node268 (checkMixedTreeAt_sound Shard09.box11 Shard09.tree11 Shard09.ok11) rfl rfl

private def box270 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node270 : Good box270 :=
  join 0 (raw 23 79) node269 (checkMixedTreeAt_sound Shard31.box5 Shard31.tree5 Shard31.ok5) rfl rfl

private def box271 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node271 : Good box271 :=
  join 0 (raw 23 39) node270 (checkMixedTreeAt_sound Shard07.box9 Shard07.tree9 Shard07.ok9) rfl rfl

private def box272 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node272 : Good box272 :=
  join 1 (raw 2 0) node271 (checkMixedTreeAt_sound Shard28.box9 Shard28.tree9 Shard28.ok9) rfl rfl

private def box273 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node273 : Good box273 :=
  join 1 (raw 175 127) node267 node272 rfl rfl

private def box274 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node274 : Good box274 :=
  join 0 (raw 23 19) node273 (checkMixedTreeAt_sound Shard16.box8 Shard16.tree8 Shard16.ok8) rfl rfl

private def box275 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node275 : Good box275 :=
  join 0 (raw 175 127) node274 (checkMixedTreeAt_sound Shard21.box7 Shard21.tree7 Shard21.ok7) rfl rfl

private def box276 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node276 : Good box276 :=
  join 4 (raw 175 63) node200 node275 rfl rfl

private def box277 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31))⟩
private theorem node277 : Good box277 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard25.box8 Shard25.tree8 Shard25.ok8) (checkMixedTreeAt_sound Shard15.box9 Shard15.tree9 Shard15.ok9) rfl rfl

private def box278 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31))⟩
private theorem node278 : Good box278 :=
  join 0 (raw 175 511) node277 (checkMixedTreeAt_sound Shard02.box2 Shard02.tree2 Shard02.ok2) rfl rfl

private def box279 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 127) (raw 525 127))⟩
private theorem node279 : Good box279 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard02.box3 Shard02.tree3 Shard02.ok3) (checkMixedTreeAt_sound Shard16.box9 Shard16.tree9 Shard16.ok9) rfl rfl

private def box280 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node280 : Good box280 :=
  join 4 (raw 525 127) node279 (checkMixedTreeAt_sound Shard21.box8 Shard21.tree8 Shard21.ok8) rfl rfl

private def box281 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node281 : Good box281 :=
  join 3 (raw 525 127) node280 (checkMixedTreeAt_sound Shard08.box11 Shard08.tree11 Shard08.ok11) rfl rfl

private def box282 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node282 : Good box282 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box9 Shard23.tree9 Shard23.ok9) node281 rfl rfl

private def box283 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node283 : Good box283 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard02.box4 Shard02.tree4 Shard02.ok4) (checkMixedTreeAt_sound Shard32.box10 Shard32.tree10 Shard32.ok10) rfl rfl

private def box284 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node284 : Good box284 :=
  join 3 (raw 525 127) node283 (checkMixedTreeAt_sound Shard04.box6 Shard04.tree6 Shard04.ok6) rfl rfl

private def box285 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node285 : Good box285 :=
  join 0 (raw 175 511) node282 node284 rfl rfl

private def box286 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node286 : Good box286 :=
  join 2 (raw 175 255) node278 node285 rfl rfl

private def box287 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node287 : Good box287 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard02.box5 Shard02.tree5 Shard02.ok5) (checkMixedTreeAt_sound Shard07.box10 Shard07.tree10 Shard07.ok10) rfl rfl

private def box288 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node288 : Good box288 :=
  join 3 (raw 525 127) node287 (checkMixedTreeAt_sound Shard12.box8 Shard12.tree8 Shard12.ok8) rfl rfl

private def box289 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node289 : Good box289 :=
  join 3 (raw 525 127) (checkMixedTreeAt_sound Shard24.box9 Shard24.tree9 Shard24.ok9) (checkMixedTreeAt_sound Shard19.box10 Shard19.tree10 Shard19.ok10) rfl rfl

private def box290 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node290 : Good box290 :=
  join 0 (raw 23 79) node288 node289 rfl rfl

private def box291 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node291 : Good box291 :=
  join 0 (raw 23 39) node290 (checkMixedTreeAt_sound Shard22.box13 Shard22.tree13 Shard22.ok13) rfl rfl

private def box292 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node292 : Good box292 :=
  join 1 (raw 175 255) node286 node291 rfl rfl

private def box293 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node293 : Good box293 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard18.box11 Shard18.tree11 Shard18.ok11) (checkMixedTreeAt_sound Shard13.box9 Shard13.tree9 Shard13.ok9) rfl rfl

private def box294 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node294 : Good box294 :=
  join 0 (raw 175 1023) node293 (checkMixedTreeAt_sound Shard05.box8 Shard05.tree8 Shard05.ok8) rfl rfl

private def box295 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node295 : Good box295 :=
  join 4 (raw 525 127) node294 (checkMixedTreeAt_sound Shard15.box10 Shard15.tree10 Shard15.ok10) rfl rfl

private def box296 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node296 : Good box296 :=
  join 3 (raw 525 127) node295 (checkMixedTreeAt_sound Shard04.box7 Shard04.tree7 Shard04.ok7) rfl rfl

private def box297 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node297 : Good box297 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box10 Shard23.tree10 Shard23.ok10) node296 rfl rfl

private def box298 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node298 : Good box298 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard29.box8 Shard29.tree8 Shard29.ok8) (checkMixedTreeAt_sound Shard11.box6 Shard11.tree6 Shard11.ok6) rfl rfl

private def box299 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node299 : Good box299 :=
  join 0 (raw 525 1023) node298 (checkMixedTreeAt_sound Shard15.box11 Shard15.tree11 Shard15.ok11) rfl rfl

private def box300 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node300 : Good box300 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard26.box8 Shard26.tree8 Shard26.ok8) node299 rfl rfl

private def box301 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node301 : Good box301 :=
  join 4 (raw 525 127) node300 (checkMixedTreeAt_sound Shard21.box9 Shard21.tree9 Shard21.ok9) rfl rfl

private def box302 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node302 : Good box302 :=
  join 3 (raw 525 127) node301 (checkMixedTreeAt_sound Shard09.box12 Shard09.tree12 Shard09.ok12) rfl rfl

private def box303 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node303 : Good box303 :=
  join 0 (raw 175 511) node297 node302 rfl rfl

private def box304 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node304 : Good box304 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard27.box7 Shard27.tree7 Shard27.ok7) (checkMixedTreeAt_sound Shard30.box7 Shard30.tree7 Shard30.ok7) rfl rfl

private def box305 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node305 : Good box305 :=
  join 4 (raw 525 127) node304 (checkMixedTreeAt_sound Shard32.box11 Shard32.tree11 Shard32.ok11) rfl rfl

private def box306 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node306 : Good box306 :=
  join 3 (raw 525 127) node305 (checkMixedTreeAt_sound Shard29.box9 Shard29.tree9 Shard29.ok9) rfl rfl

private def box307 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node307 : Good box307 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard12.box9 Shard12.tree9 Shard12.ok9) (checkMixedTreeAt_sound Shard20.box11 Shard20.tree11 Shard20.ok11) rfl rfl

private def box308 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node308 : Good box308 :=
  join 3 (raw 525 127) node307 (checkMixedTreeAt_sound Shard30.box8 Shard30.tree8 Shard30.ok8) rfl rfl

private def box309 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node309 : Good box309 :=
  join 0 (raw 23 79) node306 node308 rfl rfl

private def box310 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node310 : Good box310 :=
  join 0 (raw 23 39) node309 (checkMixedTreeAt_sound Shard31.box6 Shard31.tree6 Shard31.ok6) rfl rfl

private def box311 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node311 : Good box311 :=
  join 1 (raw 175 255) node303 node310 rfl rfl

private def box312 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node312 : Good box312 :=
  join 2 (raw 175 127) node292 node311 rfl rfl

private def box313 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node313 : Good box313 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard01.box7 Shard01.tree7 Shard01.ok7) (checkMixedTreeAt_sound Shard02.box6 Shard02.tree6 Shard02.ok6) rfl rfl

private def box314 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node314 : Good box314 :=
  join 4 (raw 525 127) node313 (checkMixedTreeAt_sound Shard08.box12 Shard08.tree12 Shard08.ok12) rfl rfl

private def box315 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node315 : Good box315 :=
  join 3 (raw 525 127) node314 (checkMixedTreeAt_sound Shard16.box10 Shard16.tree10 Shard16.ok10) rfl rfl

private def box316 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node316 : Good box316 :=
  join 0 (raw 23 79) node315 (checkMixedTreeAt_sound Shard18.box12 Shard18.tree12 Shard18.ok12) rfl rfl

private def box317 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node317 : Good box317 :=
  join 0 (raw 23 39) node316 (checkMixedTreeAt_sound Shard03.box10 Shard03.tree10 Shard03.ok10) rfl rfl

private def box318 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node318 : Good box318 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard25.box9 Shard25.tree9 Shard25.ok9) (checkMixedTreeAt_sound Shard02.box7 Shard02.tree7 Shard02.ok7) rfl rfl

private def box319 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node319 : Good box319 :=
  join 4 (raw 525 127) node318 (checkMixedTreeAt_sound Shard30.box9 Shard30.tree9 Shard30.ok9) rfl rfl

private def box320 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node320 : Good box320 :=
  join 3 (raw 525 127) node319 (checkMixedTreeAt_sound Shard10.box10 Shard10.tree10 Shard10.ok10) rfl rfl

private def box321 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node321 : Good box321 :=
  join 0 (raw 23 79) node320 (checkMixedTreeAt_sound Shard05.box9 Shard05.tree9 Shard05.ok9) rfl rfl

private def box322 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node322 : Good box322 :=
  join 0 (raw 23 39) node321 (checkMixedTreeAt_sound Shard06.box9 Shard06.tree9 Shard06.ok9) rfl rfl

private def box323 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node323 : Good box323 :=
  join 1 (raw 2 0) node317 node322 rfl rfl

private def box324 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node324 : Good box324 :=
  join 1 (raw 175 127) node312 node323 rfl rfl

private def box325 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node325 : Good box325 :=
  join 0 (raw 23 19) node324 (checkMixedTreeAt_sound Shard32.box12 Shard32.tree12 Shard32.ok12) rfl rfl

private def box326 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node326 : Good box326 :=
  join 0 (raw 175 127) node325 (checkMixedTreeAt_sound Shard12.box10 Shard12.tree10 Shard12.ok10) rfl rfl

private def box327 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node327 : Good box327 :=
  join 3 (raw 175 63) node276 node326 rfl rfl

private def box328 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node328 : Good box328 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard31.box7 Shard31.tree7 Shard31.ok7) (checkMixedTreeAt_sound Shard19.box11 Shard19.tree11 Shard19.ok11) rfl rfl

private def box329 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node329 : Good box329 :=
  join 4 (raw 525 127) node328 (checkMixedTreeAt_sound Shard16.box11 Shard16.tree11 Shard16.ok11) rfl rfl

private def box330 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node330 : Good box330 :=
  join 3 (raw 525 127) node329 (checkMixedTreeAt_sound Shard31.box8 Shard31.tree8 Shard31.ok8) rfl rfl

private def box331 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node331 : Good box331 :=
  join 2 (raw 525 127) node330 (checkMixedTreeAt_sound Shard20.box12 Shard20.tree12 Shard20.ok12) rfl rfl

private def box332 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node332 : Good box332 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard01.box8 Shard01.tree8 Shard01.ok8) node331 rfl rfl

private def box333 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 525 1023) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node333 : Good box333 :=
  join 2 (raw 875 255) (checkMixedTreeAt_sound Shard22.box14 Shard22.tree14 Shard22.ok14) (checkMixedTreeAt_sound Shard04.box8 Shard04.tree8 Shard04.ok8) rfl rfl

private def box334 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node334 : Good box334 :=
  join 2 (raw 875 255) (checkMixedTreeAt_sound Shard31.box9 Shard31.tree9 Shard31.ok9) (checkMixedTreeAt_sound Shard27.box8 Shard27.tree8 Shard27.ok8) rfl rfl

private def box335 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node335 : Good box335 :=
  join 1 (raw 525 1023) node333 node334 rfl rfl

private def box336 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node336 : Good box336 :=
  join 0 (raw 525 1023) node335 (checkMixedTreeAt_sound Shard02.box8 Shard02.tree8 Shard02.ok8) rfl rfl

private def box337 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node337 : Good box337 :=
  join 4 (raw 525 127) node336 (checkMixedTreeAt_sound Shard11.box7 Shard11.tree7 Shard11.ok7) rfl rfl

private def box338 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node338 : Good box338 :=
  join 3 (raw 525 127) node337 (checkMixedTreeAt_sound Shard06.box10 Shard06.tree10 Shard06.ok10) rfl rfl

private def box339 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node339 : Good box339 :=
  join 2 (raw 525 127) node338 (checkMixedTreeAt_sound Shard12.box11 Shard12.tree11 Shard12.ok11) rfl rfl

private def box340 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node340 : Good box340 :=
  join 0 (raw 175 511) node332 node339 rfl rfl

private def box341 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node341 : Good box341 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard17.box4 Shard17.tree4 Shard17.ok4) (checkMixedTreeAt_sound Shard06.box11 Shard06.tree11 Shard06.ok11) rfl rfl

private def box342 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node342 : Good box342 :=
  join 3 (raw 525 127) node341 (checkMixedTreeAt_sound Shard16.box12 Shard16.tree12 Shard16.ok12) rfl rfl

private def box343 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node343 : Good box343 :=
  join 2 (raw 525 127) node342 (checkMixedTreeAt_sound Shard07.box11 Shard07.tree11 Shard07.ok11) rfl rfl

private def box344 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node344 : Good box344 :=
  join 0 (raw 23 79) node343 (checkMixedTreeAt_sound Shard27.box9 Shard27.tree9 Shard27.ok9) rfl rfl

private def box345 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node345 : Good box345 :=
  join 0 (raw 23 39) node344 (checkMixedTreeAt_sound Shard28.box10 Shard28.tree10 Shard28.ok10) rfl rfl

private def box346 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node346 : Good box346 :=
  join 1 (raw 175 255) node340 node345 rfl rfl

private def box347 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node347 : Good box347 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard11.box8 Shard11.tree8 Shard11.ok8) (checkMixedTreeAt_sound Shard26.box9 Shard26.tree9 Shard26.ok9) rfl rfl

private def box348 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node348 : Good box348 :=
  join 4 (raw 525 127) node347 (checkMixedTreeAt_sound Shard14.box12 Shard14.tree12 Shard14.ok12) rfl rfl

private def box349 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node349 : Good box349 :=
  join 3 (raw 525 127) node348 (checkMixedTreeAt_sound Shard25.box10 Shard25.tree10 Shard25.ok10) rfl rfl

private def box350 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node350 : Good box350 :=
  join 2 (raw 525 127) node349 (checkMixedTreeAt_sound Shard07.box12 Shard07.tree12 Shard07.ok12) rfl rfl

private def box351 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node351 : Good box351 :=
  join 0 (raw 23 79) node350 (checkMixedTreeAt_sound Shard24.box10 Shard24.tree10 Shard24.ok10) rfl rfl

private def box352 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node352 : Good box352 :=
  join 0 (raw 23 39) node351 (checkMixedTreeAt_sound Shard28.box11 Shard28.tree11 Shard28.ok11) rfl rfl

private def box353 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 875 255) (raw 525 127) (raw 525 127))⟩
private theorem node353 : Good box353 :=
  join 3 (raw 875 255) (checkMixedTreeAt_sound Shard17.box5 Shard17.tree5 Shard17.ok5) (checkMixedTreeAt_sound Shard10.box11 Shard10.tree11 Shard10.ok11) rfl rfl

private def box354 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node354 : Good box354 :=
  join 2 (raw 875 255) node353 (checkMixedTreeAt_sound Shard18.box13 Shard18.tree13 Shard18.ok13) rfl rfl

private def box355 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node355 : Good box355 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard06.box12 Shard06.tree12 Shard06.ok12) node354 rfl rfl

private def box356 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 875 255) (raw 525 127) (raw 175 31))⟩
private theorem node356 : Good box356 :=
  join 3 (raw 875 255) (checkMixedTreeAt_sound Shard21.box10 Shard21.tree10 Shard21.ok10) (checkMixedTreeAt_sound Shard13.box10 Shard13.tree10 Shard13.ok10) rfl rfl

private def box357 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node357 : Good box357 :=
  join 2 (raw 875 255) node356 (checkMixedTreeAt_sound Shard29.box10 Shard29.tree10 Shard29.ok10) rfl rfl

private def box358 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node358 : Good box358 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard18.box14 Shard18.tree14 Shard18.ok14) node357 rfl rfl

private def box359 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node359 : Good box359 :=
  join 4 (raw 525 127) node355 node358 rfl rfl

private def box360 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 525 127) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node360 : Good box360 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard14.box13 Shard14.tree13 Shard14.ok13) (checkMixedTreeAt_sound Shard12.box12 Shard12.tree12 Shard12.ok12) rfl rfl

private def box361 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node361 : Good box361 :=
  join 3 (raw 525 127) node359 node360 rfl rfl

private def box362 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node362 : Good box362 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard20.box13 Shard20.tree13 Shard20.ok13) (checkMixedTreeAt_sound Shard09.box13 Shard09.tree13 Shard09.ok13) rfl rfl

private def box363 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node363 : Good box363 :=
  join 2 (raw 525 127) node361 node362 rfl rfl

private def box364 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node364 : Good box364 :=
  join 3 (raw 525 127) (checkMixedTreeAt_sound Shard11.box9 Shard11.tree9 Shard11.ok9) (checkMixedTreeAt_sound Shard01.box9 Shard01.tree9 Shard01.ok9) rfl rfl

private def box365 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 69 159) (raw 175 63) (raw 1225 255) (raw 175 31) (raw 175 31))⟩
private theorem node365 : Good box365 :=
  join 3 (raw 1225 255) (checkMixedTreeAt_sound Shard02.box9 Shard02.tree9 Shard02.ok9) (checkMixedTreeAt_sound Shard14.box14 Shard14.tree14 Shard14.ok14) rfl rfl

private def box366 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 69 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node366 : Good box366 :=
  join 2 (raw 1225 255) node365 (checkMixedTreeAt_sound Shard13.box11 Shard13.tree11 Shard13.ok11) rfl rfl

private def box367 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node367 : Good box367 :=
  join 0 (raw 69 159) node366 (checkMixedTreeAt_sound Shard09.box14 Shard09.tree14 Shard09.ok14) rfl rfl

private def box368 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node368 : Good box368 :=
  join 2 (raw 525 127) node364 node367 rfl rfl

private def box369 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node369 : Good box369 :=
  join 0 (raw 23 79) node363 node368 rfl rfl

private def box370 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node370 : Good box370 :=
  join 0 (raw 23 39) node369 (checkMixedTreeAt_sound Shard13.box12 Shard13.tree12 Shard13.ok12) rfl rfl

private def box371 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node371 : Good box371 :=
  join 1 (raw 2 0) node352 node370 rfl rfl

private def box372 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node372 : Good box372 :=
  join 1 (raw 175 127) node346 node371 rfl rfl

private def box373 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node373 : Good box373 :=
  join 0 (raw 23 19) node372 (checkMixedTreeAt_sound Shard07.box13 Shard07.tree13 Shard07.ok13) rfl rfl

private def box374 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node374 : Good box374 :=
  join 0 (raw 175 127) node373 (checkMixedTreeAt_sound Shard04.box9 Shard04.tree9 Shard04.ok9) rfl rfl

private def box375 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node375 : Good box375 :=
  join 2 (raw 175 63) node327 node374 rfl rfl

private def box376 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node376 : Good box376 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard17.box6 Shard17.tree6 Shard17.ok6) (checkMixedTreeAt_sound Shard17.box7 Shard17.tree7 Shard17.ok7) rfl rfl

private def box377 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node377 : Good box377 :=
  join 1 (raw 525 127) node376 (checkMixedTreeAt_sound Shard19.box12 Shard19.tree12 Shard19.ok12) rfl rfl

private def box378 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 525 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node378 : Good box378 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard27.box10 Shard27.tree10 Shard27.ok10) (checkMixedTreeAt_sound Shard24.box11 Shard24.tree11 Shard24.ok11) rfl rfl

private def box379 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node379 : Good box379 :=
  join 1 (raw 525 127) node378 (checkMixedTreeAt_sound Shard03.box11 Shard03.tree11 Shard03.ok11) rfl rfl

private def box380 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node380 : Good box380 :=
  join 0 (raw 23 79) node377 node379 rfl rfl

private def box381 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node381 : Good box381 :=
  join 0 (raw 23 39) node380 (checkMixedTreeAt_sound Shard17.box8 Shard17.tree8 Shard17.ok8) rfl rfl

private def box382 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node382 : Good box382 :=
  join 0 (raw 23 19) node381 (checkMixedTreeAt_sound Shard25.box11 Shard25.tree11 Shard25.ok11) rfl rfl

private def box383 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node383 : Good box383 :=
  join 0 (raw 175 127) node382 (checkMixedTreeAt_sound Shard10.box12 Shard10.tree12 Shard10.ok12) rfl rfl

private def box384 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node384 : Good box384 :=
  join 1 (raw 175 63) node375 node383 rfl rfl

private def box385 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node385 : Good box385 :=
  join 0 (raw 175 63) node384 (checkMixedTreeAt_sound Shard28.box12 Shard28.tree12 Shard28.ok12) rfl rfl

private def box386 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 15))⟩
private theorem node386 : Good box386 :=
  join 2 (raw 175 255) (checkMixedTreeAt_sound Shard28.box13 Shard28.tree13 Shard28.ok13) (checkMixedTreeAt_sound Shard03.box12 Shard03.tree12 Shard03.ok12) rfl rfl

private def box387 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 15))⟩
private theorem node387 : Good box387 :=
  join 1 (raw 175 255) node386 (checkMixedTreeAt_sound Shard21.box11 Shard21.tree11 Shard21.ok11) rfl rfl

private def box388 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node388 : Good box388 :=
  join 2 (raw 175 255) (checkMixedTreeAt_sound Shard26.box10 Shard26.tree10 Shard26.ok10) (checkMixedTreeAt_sound Shard23.box11 Shard23.tree11 Shard23.ok11) rfl rfl

private def box389 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node389 : Good box389 :=
  join 1 (raw 175 255) node388 (checkMixedTreeAt_sound Shard10.box13 Shard10.tree13 Shard10.ok13) rfl rfl

private def box390 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node390 : Good box390 :=
  join 3 (raw 175 127) node387 node389 rfl rfl

private def box391 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node391 : Good box391 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard16.box13 Shard16.tree13 Shard16.ok13) (checkMixedTreeAt_sound Shard32.box13 Shard32.tree13 Shard32.ok13) rfl rfl

private def box392 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node392 : Good box392 :=
  join 2 (raw 175 127) node390 node391 rfl rfl

private def box393 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node393 : Good box393 :=
  join 1 (raw 175 127) node392 (checkMixedTreeAt_sound Shard19.box13 Shard19.tree13 Shard19.ok13) rfl rfl

private def box394 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node394 : Good box394 :=
  join 0 (raw 23 19) node393 (checkMixedTreeAt_sound Shard18.box15 Shard18.tree15 Shard18.ok15) rfl rfl

private def box395 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node395 : Good box395 :=
  join 0 (raw 175 127) node394 (checkMixedTreeAt_sound Shard13.box13 Shard13.tree13 Shard13.ok13) rfl rfl

private def box396 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 15))⟩
private theorem node396 : Good box396 :=
  join 0 (raw 175 511) (checkMixedTreeAt_sound Shard05.box10 Shard05.tree10 Shard05.ok10) (checkMixedTreeAt_sound Shard22.box15 Shard22.tree15 Shard22.ok15) rfl rfl

private def box397 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 15))⟩
private theorem node397 : Good box397 :=
  join 2 (raw 175 255) node396 (checkMixedTreeAt_sound Shard01.box10 Shard01.tree10 Shard01.ok10) rfl rfl

private def box398 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 15))⟩
private theorem node398 : Good box398 :=
  join 1 (raw 175 255) node397 (checkMixedTreeAt_sound Shard04.box10 Shard04.tree10 Shard04.ok10) rfl rfl

private def box399 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node399 : Good box399 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard17.box9 Shard17.tree9 Shard17.ok9) (checkMixedTreeAt_sound Shard05.box11 Shard05.tree11 Shard05.ok11) rfl rfl

private def box400 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node400 : Good box400 :=
  join 0 (raw 175 511) node399 (checkMixedTreeAt_sound Shard23.box12 Shard23.tree12 Shard23.ok12) rfl rfl

private def box401 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node401 : Good box401 :=
  join 1 (raw 175 255) node400 (checkMixedTreeAt_sound Shard20.box14 Shard20.tree14 Shard20.ok14) rfl rfl

private def box402 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node402 : Good box402 :=
  join 2 (raw 175 127) node398 node401 rfl rfl

private def box403 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node403 : Good box403 :=
  join 1 (raw 175 127) node402 (checkMixedTreeAt_sound Shard28.box14 Shard28.tree14 Shard28.ok14) rfl rfl

private def box404 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node404 : Good box404 :=
  join 0 (raw 23 19) node403 (checkMixedTreeAt_sound Shard15.box12 Shard15.tree12 Shard15.ok12) rfl rfl

private def box405 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node405 : Good box405 :=
  join 0 (raw 175 127) node404 (checkMixedTreeAt_sound Shard20.box15 Shard20.tree15 Shard20.ok15) rfl rfl

private def box406 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node406 : Good box406 :=
  join 3 (raw 175 63) node395 node405 rfl rfl

private def box407 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node407 : Good box407 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard04.box11 Shard04.tree11 Shard04.ok11) (checkMixedTreeAt_sound Shard29.box11 Shard29.tree11 Shard29.ok11) rfl rfl

private def box408 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node408 : Good box408 :=
  join 0 (raw 175 511) node407 (checkMixedTreeAt_sound Shard05.box12 Shard05.tree12 Shard05.ok12) rfl rfl

private def box409 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node409 : Good box409 :=
  join 0 (raw 23 79) (checkMixedTreeAt_sound Shard30.box10 Shard30.tree10 Shard30.ok10) (checkMixedTreeAt_sound Shard23.box13 Shard23.tree13 Shard23.ok13) rfl rfl

private def box410 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node410 : Good box410 :=
  join 0 (raw 23 39) node409 (checkMixedTreeAt_sound Shard14.box15 Shard14.tree15 Shard14.ok15) rfl rfl

private def box411 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node411 : Good box411 :=
  join 1 (raw 175 255) node408 node410 rfl rfl

private def box412 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node412 : Good box412 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard11.box10 Shard11.tree10 Shard11.ok10) (checkMixedTreeAt_sound Shard04.box12 Shard04.tree12 Shard04.ok12) rfl rfl

private def box413 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node413 : Good box413 :=
  join 4 (raw 525 63) node412 (checkMixedTreeAt_sound Shard02.box10 Shard02.tree10 Shard02.ok10) rfl rfl

private def box414 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node414 : Good box414 :=
  join 0 (raw 23 79) node413 (checkMixedTreeAt_sound Shard32.box14 Shard32.tree14 Shard32.ok14) rfl rfl

private def box415 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node415 : Good box415 :=
  join 0 (raw 23 39) node414 (checkMixedTreeAt_sound Shard08.box13 Shard08.tree13 Shard08.ok13) rfl rfl

private def box416 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node416 : Good box416 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard07.box14 Shard07.tree14 Shard07.ok14) node415 rfl rfl

private def box417 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node417 : Good box417 :=
  join 1 (raw 175 127) node411 node416 rfl rfl

private def box418 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node418 : Good box418 :=
  join 0 (raw 23 19) node417 (checkMixedTreeAt_sound Shard30.box11 Shard30.tree11 Shard30.ok11) rfl rfl

private def box419 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node419 : Good box419 :=
  join 0 (raw 175 127) node418 (checkMixedTreeAt_sound Shard16.box14 Shard16.tree14 Shard16.ok14) rfl rfl

private def box420 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node420 : Good box420 :=
  join 2 (raw 175 63) node406 node419 rfl rfl

private def box421 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node421 : Good box421 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard17.box10 Shard17.tree10 Shard17.ok10) (checkMixedTreeAt_sound Shard05.box13 Shard05.tree13 Shard05.ok13) rfl rfl

private def box422 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node422 : Good box422 :=
  join 1 (raw 525 127) node421 (checkMixedTreeAt_sound Shard21.box12 Shard21.tree12 Shard21.ok12) rfl rfl

private def box423 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node423 : Good box423 :=
  join 4 (raw 525 63) node422 (checkMixedTreeAt_sound Shard14.box16 Shard14.tree16 Shard14.ok16) rfl rfl

private def box424 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node424 : Good box424 :=
  join 0 (raw 23 79) node423 (checkMixedTreeAt_sound Shard13.box14 Shard13.tree14 Shard13.ok14) rfl rfl

private def box425 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node425 : Good box425 :=
  join 0 (raw 23 39) node424 (checkMixedTreeAt_sound Shard23.box14 Shard23.tree14 Shard23.ok14) rfl rfl

private def box426 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node426 : Good box426 :=
  join 0 (raw 23 19) node425 (checkMixedTreeAt_sound Shard32.box15 Shard32.tree15 Shard32.ok15) rfl rfl

private def box427 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node427 : Good box427 :=
  join 0 (raw 175 127) node426 (checkMixedTreeAt_sound Shard12.box13 Shard12.tree13 Shard12.ok13) rfl rfl

private def box428 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node428 : Good box428 :=
  join 1 (raw 175 63) node420 node427 rfl rfl

private def box429 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node429 : Good box429 :=
  join 0 (raw 175 63) node428 (checkMixedTreeAt_sound Shard09.box15 Shard09.tree15 Shard09.ok15) rfl rfl

private def box430 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node430 : Good box430 :=
  join 4 (raw 175 31) node385 node429 rfl rfl

private def box431 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 15) (raw 175 15))⟩
private theorem node431 : Good box431 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard26.box11 Shard26.tree11 Shard26.ok11) (checkMixedTreeAt_sound Shard03.box13 Shard03.tree13 Shard03.ok13) rfl rfl

private def box432 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node432 : Good box432 :=
  join 2 (raw 175 127) node431 (checkMixedTreeAt_sound Shard15.box13 Shard15.tree13 Shard15.ok13) rfl rfl

private def box433 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node433 : Good box433 :=
  join 1 (raw 175 127) node432 (checkMixedTreeAt_sound Shard02.box11 Shard02.tree11 Shard02.ok11) rfl rfl

private def box434 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node434 : Good box434 :=
  join 0 (raw 23 19) node433 (checkMixedTreeAt_sound Shard07.box15 Shard07.tree15 Shard07.ok15) rfl rfl

private def box435 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node435 : Good box435 :=
  join 0 (raw 175 127) node434 (checkMixedTreeAt_sound Shard04.box13 Shard04.tree13 Shard04.ok13) rfl rfl

private def box436 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node436 : Good box436 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard31.box10 Shard31.tree10 Shard31.ok10) (checkMixedTreeAt_sound Shard21.box13 Shard21.tree13 Shard21.ok13) rfl rfl

private def box437 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node437 : Good box437 :=
  join 0 (raw 175 511) node436 (checkMixedTreeAt_sound Shard19.box14 Shard19.tree14 Shard19.ok14) rfl rfl

private def box438 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node438 : Good box438 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard28.box15 Shard28.tree15 Shard28.ok15) (checkMixedTreeAt_sound Shard07.box16 Shard07.tree16 Shard07.ok16) rfl rfl

private def box439 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node439 : Good box439 :=
  join 1 (raw 175 255) node437 node438 rfl rfl

private def box440 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node440 : Good box440 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard04.box14 Shard04.tree14 Shard04.ok14) (checkMixedTreeAt_sound Shard31.box11 Shard31.tree11 Shard31.ok11) rfl rfl

private def box441 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 175 15))⟩
private theorem node441 : Good box441 :=
  join 4 (raw 525 63) node440 (checkMixedTreeAt_sound Shard26.box12 Shard26.tree12 Shard26.ok12) rfl rfl

private def box442 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node442 : Good box442 :=
  join 3 (raw 525 63) node441 (checkMixedTreeAt_sound Shard11.box11 Shard11.tree11 Shard11.ok11) rfl rfl

private def box443 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node443 : Good box443 :=
  join 0 (raw 23 79) node442 (checkMixedTreeAt_sound Shard31.box12 Shard31.tree12 Shard31.ok12) rfl rfl

private def box444 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node444 : Good box444 :=
  join 0 (raw 23 39) node443 (checkMixedTreeAt_sound Shard02.box12 Shard02.tree12 Shard02.ok12) rfl rfl

private def box445 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node445 : Good box445 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard15.box14 Shard15.tree14 Shard15.ok14) node444 rfl rfl

private def box446 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node446 : Good box446 :=
  join 1 (raw 175 127) node439 node445 rfl rfl

private def box447 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node447 : Good box447 :=
  join 0 (raw 23 19) node446 (checkMixedTreeAt_sound Shard19.box15 Shard19.tree15 Shard19.ok15) rfl rfl

private def box448 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node448 : Good box448 :=
  join 0 (raw 175 127) node447 (checkMixedTreeAt_sound Shard03.box14 Shard03.tree14 Shard03.ok14) rfl rfl

private def box449 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node449 : Good box449 :=
  join 2 (raw 175 63) node435 node448 rfl rfl

private def box450 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node450 : Good box450 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard04.box15 Shard04.tree15 Shard04.ok15) (checkMixedTreeAt_sound Shard09.box16 Shard09.tree16 Shard09.ok16) rfl rfl

private def box451 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node451 : Good box451 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard30.box12 Shard30.tree12 Shard30.ok12) node450 rfl rfl

private def box452 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node452 : Good box452 :=
  join 1 (raw 525 127) node451 (checkMixedTreeAt_sound Shard25.box12 Shard25.tree12 Shard25.ok12) rfl rfl

private def box453 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 525 63) (raw 175 15))⟩
private theorem node453 : Good box453 :=
  join 4 (raw 525 63) node452 (checkMixedTreeAt_sound Shard23.box15 Shard23.tree15 Shard23.ok15) rfl rfl

private def box454 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node454 : Good box454 :=
  join 3 (raw 525 63) node453 (checkMixedTreeAt_sound Shard11.box12 Shard11.tree12 Shard11.ok12) rfl rfl

private def box455 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node455 : Good box455 :=
  join 0 (raw 23 79) node454 (checkMixedTreeAt_sound Shard13.box15 Shard13.tree15 Shard13.ok15) rfl rfl

private def box456 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node456 : Good box456 :=
  join 0 (raw 23 39) node455 (checkMixedTreeAt_sound Shard04.box16 Shard04.tree16 Shard04.ok16) rfl rfl

private def box457 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node457 : Good box457 :=
  join 0 (raw 23 19) node456 (checkMixedTreeAt_sound Shard10.box14 Shard10.tree14 Shard10.ok14) rfl rfl

private def box458 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node458 : Good box458 :=
  join 0 (raw 175 127) node457 (checkMixedTreeAt_sound Shard28.box16 Shard28.tree16 Shard28.ok16) rfl rfl

private def box459 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node459 : Good box459 :=
  join 1 (raw 175 63) node449 node458 rfl rfl

private def box460 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node460 : Good box460 :=
  join 0 (raw 175 63) node459 (checkMixedTreeAt_sound Shard18.box16 Shard18.tree16 Shard18.ok16) rfl rfl

private def box461 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node461 : Good box461 :=
  join 3 (raw 175 31) node430 node460 rfl rfl

private def box462 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node462 : Good box462 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard12.box14 Shard12.tree14 Shard12.ok14) (checkMixedTreeAt_sound Shard11.box13 Shard11.tree13 Shard11.ok13) rfl rfl

private def box463 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node463 : Good box463 :=
  join 0 (raw 175 511) node462 (checkMixedTreeAt_sound Shard14.box17 Shard14.tree17 Shard14.ok17) rfl rfl

private def box464 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node464 : Good box464 :=
  join 1 (raw 175 255) node463 (checkMixedTreeAt_sound Shard15.box15 Shard15.tree15 Shard15.ok15) rfl rfl

private def box465 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node465 : Good box465 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard27.box11 Shard27.tree11 Shard27.ok11) (checkMixedTreeAt_sound Shard05.box14 Shard05.tree14 Shard05.ok14) rfl rfl

private def box466 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node466 : Good box466 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard29.box13 Shard29.tree13 Shard29.ok13) (checkMixedTreeAt_sound Shard24.box12 Shard24.tree12 Shard24.ok12) rfl rfl

private def box467 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node467 : Good box467 :=
  join 3 (raw 875 127) node466 (checkMixedTreeAt_sound Shard09.box17 Shard09.tree17 Shard09.ok17) rfl rfl

private def box468 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node468 : Good box468 :=
  join 2 (raw 875 127) node467 (checkMixedTreeAt_sound Shard11.box14 Shard11.tree14 Shard11.ok14) rfl rfl

private def box469 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node469 : Good box469 :=
  join 0 (raw 23 159) node465 node468 rfl rfl

private def box470 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node470 : Good box470 :=
  join 4 (raw 525 63) node469 (checkMixedTreeAt_sound Shard30.box13 Shard30.tree13 Shard30.ok13) rfl rfl

private def box471 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node471 : Good box471 :=
  join 3 (raw 525 63) node470 (checkMixedTreeAt_sound Shard20.box16 Shard20.tree16 Shard20.ok16) rfl rfl

private def box472 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node472 : Good box472 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard07.box17 Shard07.tree17 Shard07.ok17) (checkMixedTreeAt_sound Shard24.box13 Shard24.tree13 Shard24.ok13) rfl rfl

private def box473 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node473 : Good box473 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard15.box16 Shard15.tree16 Shard15.ok16) node472 rfl rfl

private def box474 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node474 : Good box474 :=
  join 2 (raw 525 63) node471 node473 rfl rfl

private def box475 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node475 : Good box475 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard06.box13 Shard06.tree13 Shard06.ok13) (checkMixedTreeAt_sound Shard21.box14 Shard21.tree14 Shard21.ok14) rfl rfl

private def box476 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node476 : Good box476 :=
  join 3 (raw 875 127) node475 (checkMixedTreeAt_sound Shard32.box16 Shard32.tree16 Shard32.ok16) rfl rfl

private def box477 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node477 : Good box477 :=
  join 2 (raw 875 127) node476 (checkMixedTreeAt_sound Shard22.box16 Shard22.tree16 Shard22.ok16) rfl rfl

private def box478 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node478 : Good box478 :=
  join 4 (raw 525 63) node477 (checkMixedTreeAt_sound Shard17.box11 Shard17.tree11 Shard17.ok11) rfl rfl

private def box479 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node479 : Good box479 :=
  join 3 (raw 525 63) node478 (checkMixedTreeAt_sound Shard06.box14 Shard06.tree14 Shard06.ok14) rfl rfl

private def box480 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node480 : Good box480 :=
  join 2 (raw 525 63) node479 (checkMixedTreeAt_sound Shard25.box13 Shard25.tree13 Shard25.ok13) rfl rfl

private def box481 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node481 : Good box481 :=
  join 0 (raw 23 79) node474 node480 rfl rfl

private def box482 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node482 : Good box482 :=
  join 0 (raw 23 39) node481 (checkMixedTreeAt_sound Shard02.box13 Shard02.tree13 Shard02.ok13) rfl rfl

private def box483 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node483 : Good box483 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard29.box12 Shard29.tree12 Shard29.ok12) node482 rfl rfl

private def box484 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node484 : Good box484 :=
  join 1 (raw 175 127) node464 node483 rfl rfl

private def box485 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node485 : Good box485 :=
  join 0 (raw 23 19) node484 (checkMixedTreeAt_sound Shard13.box16 Shard13.tree16 Shard13.ok16) rfl rfl

private def box486 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node486 : Good box486 :=
  join 0 (raw 175 127) node485 (checkMixedTreeAt_sound Shard15.box17 Shard15.tree17 Shard15.ok17) rfl rfl

private def box487 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node487 : Good box487 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard05.box15 Shard05.tree15 Shard05.ok15) (checkMixedTreeAt_sound Shard03.box15 Shard03.tree15 Shard03.ok15) rfl rfl

private def box488 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node488 : Good box488 :=
  join 3 (raw 875 127) node487 (checkMixedTreeAt_sound Shard18.box17 Shard18.tree17 Shard18.ok17) rfl rfl

private def box489 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 1925 255) (raw 1925 255))⟩
private theorem node489 : Good box489 :=
  join 1 (raw 1575 511) (checkMixedTreeAt_sound Shard15.box18 Shard15.tree18 Shard15.ok18) (checkMixedTreeAt_sound Shard12.box15 Shard12.tree15 Shard12.ok15) rfl rfl

private def box490 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 1925 255) (raw 525 63))⟩
private theorem node490 : Good box490 :=
  join 4 (raw 1925 255) node489 (checkMixedTreeAt_sound Shard05.box16 Shard05.tree16 Shard05.ok16) rfl rfl

private def box491 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 525 63) (raw 525 63))⟩
private theorem node491 : Good box491 :=
  join 3 (raw 1925 255) node490 (checkMixedTreeAt_sound Shard19.box16 Shard19.tree16 Shard19.ok16) rfl rfl

private def box492 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node492 : Good box492 :=
  join 2 (raw 1925 255) node491 (checkMixedTreeAt_sound Shard29.box14 Shard29.tree14 Shard29.ok14) rfl rfl

private def box493 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node493 : Good box493 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard23.box16 Shard23.tree16 Shard23.ok16) node492 rfl rfl

private def box494 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node494 : Good box494 :=
  join 1 (raw 875 255) node493 (checkMixedTreeAt_sound Shard03.box16 Shard03.tree16 Shard03.ok16) rfl rfl

private def box495 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node495 : Good box495 :=
  join 2 (raw 875 127) node488 node494 rfl rfl

private def box496 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node496 : Good box496 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard25.box14 Shard25.tree14 Shard25.ok14) (checkMixedTreeAt_sound Shard16.box15 Shard16.tree15 Shard16.ok15) rfl rfl

private def box497 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node497 : Good box497 :=
  join 3 (raw 875 127) node496 (checkMixedTreeAt_sound Shard12.box16 Shard12.tree16 Shard12.ok16) rfl rfl

private def box498 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node498 : Good box498 :=
  join 2 (raw 875 127) node497 (checkMixedTreeAt_sound Shard08.box14 Shard08.tree14 Shard08.ok14) rfl rfl

private def box499 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node499 : Good box499 :=
  join 0 (raw 23 159) node495 node498 rfl rfl

private def box500 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node500 : Good box500 :=
  join 1 (raw 525 127) node499 (checkMixedTreeAt_sound Shard27.box12 Shard27.tree12 Shard27.ok12) rfl rfl

private def box501 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node501 : Good box501 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard05.box17 Shard05.tree17 Shard05.ok17) (checkMixedTreeAt_sound Shard22.box17 Shard22.tree17 Shard22.ok17) rfl rfl

private def box502 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node502 : Good box502 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard01.box11 Shard01.tree11 Shard01.ok11) node501 rfl rfl

private def box503 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node503 : Good box503 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard08.box15 Shard08.tree15 Shard08.ok15) node502 rfl rfl

private def box504 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node504 : Good box504 :=
  join 1 (raw 525 127) node503 (checkMixedTreeAt_sound Shard01.box12 Shard01.tree12 Shard01.ok12) rfl rfl

private def box505 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node505 : Good box505 :=
  join 4 (raw 525 63) node500 node504 rfl rfl

private def box506 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node506 : Good box506 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard20.box17 Shard20.tree17 Shard20.ok17) (checkMixedTreeAt_sound Shard26.box13 Shard26.tree13 Shard26.ok13) rfl rfl

private def box507 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node507 : Good box507 :=
  join 1 (raw 875 255) node506 (checkMixedTreeAt_sound Shard08.box16 Shard08.tree16 Shard08.ok16) rfl rfl

private def box508 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node508 : Good box508 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard27.box13 Shard27.tree13 Shard27.ok13) node507 rfl rfl

private def box509 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node509 : Good box509 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard07.box18 Shard07.tree18 Shard07.ok18) node508 rfl rfl

private def box510 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node510 : Good box510 :=
  join 1 (raw 525 127) node509 (checkMixedTreeAt_sound Shard17.box12 Shard17.tree12 Shard17.ok12) rfl rfl

private def box511 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node511 : Good box511 :=
  join 3 (raw 525 63) node505 node510 rfl rfl

private def box512 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node512 : Good box512 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard30.box14 Shard30.tree14 Shard30.ok14) (checkMixedTreeAt_sound Shard30.box15 Shard30.tree15 Shard30.ok15) rfl rfl

private def box513 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node513 : Good box513 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard24.box14 Shard24.tree14 Shard24.ok14) node512 rfl rfl

private def box514 : PureBox := ⟨(vec (raw 23 319) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node514 : Good box514 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard30.box16 Shard30.tree16 Shard30.ok16) (checkMixedTreeAt_sound Shard22.box18 Shard22.tree18 Shard22.ok18) rfl rfl

private def box515 : PureBox := ⟨(vec (raw 23 319) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node515 : Good box515 :=
  join 2 (raw 1225 127) node514 (checkMixedTreeAt_sound Shard25.box15 Shard25.tree15 Shard25.ok15) rfl rfl

private def box516 : PureBox := ⟨(vec (0 : Q) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node516 : Good box516 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard19.box17 Shard19.tree17 Shard19.ok17) node515 rfl rfl

private def box517 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node517 : Good box517 :=
  join 1 (raw 875 255) node513 node516 rfl rfl

private def box518 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node518 : Good box518 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard11.box15 Shard11.tree15 Shard11.ok15) (checkMixedTreeAt_sound Shard02.box14 Shard02.tree14 Shard02.ok14) rfl rfl

private def box519 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node519 : Good box519 :=
  join 2 (raw 1225 127) node518 (checkMixedTreeAt_sound Shard06.box15 Shard06.tree15 Shard06.ok15) rfl rfl

private def box520 : PureBox := ⟨(vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node520 : Good box520 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard32.box17 Shard32.tree17 Shard32.ok17) (checkMixedTreeAt_sound Shard14.box18 Shard14.tree18 Shard14.ok18) rfl rfl

private def box521 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node521 : Good box521 :=
  join 1 (raw 875 255) node519 node520 rfl rfl

private def box522 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node522 : Good box522 :=
  join 0 (raw 23 159) node517 node521 rfl rfl

private def box523 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node523 : Good box523 :=
  join 1 (raw 525 127) node522 (checkMixedTreeAt_sound Shard32.box18 Shard32.tree18 Shard32.ok18) rfl rfl

private def box524 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node524 : Good box524 :=
  join 2 (raw 525 63) node511 node523 rfl rfl

private def box525 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node525 : Good box525 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard25.box16 Shard25.tree16 Shard25.ok16) (checkMixedTreeAt_sound Shard06.box16 Shard06.tree16 Shard06.ok16) rfl rfl

private def box526 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node526 : Good box526 :=
  join 3 (raw 875 127) node525 (checkMixedTreeAt_sound Shard27.box14 Shard27.tree14 Shard27.ok14) rfl rfl

private def box527 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node527 : Good box527 :=
  join 2 (raw 875 127) node526 (checkMixedTreeAt_sound Shard01.box13 Shard01.tree13 Shard01.ok13) rfl rfl

private def box528 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node528 : Good box528 :=
  join 1 (raw 525 127) node527 (checkMixedTreeAt_sound Shard06.box17 Shard06.tree17 Shard06.ok17) rfl rfl

private def box529 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node529 : Good box529 :=
  join 4 (raw 525 63) node528 (checkMixedTreeAt_sound Shard12.box17 Shard12.tree17 Shard12.ok17) rfl rfl

private def box530 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node530 : Good box530 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard09.box18 Shard09.tree18 Shard09.ok18) (checkMixedTreeAt_sound Shard23.box17 Shard23.tree17 Shard23.ok17) rfl rfl

private def box531 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node531 : Good box531 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard25.box17 Shard25.tree17 Shard25.ok17) node530 rfl rfl

private def box532 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node532 : Good box532 :=
  join 1 (raw 525 127) node531 (checkMixedTreeAt_sound Shard26.box14 Shard26.tree14 Shard26.ok14) rfl rfl

private def box533 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node533 : Good box533 :=
  join 3 (raw 525 63) node529 node532 rfl rfl

private def box534 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 1225 127) (raw 1225 127) (raw 175 15))⟩
private theorem node534 : Good box534 :=
  join 4 (raw 1225 127) (checkMixedTreeAt_sound Shard16.box16 Shard16.tree16 Shard16.ok16) (checkMixedTreeAt_sound Shard27.box15 Shard27.tree15 Shard27.ok15) rfl rfl

private def box535 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node535 : Good box535 :=
  join 3 (raw 1225 127) node534 (checkMixedTreeAt_sound Shard21.box15 Shard21.tree15 Shard21.ok15) rfl rfl

private def box536 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 1225 127)), (vec (raw 69 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node536 : Good box536 :=
  join 2 (raw 2625 255) (checkMixedTreeAt_sound Shard07.box19 Shard07.tree19 Shard07.ok19) (checkMixedTreeAt_sound Shard16.box17 Shard16.tree17 Shard16.ok17) rfl rfl

private def box537 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node537 : Good box537 :=
  join 2 (raw 1225 127) node535 node536 rfl rfl

private def box538 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node538 : Good box538 :=
  join 0 (raw 69 159) node537 (checkMixedTreeAt_sound Shard14.box19 Shard14.tree19 Shard14.ok19) rfl rfl

private def box539 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 1225 127) (raw 1225 127) (raw 175 15))⟩
private theorem node539 : Good box539 :=
  join 4 (raw 1225 127) (checkMixedTreeAt_sound Shard20.box18 Shard20.tree18 Shard20.ok18) (checkMixedTreeAt_sound Shard12.box18 Shard12.tree18 Shard12.ok18) rfl rfl

private def box540 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node540 : Good box540 :=
  join 3 (raw 1225 127) node539 (checkMixedTreeAt_sound Shard18.box18 Shard18.tree18 Shard18.ok18) rfl rfl

private def box541 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node541 : Good box541 :=
  join 2 (raw 1225 127) node540 (checkMixedTreeAt_sound Shard08.box17 Shard08.tree17 Shard08.ok17) rfl rfl

private def box542 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node542 : Good box542 :=
  join 0 (raw 69 159) node541 (checkMixedTreeAt_sound Shard23.box18 Shard23.tree18 Shard23.ok18) rfl rfl

private def box543 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node543 : Good box543 :=
  join 1 (raw 875 255) node538 node542 rfl rfl

private def box544 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node544 : Good box544 :=
  join 1 (raw 525 127) node543 (checkMixedTreeAt_sound Shard24.box15 Shard24.tree15 Shard24.ok15) rfl rfl

private def box545 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node545 : Good box545 :=
  join 2 (raw 525 63) node533 node544 rfl rfl

private def box546 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node546 : Good box546 :=
  join 0 (raw 23 79) node524 node545 rfl rfl

private def box547 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node547 : Good box547 :=
  join 0 (raw 23 39) node546 (checkMixedTreeAt_sound Shard23.box19 Shard23.tree19 Shard23.ok19) rfl rfl

private def box548 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node548 : Good box548 :=
  join 0 (raw 23 19) node547 (checkMixedTreeAt_sound Shard02.box15 Shard02.tree15 Shard02.ok15) rfl rfl

private def box549 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node549 : Good box549 :=
  join 0 (raw 175 127) node548 (checkMixedTreeAt_sound Shard11.box16 Shard11.tree16 Shard11.ok16) rfl rfl

private def box550 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node550 : Good box550 :=
  join 1 (raw 175 63) node486 node549 rfl rfl

private def box551 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node551 : Good box551 :=
  join 0 (raw 175 63) node550 (checkMixedTreeAt_sound Shard05.box18 Shard05.tree18 Shard05.ok18) rfl rfl

private def box552 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node552 : Good box552 :=
  join 2 (raw 175 31) node461 node551 rfl rfl

private def box553 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node553 : Good box553 :=
  join 1 (raw 175 31) node552 (checkMixedTreeAt_sound Shard22.box19 Shard22.tree19 Shard22.ok19) rfl rfl

private def box554 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node554 : Good box554 :=
  join 0 (raw 175 31) node553 (checkMixedTreeAt_sound Shard31.box13 Shard31.tree13 Shard31.ok13) rfl rfl

private def box555 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7))⟩
private theorem node555 : Good box555 :=
  join 3 (raw 175 63) (checkMixedTreeAt_sound Shard30.box17 Shard30.tree17 Shard30.ok17) (checkMixedTreeAt_sound Shard04.box17 Shard04.tree17 Shard04.ok17) rfl rfl

private def box556 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node556 : Good box556 :=
  join 2 (raw 175 63) node555 (checkMixedTreeAt_sound Shard04.box18 Shard04.tree18 Shard04.ok18) rfl rfl

private def box557 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node557 : Good box557 :=
  join 1 (raw 175 63) node556 (checkMixedTreeAt_sound Shard20.box19 Shard20.tree19 Shard20.ok19) rfl rfl

private def box558 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node558 : Good box558 :=
  join 0 (raw 175 63) node557 (checkMixedTreeAt_sound Shard27.box16 Shard27.tree16 Shard27.ok16) rfl rfl

private def box559 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node559 : Good box559 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard11.box17 Shard11.tree17 Shard11.ok17) (checkMixedTreeAt_sound Shard17.box13 Shard17.tree13 Shard17.ok13) rfl rfl

private def box560 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node560 : Good box560 :=
  join 0 (raw 23 19) node559 (checkMixedTreeAt_sound Shard01.box14 Shard01.tree14 Shard01.ok14) rfl rfl

private def box561 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node561 : Good box561 :=
  join 0 (raw 175 127) node560 (checkMixedTreeAt_sound Shard17.box14 Shard17.tree14 Shard17.ok14) rfl rfl

private def box562 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node562 : Good box562 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard32.box19 Shard32.tree19 Shard32.ok19) (checkMixedTreeAt_sound Shard14.box20 Shard14.tree20 Shard14.ok20) rfl rfl

private def box563 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node563 : Good box563 :=
  join 0 (raw 23 19) node562 (checkMixedTreeAt_sound Shard31.box14 Shard31.tree14 Shard31.ok14) rfl rfl

private def box564 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node564 : Good box564 :=
  join 0 (raw 175 127) node563 (checkMixedTreeAt_sound Shard26.box15 Shard26.tree15 Shard26.ok15) rfl rfl

private def box565 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node565 : Good box565 :=
  join 2 (raw 175 63) node561 node564 rfl rfl

private def box566 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node566 : Good box566 :=
  join 1 (raw 175 63) node565 (checkMixedTreeAt_sound Shard01.box15 Shard01.tree15 Shard01.ok15) rfl rfl

private def box567 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node567 : Good box567 :=
  join 0 (raw 175 63) node566 (checkMixedTreeAt_sound Shard24.box16 Shard24.tree16 Shard24.ok16) rfl rfl

private def box568 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node568 : Good box568 :=
  join 3 (raw 175 31) node558 node567 rfl rfl

private def box569 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node569 : Good box569 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard07.box20 Shard07.tree20 Shard07.ok20) (checkMixedTreeAt_sound Shard05.box19 Shard05.tree19 Shard05.ok19) rfl rfl

private def box570 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node570 : Good box570 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard19.box18 Shard19.tree18 Shard19.ok18) (checkMixedTreeAt_sound Shard22.box20 Shard22.tree20 Shard22.ok20) rfl rfl

private def box571 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node571 : Good box571 :=
  join 1 (raw 175 127) node569 node570 rfl rfl

private def box572 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node572 : Good box572 :=
  join 0 (raw 23 19) node571 (checkMixedTreeAt_sound Shard22.box21 Shard22.tree21 Shard22.ok21) rfl rfl

private def box573 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node573 : Good box573 :=
  join 0 (raw 175 127) node572 (checkMixedTreeAt_sound Shard08.box18 Shard08.tree18 Shard08.ok18) rfl rfl

private def box574 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 1575 127))⟩
private theorem node574 : Good box574 :=
  join 1 (raw 1575 511) (checkMixedTreeAt_sound Shard27.box17 Shard27.tree17 Shard27.ok17) (checkMixedTreeAt_sound Shard19.box19 Shard19.tree19 Shard19.ok19) rfl rfl

private def box575 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node575 : Good box575 :=
  join 4 (raw 1575 127) node574 (checkMixedTreeAt_sound Shard31.box15 Shard31.tree15 Shard31.ok15) rfl rfl

private def box576 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node576 : Good box576 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard01.box16 Shard01.tree16 Shard01.ok16) node575 rfl rfl

private def box577 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node577 : Good box577 :=
  join 1 (raw 875 255) node576 (checkMixedTreeAt_sound Shard14.box21 Shard14.tree21 Shard14.ok21) rfl rfl

private def box578 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node578 : Good box578 :=
  join 4 (raw 875 63) node577 (checkMixedTreeAt_sound Shard05.box20 Shard05.tree20 Shard05.ok20) rfl rfl

private def box579 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node579 : Good box579 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard17.box15 Shard17.tree15 Shard17.ok15) node578 rfl rfl

private def box580 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node580 : Good box580 :=
  join 1 (raw 525 127) node579 (checkMixedTreeAt_sound Shard27.box18 Shard27.tree18 Shard27.ok18) rfl rfl

private def box581 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node581 : Good box581 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard09.box19 Shard09.tree19 Shard09.ok19) node580 rfl rfl

private def box582 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node582 : Good box582 :=
  join 4 (raw 525 31) node581 (checkMixedTreeAt_sound Shard12.box19 Shard12.tree19 Shard12.ok19) rfl rfl

private def box583 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node583 : Good box583 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard08.box19 Shard08.tree19 Shard08.ok19) (checkMixedTreeAt_sound Shard21.box16 Shard21.tree16 Shard21.ok16) rfl rfl

private def box584 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node584 : Good box584 :=
  join 4 (raw 525 31) node583 (checkMixedTreeAt_sound Shard09.box20 Shard09.tree20 Shard09.ok20) rfl rfl

private def box585 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node585 : Good box585 :=
  join 0 (raw 23 79) node582 node584 rfl rfl

private def box586 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node586 : Good box586 :=
  join 0 (raw 23 39) node585 (checkMixedTreeAt_sound Shard03.box17 Shard03.tree17 Shard03.ok17) rfl rfl

private def box587 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node587 : Good box587 :=
  join 0 (raw 23 19) node586 (checkMixedTreeAt_sound Shard31.box16 Shard31.tree16 Shard31.ok16) rfl rfl

private def box588 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node588 : Good box588 :=
  join 0 (raw 175 127) node587 (checkMixedTreeAt_sound Shard29.box15 Shard29.tree15 Shard29.ok15) rfl rfl

private def box589 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node589 : Good box589 :=
  join 1 (raw 175 63) node573 node588 rfl rfl

private def box590 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node590 : Good box590 :=
  join 0 (raw 175 63) node589 (checkMixedTreeAt_sound Shard07.box21 Shard07.tree21 Shard07.ok21) rfl rfl

private def box591 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node591 : Good box591 :=
  join 2 (raw 175 31) node568 node590 rfl rfl

private def box592 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node592 : Good box592 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard04.box19 Shard04.tree19 Shard04.ok19) (checkMixedTreeAt_sound Shard07.box22 Shard07.tree22 Shard07.ok22) rfl rfl

private def box593 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node593 : Good box593 :=
  join 0 (raw 175 63) node592 (checkMixedTreeAt_sound Shard19.box20 Shard19.tree20 Shard19.ok20) rfl rfl

private def box594 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node594 : Good box594 :=
  join 1 (raw 175 31) node591 node593 rfl rfl

private def box595 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node595 : Good box595 :=
  join 0 (raw 175 31) node594 (checkMixedTreeAt_sound Shard01.box17 Shard01.tree17 Shard01.ok17) rfl rfl

private def box596 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node596 : Good box596 :=
  join 4 (raw 175 15) node554 node595 rfl rfl

private def box597 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node597 : Good box597 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard13.box17 Shard13.tree17 Shard13.ok17) (checkMixedTreeAt_sound Shard12.box20 Shard12.tree20 Shard12.ok20) rfl rfl

private def box598 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node598 : Good box598 :=
  join 2 (raw 175 127) (checkMixedTreeAt_sound Shard17.box16 Shard17.tree16 Shard17.ok16) node597 rfl rfl

private def box599 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node599 : Good box599 :=
  join 1 (raw 175 127) node598 (checkMixedTreeAt_sound Shard04.box20 Shard04.tree20 Shard04.ok20) rfl rfl

private def box600 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node600 : Good box600 :=
  join 0 (raw 23 19) node599 (checkMixedTreeAt_sound Shard21.box17 Shard21.tree17 Shard21.ok17) rfl rfl

private def box601 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node601 : Good box601 :=
  join 0 (raw 175 127) node600 (checkMixedTreeAt_sound Shard02.box16 Shard02.tree16 Shard02.ok16) rfl rfl

private def box602 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node602 : Good box602 :=
  join 2 (raw 175 63) node601 (checkMixedTreeAt_sound Shard10.box15 Shard10.tree15 Shard10.ok15) rfl rfl

private def box603 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node603 : Good box603 :=
  join 1 (raw 175 63) node602 (checkMixedTreeAt_sound Shard25.box18 Shard25.tree18 Shard25.ok18) rfl rfl

private def box604 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node604 : Good box604 :=
  join 0 (raw 175 63) node603 (checkMixedTreeAt_sound Shard30.box18 Shard30.tree18 Shard30.ok18) rfl rfl

private def box605 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node605 : Good box605 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard10.box16 Shard10.tree16 Shard10.ok16) (checkMixedTreeAt_sound Shard26.box16 Shard26.tree16 Shard26.ok16) rfl rfl

private def box606 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node606 : Good box606 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard03.box18 Shard03.tree18 Shard03.ok18) (checkMixedTreeAt_sound Shard06.box18 Shard06.tree18 Shard06.ok18) rfl rfl

private def box607 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node607 : Good box607 :=
  join 1 (raw 175 127) node605 node606 rfl rfl

private def box608 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node608 : Good box608 :=
  join 0 (raw 23 19) node607 (checkMixedTreeAt_sound Shard20.box20 Shard20.tree20 Shard20.ok20) rfl rfl

private def box609 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node609 : Good box609 :=
  join 0 (raw 175 127) node608 (checkMixedTreeAt_sound Shard30.box19 Shard30.tree19 Shard30.ok19) rfl rfl

private def box610 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 875 63) (raw 875 63))⟩
private theorem node610 : Good box610 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard31.box17 Shard31.tree17 Shard31.ok17) (checkMixedTreeAt_sound Shard15.box19 Shard15.tree19 Shard15.ok19) rfl rfl

private def box611 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 875 63) (raw 875 63))⟩
private theorem node611 : Good box611 :=
  join 1 (raw 875 255) node610 (checkMixedTreeAt_sound Shard11.box18 Shard11.tree18 Shard11.ok18) rfl rfl

private def box612 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 875 63) (raw 525 31))⟩
private theorem node612 : Good box612 :=
  join 4 (raw 875 63) node611 (checkMixedTreeAt_sound Shard20.box21 Shard20.tree21 Shard20.ok21) rfl rfl

private def box613 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node613 : Good box613 :=
  join 3 (raw 875 63) node612 (checkMixedTreeAt_sound Shard16.box18 Shard16.tree18 Shard16.ok18) rfl rfl

private def box614 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node614 : Good box614 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard29.box16 Shard29.tree16 Shard29.ok16) node613 rfl rfl

private def box615 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node615 : Good box615 :=
  join 1 (raw 525 127) node614 (checkMixedTreeAt_sound Shard10.box17 Shard10.tree17 Shard10.ok17) rfl rfl

private def box616 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node616 : Good box616 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard02.box17 Shard02.tree17 Shard02.ok17) node615 rfl rfl

private def box617 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 175 7))⟩
private theorem node617 : Good box617 :=
  join 4 (raw 525 31) node616 (checkMixedTreeAt_sound Shard01.box18 Shard01.tree18 Shard01.ok18) rfl rfl

private def box618 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node618 : Good box618 :=
  join 3 (raw 525 31) node617 (checkMixedTreeAt_sound Shard04.box21 Shard04.tree21 Shard04.ok21) rfl rfl

private def box619 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node619 : Good box619 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard11.box19 Shard11.tree19 Shard11.ok19) (checkMixedTreeAt_sound Shard19.box21 Shard19.tree21 Shard19.ok21) rfl rfl

private def box620 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 525 31) (raw 175 7))⟩
private theorem node620 : Good box620 :=
  join 4 (raw 525 31) node619 (checkMixedTreeAt_sound Shard19.box22 Shard19.tree22 Shard19.ok22) rfl rfl

private def box621 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node621 : Good box621 :=
  join 3 (raw 525 31) node620 (checkMixedTreeAt_sound Shard03.box19 Shard03.tree19 Shard03.ok19) rfl rfl

private def box622 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node622 : Good box622 :=
  join 0 (raw 23 79) node618 node621 rfl rfl

private def box623 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node623 : Good box623 :=
  join 0 (raw 23 39) node622 (checkMixedTreeAt_sound Shard16.box19 Shard16.tree19 Shard16.ok19) rfl rfl

private def box624 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node624 : Good box624 :=
  join 0 (raw 23 19) node623 (checkMixedTreeAt_sound Shard21.box18 Shard21.tree18 Shard21.ok18) rfl rfl

private def box625 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node625 : Good box625 :=
  join 0 (raw 175 127) node624 (checkMixedTreeAt_sound Shard25.box19 Shard25.tree19 Shard25.ok19) rfl rfl

private def box626 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node626 : Good box626 :=
  join 1 (raw 175 63) node609 node625 rfl rfl

private def box627 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node627 : Good box627 :=
  join 0 (raw 175 63) node626 (checkMixedTreeAt_sound Shard16.box20 Shard16.tree20 Shard16.ok20) rfl rfl

private def box628 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node628 : Good box628 :=
  join 2 (raw 175 31) node604 node627 rfl rfl

private def box629 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node629 : Good box629 :=
  join 1 (raw 175 31) node628 (checkMixedTreeAt_sound Shard05.box21 Shard05.tree21 Shard05.ok21) rfl rfl

private def box630 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node630 : Good box630 :=
  join 0 (raw 175 31) node629 (checkMixedTreeAt_sound Shard32.box20 Shard32.tree20 Shard32.ok20) rfl rfl

private def box631 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node631 : Good box631 :=
  join 3 (raw 175 15) node596 node630 rfl rfl

private def box632 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node632 : Good box632 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard26.box17 Shard26.tree17 Shard26.ok17) (checkMixedTreeAt_sound Shard24.box17 Shard24.tree17 Shard24.ok17) rfl rfl

private def box633 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node633 : Good box633 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard23.box20 Shard23.tree20 Shard23.ok20) (checkMixedTreeAt_sound Shard08.box20 Shard08.tree20 Shard08.ok20) rfl rfl

private def box634 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node634 : Good box634 :=
  join 1 (raw 175 127) node632 node633 rfl rfl

private def box635 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node635 : Good box635 :=
  join 0 (raw 23 19) node634 (checkMixedTreeAt_sound Shard12.box21 Shard12.tree21 Shard12.ok21) rfl rfl

private def box636 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node636 : Good box636 :=
  join 0 (raw 175 127) node635 (checkMixedTreeAt_sound Shard30.box20 Shard30.tree20 Shard30.ok20) rfl rfl

private def box637 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 875 63) (raw 875 63))⟩
private theorem node637 : Good box637 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard09.box21 Shard09.tree21 Shard09.ok21) (checkMixedTreeAt_sound Shard18.box19 Shard18.tree19 Shard18.ok19) rfl rfl

private def box638 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 875 63) (raw 525 31))⟩
private theorem node638 : Good box638 :=
  join 4 (raw 875 63) node637 (checkMixedTreeAt_sound Shard25.box20 Shard25.tree20 Shard25.ok20) rfl rfl

private def box639 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 525 31) (raw 525 31))⟩
private theorem node639 : Good box639 :=
  join 3 (raw 875 63) node638 (checkMixedTreeAt_sound Shard27.box19 Shard27.tree19 Shard27.ok19) rfl rfl

private def box640 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node640 : Good box640 :=
  join 2 (raw 875 63) node639 (checkMixedTreeAt_sound Shard28.box17 Shard28.tree17 Shard28.ok17) rfl rfl

private def box641 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node641 : Good box641 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard05.box22 Shard05.tree22 Shard05.ok22) node640 rfl rfl

private def box642 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node642 : Good box642 :=
  join 1 (raw 525 127) node641 (checkMixedTreeAt_sound Shard10.box18 Shard10.tree18 Shard10.ok18) rfl rfl

private def box643 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 525 31) (raw 175 7))⟩
private theorem node643 : Good box643 :=
  join 4 (raw 525 31) node642 (checkMixedTreeAt_sound Shard02.box18 Shard02.tree18 Shard02.ok18) rfl rfl

private def box644 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 175 7) (raw 175 7))⟩
private theorem node644 : Good box644 :=
  join 3 (raw 525 31) node643 (checkMixedTreeAt_sound Shard01.box19 Shard01.tree19 Shard01.ok19) rfl rfl

private def box645 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node645 : Good box645 :=
  join 2 (raw 525 31) node644 (checkMixedTreeAt_sound Shard18.box20 Shard18.tree20 Shard18.ok20) rfl rfl

private def box646 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 525 31) (raw 525 31) (raw 175 7))⟩
private theorem node646 : Good box646 :=
  join 4 (raw 525 31) (checkMixedTreeAt_sound Shard30.box21 Shard30.tree21 Shard30.ok21) (checkMixedTreeAt_sound Shard25.box21 Shard25.tree21 Shard25.ok21) rfl rfl

private def box647 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 525 31) (raw 175 7) (raw 175 7))⟩
private theorem node647 : Good box647 :=
  join 3 (raw 525 31) node646 (checkMixedTreeAt_sound Shard10.box19 Shard10.tree19 Shard10.ok19) rfl rfl

private def box648 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node648 : Good box648 :=
  join 2 (raw 525 31) node647 (checkMixedTreeAt_sound Shard13.box18 Shard13.tree18 Shard13.ok18) rfl rfl

private def box649 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node649 : Good box649 :=
  join 0 (raw 23 79) node645 node648 rfl rfl

private def box650 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node650 : Good box650 :=
  join 0 (raw 23 39) node649 (checkMixedTreeAt_sound Shard29.box17 Shard29.tree17 Shard29.ok17) rfl rfl

private def box651 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node651 : Good box651 :=
  join 0 (raw 23 19) node650 (checkMixedTreeAt_sound Shard17.box17 Shard17.tree17 Shard17.ok17) rfl rfl

private def box652 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node652 : Good box652 :=
  join 0 (raw 175 127) node651 (checkMixedTreeAt_sound Shard11.box20 Shard11.tree20 Shard11.ok20) rfl rfl

private def box653 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node653 : Good box653 :=
  join 1 (raw 175 63) node636 node652 rfl rfl

private def box654 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node654 : Good box654 :=
  join 0 (raw 175 63) node653 (checkMixedTreeAt_sound Shard11.box21 Shard11.tree21 Shard11.ok21) rfl rfl

private def box655 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node655 : Good box655 :=
  join 1 (raw 175 31) node654 (checkMixedTreeAt_sound Shard11.box22 Shard11.tree22 Shard11.ok22) rfl rfl

private def box656 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node656 : Good box656 :=
  join 0 (raw 175 31) node655 (checkMixedTreeAt_sound Shard10.box20 Shard10.tree20 Shard10.ok20) rfl rfl

private def box657 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node657 : Good box657 :=
  join 2 (raw 175 15) node631 node656 rfl rfl

private def box658 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node658 : Good box658 :=
  join 1 (raw 175 15) node657 (checkMixedTreeAt_sound Shard16.box21 Shard16.tree21 Shard16.ok21) rfl rfl

private def box659 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node659 : Good box659 :=
  join 0 (raw 175 15) node658 (checkMixedTreeAt_sound Shard21.box19 Shard21.tree19 Shard21.ok19) rfl rfl

private def box660 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node660 : Good box660 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard08.box21 Shard08.tree21 Shard08.ok21) (checkMixedTreeAt_sound Shard25.box22 Shard25.tree22 Shard25.ok22) rfl rfl

private def box661 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node661 : Good box661 :=
  join 0 (raw 175 63) node660 (checkMixedTreeAt_sound Shard09.box22 Shard09.tree22 Shard09.ok22) rfl rfl

private def box662 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node662 : Good box662 :=
  join 2 (raw 175 31) (checkMixedTreeAt_sound Shard18.box21 Shard18.tree21 Shard18.ok21) node661 rfl rfl

private def box663 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node663 : Good box663 :=
  join 1 (raw 175 31) node662 (checkMixedTreeAt_sound Shard24.box18 Shard24.tree18 Shard24.ok18) rfl rfl

private def box664 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node664 : Good box664 :=
  join 0 (raw 175 31) node663 (checkMixedTreeAt_sound Shard21.box20 Shard21.tree20 Shard21.ok20) rfl rfl

private def box665 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node665 : Good box665 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard06.box19 Shard06.tree19 Shard06.ok19) (checkMixedTreeAt_sound Shard05.box23 Shard05.tree23 Shard05.ok23) rfl rfl

private def box666 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node666 : Good box666 :=
  join 2 (raw 175 63) (checkMixedTreeAt_sound Shard31.box18 Shard31.tree18 Shard31.ok18) node665 rfl rfl

private def box667 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node667 : Good box667 :=
  join 1 (raw 175 63) node666 (checkMixedTreeAt_sound Shard30.box22 Shard30.tree22 Shard30.ok22) rfl rfl

private def box668 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node668 : Good box668 :=
  join 0 (raw 175 63) node667 (checkMixedTreeAt_sound Shard28.box18 Shard28.tree18 Shard28.ok18) rfl rfl

private def box669 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node669 : Good box669 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard17.box18 Shard17.tree18 Shard17.ok18) (checkMixedTreeAt_sound Shard03.box20 Shard03.tree20 Shard03.ok20) rfl rfl

private def box670 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node670 : Good box670 :=
  join 0 (raw 175 127) node669 (checkMixedTreeAt_sound Shard26.box18 Shard26.tree18 Shard26.ok18) rfl rfl

private def box671 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node671 : Good box671 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard06.box20 Shard06.tree20 Shard06.ok20) (checkMixedTreeAt_sound Shard16.box22 Shard16.tree22 Shard16.ok22) rfl rfl

private def box672 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node672 : Good box672 :=
  join 1 (raw 175 63) node670 node671 rfl rfl

private def box673 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node673 : Good box673 :=
  join 0 (raw 175 63) node672 (checkMixedTreeAt_sound Shard18.box22 Shard18.tree22 Shard18.ok22) rfl rfl

private def box674 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node674 : Good box674 :=
  join 2 (raw 175 31) node668 node673 rfl rfl

private def box675 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 23 19) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node675 : Good box675 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard21.box21 Shard21.tree21 Shard21.ok21) (checkMixedTreeAt_sound Shard03.box21 Shard03.tree21 Shard03.ok21) rfl rfl

private def box676 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node676 : Good box676 :=
  join 0 (raw 23 19) node675 (checkMixedTreeAt_sound Shard20.box22 Shard20.tree22 Shard20.ok22) rfl rfl

private def box677 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node677 : Good box677 :=
  join 0 (raw 175 127) node676 (checkMixedTreeAt_sound Shard04.box22 Shard04.tree22 Shard04.ok22) rfl rfl

private def box678 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node678 : Good box678 :=
  join 0 (raw 175 63) node677 (checkMixedTreeAt_sound Shard10.box21 Shard10.tree21 Shard10.ok21) rfl rfl

private def box679 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node679 : Good box679 :=
  join 1 (raw 175 31) node674 node678 rfl rfl

private def box680 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node680 : Good box680 :=
  join 0 (raw 175 31) node679 (checkMixedTreeAt_sound Shard22.box22 Shard22.tree22 Shard22.ok22) rfl rfl

private def box681 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node681 : Good box681 :=
  join 3 (raw 175 15) node664 node680 rfl rfl

private def box682 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node682 : Good box682 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard12.box22 Shard12.tree22 Shard12.ok22) (checkMixedTreeAt_sound Shard20.box23 Shard20.tree23 Shard20.ok23) rfl rfl

private def box683 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node683 : Good box683 :=
  join 0 (raw 175 63) node682 (checkMixedTreeAt_sound Shard31.box19 Shard31.tree19 Shard31.ok19) rfl rfl

private def box684 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node684 : Good box684 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard03.box22 Shard03.tree22 Shard03.ok22) (checkMixedTreeAt_sound Shard26.box19 Shard26.tree19 Shard26.ok19) rfl rfl

private def box685 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node685 : Good box685 :=
  join 1 (raw 175 31) node683 node684 rfl rfl

private def box686 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node686 : Good box686 :=
  join 0 (raw 175 31) node685 (checkMixedTreeAt_sound Shard12.box23 Shard12.tree23 Shard12.ok23) rfl rfl

private def box687 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node687 : Good box687 :=
  join 2 (raw 175 15) node681 node686 rfl rfl

private def box688 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node688 : Good box688 :=
  join 1 (raw 175 15) node687 (checkMixedTreeAt_sound Shard06.box21 Shard06.tree21 Shard06.ok21) rfl rfl

private def box689 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node689 : Good box689 :=
  join 0 (raw 175 15) node688 (checkMixedTreeAt_sound Shard14.box22 Shard14.tree22 Shard14.ok22) rfl rfl

private def box690 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node690 : Good box690 :=
  join 4 (raw 175 7) node659 node689 rfl rfl

private def box691 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node691 : Good box691 :=
  join 2 (raw 175 63) (checkMixedTreeAt_sound Shard32.box21 Shard32.tree21 Shard32.ok21) (checkMixedTreeAt_sound Shard32.box22 Shard32.tree22 Shard32.ok22) rfl rfl

private def box692 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node692 : Good box692 :=
  join 1 (raw 175 63) node691 (checkMixedTreeAt_sound Shard29.box18 Shard29.tree18 Shard29.ok18) rfl rfl

private def box693 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node693 : Good box693 :=
  join 0 (raw 175 63) node692 (checkMixedTreeAt_sound Shard24.box19 Shard24.tree19 Shard24.ok19) rfl rfl

private def box694 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node694 : Good box694 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard31.box20 Shard31.tree20 Shard31.ok20) (checkMixedTreeAt_sound Shard12.box24 Shard12.tree24 Shard12.ok24) rfl rfl

private def box695 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node695 : Good box695 :=
  join 1 (raw 175 63) node694 (checkMixedTreeAt_sound Shard30.box23 Shard30.tree23 Shard30.ok23) rfl rfl

private def box696 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node696 : Good box696 :=
  join 0 (raw 175 63) node695 (checkMixedTreeAt_sound Shard19.box23 Shard19.tree23 Shard19.ok23) rfl rfl

private def box697 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node697 : Good box697 :=
  join 2 (raw 175 31) node693 node696 rfl rfl

private def box698 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node698 : Good box698 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard31.box21 Shard31.tree21 Shard31.ok21) (checkMixedTreeAt_sound Shard24.box20 Shard24.tree20 Shard24.ok20) rfl rfl

private def box699 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node699 : Good box699 :=
  join 1 (raw 175 31) node697 node698 rfl rfl

private def box700 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node700 : Good box700 :=
  join 0 (raw 175 31) node699 (checkMixedTreeAt_sound Shard30.box24 Shard30.tree24 Shard30.ok24) rfl rfl

private def box701 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 127) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node701 : Good box701 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard04.box23 Shard04.tree23 Shard04.ok23) (checkMixedTreeAt_sound Shard15.box20 Shard15.tree20 Shard15.ok20) rfl rfl

private def box702 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node702 : Good box702 :=
  join 1 (raw 175 127) node701 (checkMixedTreeAt_sound Shard28.box19 Shard28.tree19 Shard28.ok19) rfl rfl

private def box703 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node703 : Good box703 :=
  join 0 (raw 23 19) node702 (checkMixedTreeAt_sound Shard07.box23 Shard07.tree23 Shard07.ok23) rfl rfl

private def box704 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node704 : Good box704 :=
  join 0 (raw 175 127) node703 (checkMixedTreeAt_sound Shard23.box21 Shard23.tree21 Shard23.ok21) rfl rfl

private def box705 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node705 : Good box705 :=
  join 1 (raw 175 63) node704 (checkMixedTreeAt_sound Shard03.box23 Shard03.tree23 Shard03.ok23) rfl rfl

private def box706 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node706 : Good box706 :=
  join 0 (raw 175 63) node705 (checkMixedTreeAt_sound Shard27.box20 Shard27.tree20 Shard27.ok20) rfl rfl

private def box707 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node707 : Good box707 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard21.box22 Shard21.tree22 Shard21.ok22) (checkMixedTreeAt_sound Shard18.box23 Shard18.tree23 Shard18.ok23) rfl rfl

private def box708 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node708 : Good box708 :=
  join 1 (raw 175 31) node706 node707 rfl rfl

private def box709 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node709 : Good box709 :=
  join 0 (raw 175 31) node708 (checkMixedTreeAt_sound Shard13.box19 Shard13.tree19 Shard13.ok19) rfl rfl

private def box710 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node710 : Good box710 :=
  join 2 (raw 175 15) node700 node709 rfl rfl

private def box711 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node711 : Good box711 :=
  join 1 (raw 175 15) node710 (checkMixedTreeAt_sound Shard02.box19 Shard02.tree19 Shard02.ok19) rfl rfl

private def box712 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node712 : Good box712 :=
  join 0 (raw 175 15) node711 (checkMixedTreeAt_sound Shard11.box23 Shard11.tree23 Shard11.ok23) rfl rfl

private def box713 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node713 : Good box713 :=
  join 3 (raw 175 7) node690 node712 rfl rfl

private def box714 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 127) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node714 : Good box714 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard04.box24 Shard04.tree24 Shard04.ok24) (checkMixedTreeAt_sound Shard28.box20 Shard28.tree20 Shard28.ok20) rfl rfl

private def box715 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node715 : Good box715 :=
  join 1 (raw 175 127) node714 (checkMixedTreeAt_sound Shard13.box20 Shard13.tree20 Shard13.ok20) rfl rfl

private def box716 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node716 : Good box716 :=
  join 0 (raw 23 19) node715 (checkMixedTreeAt_sound Shard04.box25 Shard04.tree25 Shard04.ok25) rfl rfl

private def box717 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node717 : Good box717 :=
  join 0 (raw 175 127) node716 (checkMixedTreeAt_sound Shard10.box22 Shard10.tree22 Shard10.ok22) rfl rfl

private def box718 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node718 : Good box718 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard20.box24 Shard20.tree24 Shard20.ok24) (checkMixedTreeAt_sound Shard10.box23 Shard10.tree23 Shard10.ok23) rfl rfl

private def box719 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node719 : Good box719 :=
  join 1 (raw 175 63) node717 node718 rfl rfl

private def box720 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node720 : Good box720 :=
  join 0 (raw 175 63) node719 (checkMixedTreeAt_sound Shard22.box23 Shard22.tree23 Shard22.ok23) rfl rfl

private def box721 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node721 : Good box721 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard19.box24 Shard19.tree24 Shard19.ok24) (checkMixedTreeAt_sound Shard25.box23 Shard25.tree23 Shard25.ok23) rfl rfl

private def box722 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node722 : Good box722 :=
  join 0 (raw 175 127) node721 (checkMixedTreeAt_sound Shard14.box23 Shard14.tree23 Shard14.ok23) rfl rfl

private def box723 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node723 : Good box723 :=
  join 0 (raw 175 63) node722 (checkMixedTreeAt_sound Shard06.box22 Shard06.tree22 Shard06.ok22) rfl rfl

private def box724 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node724 : Good box724 :=
  join 1 (raw 175 31) node720 node723 rfl rfl

private def box725 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node725 : Good box725 :=
  join 0 (raw 175 31) node724 (checkMixedTreeAt_sound Shard32.box23 Shard32.tree23 Shard32.ok23) rfl rfl

private def box726 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node726 : Good box726 :=
  join 1 (raw 175 15) node725 (checkMixedTreeAt_sound Shard27.box21 Shard27.tree21 Shard27.ok21) rfl rfl

private def box727 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node727 : Good box727 :=
  join 0 (raw 175 15) node726 (checkMixedTreeAt_sound Shard01.box20 Shard01.tree20 Shard01.ok20) rfl rfl

private def box728 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node728 : Good box728 :=
  join 2 (raw 175 7) node713 node727 rfl rfl

private def box729 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node729 : Good box729 :=
  join 1 (raw 175 7) node728 (checkMixedTreeAt_sound Shard19.box25 Shard19.tree25 Shard19.ok25) rfl rfl

private def box730 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node730 : Good box730 :=
  join 0 (raw 175 7) node729 (checkMixedTreeAt_sound Shard03.box24 Shard03.tree24 Shard03.ok24) rfl rfl

private def box731 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node731 : Good box731 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard26.box20 Shard26.tree20 Shard26.ok20) (checkMixedTreeAt_sound Shard17.box19 Shard17.tree19 Shard17.ok19) rfl rfl

private def box732 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node732 : Good box732 :=
  join 1 (raw 175 63) node731 (checkMixedTreeAt_sound Shard16.box23 Shard16.tree23 Shard16.ok23) rfl rfl

private def box733 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node733 : Good box733 :=
  join 0 (raw 175 63) node732 (checkMixedTreeAt_sound Shard08.box22 Shard08.tree22 Shard08.ok22) rfl rfl

private def box734 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node734 : Good box734 :=
  join 1 (raw 175 31) node733 (checkMixedTreeAt_sound Shard29.box19 Shard29.tree19 Shard29.ok19) rfl rfl

private def box735 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node735 : Good box735 :=
  join 0 (raw 175 31) node734 (checkMixedTreeAt_sound Shard29.box20 Shard29.tree20 Shard29.ok20) rfl rfl

private def box736 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node736 : Good box736 :=
  join 2 (raw 175 15) (checkMixedTreeAt_sound Shard28.box21 Shard28.tree21 Shard28.ok21) node735 rfl rfl

private def box737 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node737 : Good box737 :=
  join 1 (raw 175 15) node736 (checkMixedTreeAt_sound Shard17.box20 Shard17.tree20 Shard17.ok20) rfl rfl

private def box738 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node738 : Good box738 :=
  join 0 (raw 175 15) node737 (checkMixedTreeAt_sound Shard26.box21 Shard26.tree21 Shard26.ok21) rfl rfl

private def box739 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1))⟩
private theorem node739 : Good box739 :=
  join 1 (raw 175 31) (checkMixedTreeAt_sound Shard31.box22 Shard31.tree22 Shard31.ok22) (checkMixedTreeAt_sound Shard01.box21 Shard01.tree21 Shard01.ok21) rfl rfl

private def box740 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1))⟩
private theorem node740 : Good box740 :=
  join 0 (raw 175 31) node739 (checkMixedTreeAt_sound Shard26.box22 Shard26.tree22 Shard26.ok22) rfl rfl

private def box741 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node741 : Good box741 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard28.box22 Shard28.tree22 Shard28.ok22) (checkMixedTreeAt_sound Shard17.box21 Shard17.tree21 Shard17.ok21) rfl rfl

private def box742 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node742 : Good box742 :=
  join 0 (raw 175 127) node741 (checkMixedTreeAt_sound Shard16.box24 Shard16.tree24 Shard16.ok24) rfl rfl

private def box743 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node743 : Good box743 :=
  join 1 (raw 175 63) node742 (checkMixedTreeAt_sound Shard13.box21 Shard13.tree21 Shard13.ok21) rfl rfl

private def box744 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node744 : Good box744 :=
  join 0 (raw 175 63) node743 (checkMixedTreeAt_sound Shard27.box22 Shard27.tree22 Shard27.ok22) rfl rfl

private def box745 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node745 : Good box745 :=
  join 1 (raw 175 31) node744 (checkMixedTreeAt_sound Shard09.box23 Shard09.tree23 Shard09.ok23) rfl rfl

private def box746 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node746 : Good box746 :=
  join 0 (raw 175 31) node745 (checkMixedTreeAt_sound Shard01.box22 Shard01.tree22 Shard01.ok22) rfl rfl

private def box747 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node747 : Good box747 :=
  join 2 (raw 175 15) node740 node746 rfl rfl

private def box748 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node748 : Good box748 :=
  join 1 (raw 175 15) node747 (checkMixedTreeAt_sound Shard24.box21 Shard24.tree21 Shard24.ok21) rfl rfl

private def box749 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node749 : Good box749 :=
  join 0 (raw 175 15) node748 (checkMixedTreeAt_sound Shard22.box24 Shard22.tree24 Shard22.ok24) rfl rfl

private def box750 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node750 : Good box750 :=
  join 3 (raw 175 7) node738 node749 rfl rfl

private def box751 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node751 : Good box751 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard23.box23 Shard23.tree23 Shard23.ok23) (checkMixedTreeAt_sound Shard07.box24 Shard07.tree24 Shard07.ok24) rfl rfl

private def box752 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node752 : Good box752 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard23.box22 Shard23.tree22 Shard23.ok22) node751 rfl rfl

private def box753 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node753 : Good box753 :=
  join 0 (raw 23 19) node752 (checkMixedTreeAt_sound Shard20.box25 Shard20.tree25 Shard20.ok25) rfl rfl

private def box754 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node754 : Good box754 :=
  join 0 (raw 175 127) node753 (checkMixedTreeAt_sound Shard21.box23 Shard21.tree23 Shard21.ok23) rfl rfl

private def box755 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node755 : Good box755 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard17.box22 Shard17.tree22 Shard17.ok22) (checkMixedTreeAt_sound Shard17.box23 Shard17.tree23 Shard17.ok23) rfl rfl

private def box756 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node756 : Good box756 :=
  join 0 (raw 23 19) node755 (checkMixedTreeAt_sound Shard10.box24 Shard10.tree24 Shard10.ok24) rfl rfl

private def box757 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node757 : Good box757 :=
  join 0 (raw 175 127) node756 (checkMixedTreeAt_sound Shard27.box23 Shard27.tree23 Shard27.ok23) rfl rfl

private def box758 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node758 : Good box758 :=
  join 1 (raw 175 63) node754 node757 rfl rfl

private def box759 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node759 : Good box759 :=
  join 0 (raw 175 63) node758 (checkMixedTreeAt_sound Shard02.box20 Shard02.tree20 Shard02.ok20) rfl rfl

private def box760 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node760 : Good box760 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard09.box24 Shard09.tree24 Shard09.ok24) (checkMixedTreeAt_sound Shard23.box24 Shard23.tree24 Shard23.ok24) rfl rfl

private def box761 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node761 : Good box761 :=
  join 0 (raw 175 63) node760 (checkMixedTreeAt_sound Shard15.box21 Shard15.tree21 Shard15.ok21) rfl rfl

private def box762 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node762 : Good box762 :=
  join 1 (raw 175 31) node759 node761 rfl rfl

private def box763 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node763 : Good box763 :=
  join 0 (raw 175 31) node762 (checkMixedTreeAt_sound Shard15.box22 Shard15.tree22 Shard15.ok22) rfl rfl

private def box764 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node764 : Good box764 :=
  join 1 (raw 175 15) node763 (checkMixedTreeAt_sound Shard28.box23 Shard28.tree23 Shard28.ok23) rfl rfl

private def box765 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node765 : Good box765 :=
  join 0 (raw 175 15) node764 (checkMixedTreeAt_sound Shard08.box23 Shard08.tree23 Shard08.ok23) rfl rfl

private def box766 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node766 : Good box766 :=
  join 2 (raw 175 7) node750 node765 rfl rfl

private def box767 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node767 : Good box767 :=
  join 1 (raw 175 7) node766 (checkMixedTreeAt_sound Shard25.box24 Shard25.tree24 Shard25.ok24) rfl rfl

private def box768 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node768 : Good box768 :=
  join 0 (raw 175 7) node767 (checkMixedTreeAt_sound Shard10.box25 Shard10.tree25 Shard10.ok25) rfl rfl

private def box769 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node769 : Good box769 :=
  join 4 (raw 175 3) node730 node768 rfl rfl

private def box770 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node770 : Good box770 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard02.box21 Shard02.tree21 Shard02.ok21) (checkMixedTreeAt_sound Shard32.box24 Shard32.tree24 Shard32.ok24) rfl rfl

private def box771 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node771 : Good box771 :=
  join 0 (raw 175 63) node770 (checkMixedTreeAt_sound Shard15.box23 Shard15.tree23 Shard15.ok23) rfl rfl

private def box772 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node772 : Good box772 :=
  join 1 (raw 175 31) node771 (checkMixedTreeAt_sound Shard01.box23 Shard01.tree23 Shard01.ok23) rfl rfl

private def box773 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node773 : Good box773 :=
  join 0 (raw 175 31) node772 (checkMixedTreeAt_sound Shard06.box23 Shard06.tree23 Shard06.ok23) rfl rfl

private def box774 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node774 : Good box774 :=
  join 2 (raw 175 15) (checkMixedTreeAt_sound Shard30.box25 Shard30.tree25 Shard30.ok25) node773 rfl rfl

private def box775 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node775 : Good box775 :=
  join 1 (raw 175 15) node774 (checkMixedTreeAt_sound Shard05.box24 Shard05.tree24 Shard05.ok24) rfl rfl

private def box776 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node776 : Good box776 :=
  join 0 (raw 175 15) node775 (checkMixedTreeAt_sound Shard31.box23 Shard31.tree23 Shard31.ok23) rfl rfl

private def box777 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node777 : Good box777 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard25.box25 Shard25.tree25 Shard25.ok25) (checkMixedTreeAt_sound Shard08.box24 Shard08.tree24 Shard08.ok24) rfl rfl

private def box778 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node778 : Good box778 :=
  join 0 (raw 175 127) node777 (checkMixedTreeAt_sound Shard02.box22 Shard02.tree22 Shard02.ok22) rfl rfl

private def box779 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 23 19) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node779 : Good box779 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard24.box22 Shard24.tree22 Shard24.ok22) (checkMixedTreeAt_sound Shard21.box24 Shard21.tree24 Shard21.ok24) rfl rfl

private def box780 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 127) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node780 : Good box780 :=
  join 0 (raw 23 19) node779 (checkMixedTreeAt_sound Shard26.box23 Shard26.tree23 Shard26.ok23) rfl rfl

private def box781 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node781 : Good box781 :=
  join 0 (raw 175 127) node780 (checkMixedTreeAt_sound Shard32.box25 Shard32.tree25 Shard32.ok25) rfl rfl

private def box782 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node782 : Good box782 :=
  join 1 (raw 175 63) node778 node781 rfl rfl

private def box783 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node783 : Good box783 :=
  join 0 (raw 175 63) node782 (checkMixedTreeAt_sound Shard16.box25 Shard16.tree25 Shard16.ok25) rfl rfl

private def box784 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node784 : Good box784 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard13.box22 Shard13.tree22 Shard13.ok22) (checkMixedTreeAt_sound Shard28.box24 Shard28.tree24 Shard28.ok24) rfl rfl

private def box785 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node785 : Good box785 :=
  join 0 (raw 175 63) node784 (checkMixedTreeAt_sound Shard06.box24 Shard06.tree24 Shard06.ok24) rfl rfl

private def box786 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node786 : Good box786 :=
  join 1 (raw 175 31) node783 node785 rfl rfl

private def box787 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node787 : Good box787 :=
  join 0 (raw 175 31) node786 (checkMixedTreeAt_sound Shard24.box23 Shard24.tree23 Shard24.ok23) rfl rfl

private def box788 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node788 : Good box788 :=
  join 1 (raw 175 15) node787 (checkMixedTreeAt_sound Shard18.box24 Shard18.tree24 Shard18.ok24) rfl rfl

private def box789 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node789 : Good box789 :=
  join 0 (raw 175 15) node788 (checkMixedTreeAt_sound Shard24.box24 Shard24.tree24 Shard24.ok24) rfl rfl

private def box790 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node790 : Good box790 :=
  join 2 (raw 175 7) node776 node789 rfl rfl

private def box791 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node791 : Good box791 :=
  join 1 (raw 175 7) node790 (checkMixedTreeAt_sound Shard28.box25 Shard28.tree25 Shard28.ok25) rfl rfl

private def box792 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node792 : Good box792 :=
  join 0 (raw 175 7) node791 (checkMixedTreeAt_sound Shard18.box25 Shard18.tree25 Shard18.ok25) rfl rfl

private def box793 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node793 : Good box793 :=
  join 3 (raw 175 3) node769 node792 rfl rfl

private def box794 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node794 : Good box794 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard11.box24 Shard11.tree24 Shard11.ok24) (checkMixedTreeAt_sound Shard29.box21 Shard29.tree21 Shard29.ok21) rfl rfl

private def box795 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node795 : Good box795 :=
  join 0 (raw 175 63) node794 (checkMixedTreeAt_sound Shard02.box23 Shard02.tree23 Shard02.ok23) rfl rfl

private def box796 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node796 : Good box796 :=
  join 1 (raw 175 31) node795 (checkMixedTreeAt_sound Shard29.box22 Shard29.tree22 Shard29.ok22) rfl rfl

private def box797 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node797 : Good box797 :=
  join 0 (raw 175 31) node796 (checkMixedTreeAt_sound Shard21.box25 Shard21.tree25 Shard21.ok25) rfl rfl

private def box798 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node798 : Good box798 :=
  join 1 (raw 175 15) node797 (checkMixedTreeAt_sound Shard13.box23 Shard13.tree23 Shard13.ok23) rfl rfl

private def box799 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node799 : Good box799 :=
  join 0 (raw 175 15) node798 (checkMixedTreeAt_sound Shard29.box23 Shard29.tree23 Shard29.ok23) rfl rfl

private def box800 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node800 : Good box800 :=
  join 1 (raw 175 7) node799 (checkMixedTreeAt_sound Shard13.box24 Shard13.tree24 Shard13.ok24) rfl rfl

private def box801 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node801 : Good box801 :=
  join 0 (raw 175 7) node800 (checkMixedTreeAt_sound Shard15.box24 Shard15.tree24 Shard15.ok24) rfl rfl

private def box802 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node802 : Good box802 :=
  join 2 (raw 175 3) node793 node801 rfl rfl

private def box803 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node803 : Good box803 :=
  join 1 (raw 175 3) node802 (checkMixedTreeAt_sound Shard06.box25 Shard06.tree25 Shard06.ok25) rfl rfl

private def box804 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node804 : Good box804 :=
  join 0 (raw 175 3) node803 (checkMixedTreeAt_sound Shard14.box24 Shard14.tree24 Shard14.ok24) rfl rfl

private def box805 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node805 : Good box805 :=
  join 2 (raw 175 7) (checkMixedTreeAt_sound Shard14.box25 Shard14.tree25 Shard14.ok25) (checkMixedTreeAt_sound Shard29.box24 Shard29.tree24 Shard29.ok24) rfl rfl

private def box806 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node806 : Good box806 :=
  join 1 (raw 175 7) node805 (checkMixedTreeAt_sound Shard23.box25 Shard23.tree25 Shard23.ok25) rfl rfl

private def box807 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node807 : Good box807 :=
  join 0 (raw 175 7) node806 (checkMixedTreeAt_sound Shard02.box24 Shard02.tree24 Shard02.ok24) rfl rfl

private def box808 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node808 : Good box808 :=
  join 2 (raw 175 7) (checkMixedTreeAt_sound Shard02.box25 Shard02.tree25 Shard02.ok25) (checkMixedTreeAt_sound Shard09.box25 Shard09.tree25 Shard09.ok25) rfl rfl

private def box809 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node809 : Good box809 :=
  join 1 (raw 175 7) node808 (checkMixedTreeAt_sound Shard11.box25 Shard11.tree25 Shard11.ok25) rfl rfl

private def box810 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node810 : Good box810 :=
  join 0 (raw 175 7) node809 (checkMixedTreeAt_sound Shard27.box24 Shard27.tree24 Shard27.ok24) rfl rfl

private def box811 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node811 : Good box811 :=
  join 3 (raw 175 3) node807 node810 rfl rfl

private def box812 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node812 : Good box812 :=
  join 2 (raw 175 3) node811 (checkMixedTreeAt_sound Shard17.box24 Shard17.tree24 Shard17.ok24) rfl rfl

private def box813 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node813 : Good box813 :=
  join 1 (raw 175 3) node812 (checkMixedTreeAt_sound Shard01.box24 Shard01.tree24 Shard01.ok24) rfl rfl

private def box814 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node814 : Good box814 :=
  join 0 (raw 175 3) node813 (checkMixedTreeAt_sound Shard17.box25 Shard17.tree25 Shard17.ok25) rfl rfl

private def box815 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node815 : Good box815 :=
  join 4 (raw 175 1) node804 node814 rfl rfl

private def box816 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node816 : Good box816 :=
  join 2 (raw 175 3) (checkMixedTreeAt_sound Shard07.box25 Shard07.tree25 Shard07.ok25) (checkMixedTreeAt_sound Shard12.box25 Shard12.tree25 Shard12.ok25) rfl rfl

private def box817 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node817 : Good box817 :=
  join 1 (raw 175 3) node816 (checkMixedTreeAt_sound Shard26.box24 Shard26.tree24 Shard26.ok24) rfl rfl

private def box818 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node818 : Good box818 :=
  join 0 (raw 175 3) node817 (checkMixedTreeAt_sound Shard24.box25 Shard24.tree25 Shard24.ok25) rfl rfl

private def box819 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node819 : Good box819 :=
  join 3 (raw 175 1) node815 node818 rfl rfl

private def box820 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node820 : Good box820 :=
  join 2 (raw 175 1) node819 (checkMixedTreeAt_sound Shard03.box25 Shard03.tree25 Shard03.ok25) rfl rfl

private def box821 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node821 : Good box821 :=
  join 1 (raw 175 1) node820 (checkMixedTreeAt_sound Shard22.box25 Shard22.tree25 Shard22.ok25) rfl rfl

private def box822 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node822 : Good box822 :=
  join 0 (raw 175 1) node821 (checkMixedTreeAt_sound Shard08.box25 Shard08.tree25 Shard08.ok25) rfl rfl

private def box823 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0) (raw 350 0))⟩
private theorem node823 : Good box823 :=
  join 4 (raw 175 0) node822 (checkMixedTreeAt_sound Shard27.box25 Shard27.tree25 Shard27.ok25) rfl rfl

private def box824 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 350 0) (raw 350 0))⟩
private theorem node824 : Good box824 :=
  join 3 (raw 175 0) node823 (checkMixedTreeAt_sound Shard26.box25 Shard26.tree25 Shard26.ok25) rfl rfl

private def box825 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node825 : Good box825 :=
  join 2 (raw 175 0) node824 (checkMixedTreeAt_sound Shard13.box25 Shard13.tree25 Shard13.ok25) rfl rfl

private def box826 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node826 : Good box826 :=
  join 1 (raw 175 0) node825 (checkMixedTreeAt_sound Shard05.box25 Shard05.tree25 Shard05.ok25) rfl rfl

private def box827 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node827 : Good box827 :=
  join 0 (raw 175 0) node826 (checkMixedTreeAt_sound Shard31.box24 Shard31.tree24 Shard31.ok24) rfl rfl

private def box828 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 700 0))⟩
private theorem node828 : Good box828 :=
  join 4 (raw 350 0) node827 (checkMixedTreeAt_sound Shard31.box25 Shard31.tree25 Shard31.ok25) rfl rfl

private def box829 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 700 0) (raw 700 0))⟩
private theorem node829 : Good box829 :=
  join 3 (raw 350 0) node828 (checkMixedTreeAt_sound Shard01.box25 Shard01.tree25 Shard01.ok25) rfl rfl

private def box830 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 700 0) (raw 700 0) (raw 700 0))⟩
private theorem node830 : Good box830 :=
  join 2 (raw 350 0) node829 (checkMixedTreeAt_sound Shard15.box25 Shard15.tree25 Shard15.ok25) rfl rfl

private def box831 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 700 0) (raw 700 0) (raw 700 0) (raw 700 0))⟩
private theorem node831 : Good box831 :=
  join 1 (raw 350 0) node830 (checkMixedTreeAt_sound Shard29.box25 Shard29.tree25 Shard29.ok25) rfl rfl

private theorem node832 : Good pureRoot :=
  join 0 (raw 350 0) node831 (checkMixedTreeAt_sound Shard20.box26 Shard20.tree26 Shard20.ok26) rfl rfl

end Li5Cert

theorem li5_pure_tree_root_ok :
    ∀ r : Fin 5 → ℝ, Monotone r → W4Ionization.LithiumDianion.Li5Box.root.Mem r →
      W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2) := by
  intro r hm hr
  exact Li5Cert.node832 r hm (by rwa [toLi5Box_pureRoot])

end W4Ionization.Unconditional
