module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureSound
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard01
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard02
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard03
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard04
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard05
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard06
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard07
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard08
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard09
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard10
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard11
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard12
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard13
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard14
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard15
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard16
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard17
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard18
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard19
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard20
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard21
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard22
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard23
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard24
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard25
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard26
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard27
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard28
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard29
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard30
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard31
public import FormalChemResearch.UniversalIonization.Spectral.Li5Cert.Shard32

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion

namespace Li5Cert
def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩

def Good (b : PureBox) : Prop :=
  ∀ r : Fin 5 → ℝ, Monotone r → (toLi5Box b).Mem r → AngularFibreBound r (77 / 2)

theorem join {b l u : PureBox} (i : I) (cut : Q)
    (lower : Good l) (upper : Good u)
    (hl : pureChild b i cut false = l) (hu : pureChild b i cut true = u) : Good b := by
  intro r hm hr
  rcases li5Box_child_cover _ i (val cut) r hm hr with h | h
  · exact lower r hm (by rwa [← hl, toLi5Box_child])
  · exact upper r hm (by rwa [← hu, toLi5Box_child])

def box1 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127))⟩
private theorem node1 : Good box1 :=
  join 0 (raw 175 511) (checkMixedTreeAt_sound Shard22.box0 Shard22.tree0 Shard22.ok0) (checkMixedTreeAt_sound Shard05.box0 Shard05.tree0 Shard05.ok0) rfl rfl

def box2 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127))⟩
private theorem node2 : Good box2 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard32.box0 Shard32.tree0 Shard32.ok0) node1 rfl rfl

def box3 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node3 : Good box3 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard15.box0 Shard15.tree0 Shard15.ok0) (checkMixedTreeAt_sound Shard32.box1 Shard32.tree1 Shard32.ok1) rfl rfl

def box4 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node4 : Good box4 :=
  join 0 (raw 175 1023) node3 (checkMixedTreeAt_sound Shard27.box0 Shard27.tree0 Shard27.ok0) rfl rfl

def box5 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node5 : Good box5 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard22.box1 Shard22.tree1 Shard22.ok1) node4 rfl rfl

def box6 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node6 : Good box6 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard20.box0 Shard20.tree0 Shard20.ok0) (checkMixedTreeAt_sound Shard12.box0 Shard12.tree0 Shard12.ok0) rfl rfl

def box7 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node7 : Good box7 :=
  join 0 (raw 175 511) node5 node6 rfl rfl

def box8 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node8 : Good box8 :=
  join 2 (raw 175 255) node2 node7 rfl rfl

def box9 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 525 511) (raw 525 511) (raw 525 511)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node9 : Good box9 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard17.box0 Shard17.tree0 Shard17.ok0) (checkMixedTreeAt_sound Shard19.box0 Shard19.tree0 Shard19.ok0) rfl rfl

def box10 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node10 : Good box10 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard18.box0 Shard18.tree0 Shard18.ok0) node9 rfl rfl

def box11 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node11 : Good box11 :=
  join 1 (raw 525 511) node10 (checkMixedTreeAt_sound Shard19.box1 Shard19.tree1 Shard19.ok1) rfl rfl

def box12 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node12 : Good box12 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard19.box2 Shard19.tree2 Shard19.ok2) (checkMixedTreeAt_sound Shard25.box0 Shard25.tree0 Shard25.ok0) rfl rfl

def box13 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node13 : Good box13 :=
  join 1 (raw 525 511) node12 (checkMixedTreeAt_sound Shard26.box0 Shard26.tree0 Shard26.ok0) rfl rfl

def box14 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node14 : Good box14 :=
  join 0 (raw 23 159) node11 node13 rfl rfl

def box15 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node15 : Good box15 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard10.box0 Shard10.tree0 Shard10.ok0) (checkMixedTreeAt_sound Shard32.box2 Shard32.tree2 Shard32.ok2) rfl rfl

def box16 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node16 : Good box16 :=
  join 0 (raw 23 79) node14 node15 rfl rfl

def box17 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 255)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node17 : Good box17 :=
  join 0 (raw 23 39) node16 (checkMixedTreeAt_sound Shard22.box2 Shard22.tree2 Shard22.ok2) rfl rfl

def box18 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127))⟩
private theorem node18 : Good box18 :=
  join 1 (raw 175 255) node8 node17 rfl rfl

def box19 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node19 : Good box19 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard26.box1 Shard26.tree1 Shard26.ok1) (checkMixedTreeAt_sound Shard05.box1 Shard05.tree1 Shard05.ok1) rfl rfl

def box20 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node20 : Good box20 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard18.box1 Shard18.tree1 Shard18.ok1) (checkMixedTreeAt_sound Shard20.box1 Shard20.tree1 Shard20.ok1) rfl rfl

def box21 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node21 : Good box21 :=
  join 0 (raw 175 511) node19 node20 rfl rfl

def box22 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63))⟩
private theorem node22 : Good box22 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard28.box0 Shard28.tree0 Shard28.ok0) node21 rfl rfl

def box23 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node23 : Good box23 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard05.box2 Shard05.tree2 Shard05.ok2) (checkMixedTreeAt_sound Shard09.box0 Shard09.tree0 Shard09.ok0) rfl rfl

def box24 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node24 : Good box24 :=
  join 2 (raw 525 511) node23 (checkMixedTreeAt_sound Shard22.box3 Shard22.tree3 Shard22.ok3) rfl rfl

def box25 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node25 : Good box25 :=
  join 4 (raw 525 255) node24 (checkMixedTreeAt_sound Shard07.box0 Shard07.tree0 Shard07.ok0) rfl rfl

def box26 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node26 : Good box26 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard09.box1 Shard09.tree1 Shard09.ok1) (checkMixedTreeAt_sound Shard12.box1 Shard12.tree1 Shard12.ok1) rfl rfl

def box27 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node27 : Good box27 :=
  join 4 (raw 525 255) node26 (checkMixedTreeAt_sound Shard11.box0 Shard11.tree0 Shard11.ok0) rfl rfl

def box28 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node28 : Good box28 :=
  join 0 (raw 175 1023) node25 node27 rfl rfl

def box29 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node29 : Good box29 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard26.box2 Shard26.tree2 Shard26.ok2) node28 rfl rfl

def box30 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 511) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node30 : Good box30 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard13.box0 Shard13.tree0 Shard13.ok0) (checkMixedTreeAt_sound Shard18.box2 Shard18.tree2 Shard18.ok2) rfl rfl

def box31 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 511) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node31 : Good box31 :=
  join 0 (raw 525 1023) node30 (checkMixedTreeAt_sound Shard08.box0 Shard08.tree0 Shard08.ok0) rfl rfl

def box32 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node32 : Good box32 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard23.box0 Shard23.tree0 Shard23.ok0) node31 rfl rfl

def box33 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 511) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node33 : Good box33 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard09.box2 Shard09.tree2 Shard09.ok2) (checkMixedTreeAt_sound Shard27.box1 Shard27.tree1 Shard27.ok1) rfl rfl

def box34 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 511) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node34 : Good box34 :=
  join 0 (raw 525 1023) node33 (checkMixedTreeAt_sound Shard20.box2 Shard20.tree2 Shard20.ok2) rfl rfl

def box35 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node35 : Good box35 :=
  join 2 (raw 525 511) node32 node34 rfl rfl

def box36 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 127) (raw 175 63))⟩
private theorem node36 : Good box36 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard28.box1 Shard28.tree1 Shard28.ok1) (checkMixedTreeAt_sound Shard30.box0 Shard30.tree0 Shard30.ok0) rfl rfl

def box37 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node37 : Good box37 :=
  join 2 (raw 525 511) node36 (checkMixedTreeAt_sound Shard32.box3 Shard32.tree3 Shard32.ok3) rfl rfl

def box38 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node38 : Good box38 :=
  join 4 (raw 525 255) node35 node37 rfl rfl

def box39 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node39 : Good box39 :=
  join 0 (raw 175 511) node29 node38 rfl rfl

def box40 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node40 : Good box40 :=
  join 2 (raw 175 255) node22 node39 rfl rfl

def box41 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node41 : Good box41 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard06.box0 Shard06.tree0 Shard06.ok0) (checkMixedTreeAt_sound Shard05.box3 Shard05.tree3 Shard05.ok3) rfl rfl

def box42 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node42 : Good box42 :=
  join 1 (raw 525 511) node41 (checkMixedTreeAt_sound Shard01.box0 Shard01.tree0 Shard01.ok0) rfl rfl

def box43 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node43 : Good box43 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard16.box0 Shard16.tree0 Shard16.ok0) (checkMixedTreeAt_sound Shard04.box0 Shard04.tree0 Shard04.ok0) rfl rfl

def box44 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node44 : Good box44 :=
  join 1 (raw 525 511) node43 (checkMixedTreeAt_sound Shard03.box0 Shard03.tree0 Shard03.ok0) rfl rfl

def box45 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node45 : Good box45 :=
  join 0 (raw 23 159) node42 node44 rfl rfl

def box46 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node46 : Good box46 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard19.box3 Shard19.tree3 Shard19.ok3) (checkMixedTreeAt_sound Shard24.box0 Shard24.tree0 Shard24.ok0) rfl rfl

def box47 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node47 : Good box47 :=
  join 0 (raw 23 159) node46 (checkMixedTreeAt_sound Shard11.box1 Shard11.tree1 Shard11.ok1) rfl rfl

def box48 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node48 : Good box48 :=
  join 4 (raw 525 255) node45 node47 rfl rfl

def box49 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node49 : Good box49 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard09.box3 Shard09.tree3 Shard09.ok3) (checkMixedTreeAt_sound Shard21.box0 Shard21.tree0 Shard21.ok0) rfl rfl

def box50 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node50 : Good box50 :=
  join 2 (raw 525 511) node49 (checkMixedTreeAt_sound Shard30.box1 Shard30.tree1 Shard30.ok1) rfl rfl

def box51 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node51 : Good box51 :=
  join 1 (raw 525 511) node50 (checkMixedTreeAt_sound Shard24.box1 Shard24.tree1 Shard24.ok1) rfl rfl

def box52 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node52 : Good box52 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard07.box1 Shard07.tree1 Shard07.ok1) (checkMixedTreeAt_sound Shard16.box1 Shard16.tree1 Shard16.ok1) rfl rfl

def box53 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node53 : Good box53 :=
  join 1 (raw 525 511) node52 (checkMixedTreeAt_sound Shard21.box1 Shard21.tree1 Shard21.ok1) rfl rfl

def box54 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node54 : Good box54 :=
  join 4 (raw 525 255) node51 node53 rfl rfl

def box55 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node55 : Good box55 :=
  join 0 (raw 23 79) node48 node54 rfl rfl

def box56 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 525 511) (raw 525 511) (raw 525 511) (raw 175 127) (raw 525 255))⟩
private theorem node56 : Good box56 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard15.box1 Shard15.tree1 Shard15.ok1) (checkMixedTreeAt_sound Shard04.box1 Shard04.tree1 Shard04.ok1) rfl rfl

def box57 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node57 : Good box57 :=
  join 2 (raw 525 511) node56 (checkMixedTreeAt_sound Shard22.box4 Shard22.tree4 Shard22.ok4) rfl rfl

def box58 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 255))⟩
private theorem node58 : Good box58 :=
  join 1 (raw 525 511) node57 (checkMixedTreeAt_sound Shard06.box1 Shard06.tree1 Shard06.ok1) rfl rfl

def box59 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 525 511) (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 63))⟩
private theorem node59 : Good box59 :=
  join 3 (raw 525 511) (checkMixedTreeAt_sound Shard14.box0 Shard14.tree0 Shard14.ok0) (checkMixedTreeAt_sound Shard15.box2 Shard15.tree2 Shard15.ok2) rfl rfl

def box60 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 525 511) (raw 525 511) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node60 : Good box60 :=
  join 2 (raw 525 511) node59 (checkMixedTreeAt_sound Shard08.box1 Shard08.tree1 Shard08.ok1) rfl rfl

def box61 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node61 : Good box61 :=
  join 1 (raw 525 511) node60 (checkMixedTreeAt_sound Shard14.box1 Shard14.tree1 Shard14.ok1) rfl rfl

def box62 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node62 : Good box62 :=
  join 4 (raw 525 255) node58 node61 rfl rfl

def box63 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node63 : Good box63 :=
  join 0 (raw 23 39) node55 node62 rfl rfl

def box64 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node64 : Good box64 :=
  join 1 (raw 175 255) node40 node63 rfl rfl

def box65 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63))⟩
private theorem node65 : Good box65 :=
  join 4 (raw 175 127) node18 node64 rfl rfl

def box66 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node66 : Good box66 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard22.box5 Shard22.tree5 Shard22.ok5) (checkMixedTreeAt_sound Shard08.box2 Shard08.tree2 Shard08.ok2) rfl rfl

def box67 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node67 : Good box67 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard10.box1 Shard10.tree1 Shard10.ok1) node66 rfl rfl

def box68 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255))⟩
private theorem node68 : Good box68 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard24.box2 Shard24.tree2 Shard24.ok2) (checkMixedTreeAt_sound Shard26.box3 Shard26.tree3 Shard26.ok3) rfl rfl

def box69 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63))⟩
private theorem node69 : Good box69 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box2 Shard14.tree2 Shard14.ok2) (checkMixedTreeAt_sound Shard10.box2 Shard10.tree2 Shard10.ok2) rfl rfl

def box70 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63))⟩
private theorem node70 : Good box70 :=
  join 4 (raw 525 255) node68 node69 rfl rfl

def box71 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node71 : Good box71 :=
  join 3 (raw 525 255) node70 (checkMixedTreeAt_sound Shard19.box4 Shard19.tree4 Shard19.ok4) rfl rfl

def box72 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63))⟩
private theorem node72 : Good box72 :=
  join 0 (raw 175 511) node67 node71 rfl rfl

def box73 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node73 : Good box73 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard32.box4 Shard32.tree4 Shard32.ok4) (checkMixedTreeAt_sound Shard31.box0 Shard31.tree0 Shard31.ok0) rfl rfl

def box74 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node74 : Good box74 :=
  join 4 (raw 525 255) node73 (checkMixedTreeAt_sound Shard13.box1 Shard13.tree1 Shard13.ok1) rfl rfl

def box75 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node75 : Good box75 :=
  join 3 (raw 525 255) node74 (checkMixedTreeAt_sound Shard09.box4 Shard09.tree4 Shard09.ok4) rfl rfl

def box76 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node76 : Good box76 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard02.box0 Shard02.tree0 Shard02.ok0) (checkMixedTreeAt_sound Shard26.box4 Shard26.tree4 Shard26.ok4) rfl rfl

def box77 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node77 : Good box77 :=
  join 4 (raw 525 255) node76 (checkMixedTreeAt_sound Shard17.box1 Shard17.tree1 Shard17.ok1) rfl rfl

def box78 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node78 : Good box78 :=
  join 3 (raw 525 255) node77 (checkMixedTreeAt_sound Shard04.box2 Shard04.tree2 Shard04.ok2) rfl rfl

def box79 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node79 : Good box79 :=
  join 0 (raw 175 1023) node75 node78 rfl rfl

def box80 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node80 : Good box80 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard07.box2 Shard07.tree2 Shard07.ok2) node79 rfl rfl

def box81 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 1023) (raw 875 511) (raw 525 255))⟩
private theorem node81 : Good box81 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard24.box3 Shard24.tree3 Shard24.ok3) (checkMixedTreeAt_sound Shard10.box3 Shard10.tree3 Shard10.ok3) rfl rfl

def box82 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 1023) (raw 525 255) (raw 525 255))⟩
private theorem node82 : Good box82 :=
  join 3 (raw 875 511) node81 (checkMixedTreeAt_sound Shard20.box3 Shard20.tree3 Shard20.ok3) rfl rfl

def box83 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node83 : Good box83 :=
  join 2 (raw 875 1023) node82 (checkMixedTreeAt_sound Shard24.box4 Shard24.tree4 Shard24.ok4) rfl rfl

def box84 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node84 : Good box84 :=
  join 1 (raw 525 1023) node83 (checkMixedTreeAt_sound Shard32.box5 Shard32.tree5 Shard32.ok5) rfl rfl

def box85 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 875 511) (raw 525 255))⟩
private theorem node85 : Good box85 :=
  join 2 (raw 875 1023) (checkMixedTreeAt_sound Shard03.box1 Shard03.tree1 Shard03.ok1) (checkMixedTreeAt_sound Shard17.box2 Shard17.tree2 Shard17.ok2) rfl rfl

def box86 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node86 : Good box86 :=
  join 3 (raw 875 511) node85 (checkMixedTreeAt_sound Shard06.box2 Shard06.tree2 Shard06.ok2) rfl rfl

def box87 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node87 : Good box87 :=
  join 0 (raw 525 1023) node84 node86 rfl rfl

def box88 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 875 511) (raw 525 255))⟩
private theorem node88 : Good box88 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard28.box2 Shard28.tree2 Shard28.ok2) (checkMixedTreeAt_sound Shard19.box5 Shard19.tree5 Shard19.ok5) rfl rfl

def box89 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node89 : Good box89 :=
  join 3 (raw 875 511) node88 (checkMixedTreeAt_sound Shard08.box3 Shard08.tree3 Shard08.ok3) rfl rfl

def box90 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node90 : Good box90 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard25.box1 Shard25.tree1 Shard25.ok1) (checkMixedTreeAt_sound Shard11.box2 Shard11.tree2 Shard11.ok2) rfl rfl

def box91 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node91 : Good box91 :=
  join 1 (raw 525 1023) node89 node90 rfl rfl

def box92 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 875 511) (raw 525 255))⟩
private theorem node92 : Good box92 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard31.box1 Shard31.tree1 Shard31.ok1) (checkMixedTreeAt_sound Shard26.box5 Shard26.tree5 Shard26.ok5) rfl rfl

def box93 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node93 : Good box93 :=
  join 3 (raw 875 511) node92 (checkMixedTreeAt_sound Shard29.box0 Shard29.tree0 Shard29.ok0) rfl rfl

def box94 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node94 : Good box94 :=
  join 0 (raw 525 1023) node91 node93 rfl rfl

def box95 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node95 : Good box95 :=
  join 2 (raw 525 511) node87 node94 rfl rfl

def box96 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node96 : Good box96 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard07.box3 Shard07.tree3 Shard07.ok3) (checkMixedTreeAt_sound Shard25.box2 Shard25.tree2 Shard25.ok2) rfl rfl

def box97 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node97 : Good box97 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard28.box3 Shard28.tree3 Shard28.ok3) (checkMixedTreeAt_sound Shard18.box3 Shard18.tree3 Shard18.ok3) rfl rfl

def box98 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node98 : Good box98 :=
  join 0 (raw 525 1023) node96 node97 rfl rfl

def box99 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node99 : Good box99 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard16.box2 Shard16.tree2 Shard16.ok2) (checkMixedTreeAt_sound Shard03.box2 Shard03.tree2 Shard03.ok2) rfl rfl

def box100 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node100 : Good box100 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard18.box4 Shard18.tree4 Shard18.ok4) (checkMixedTreeAt_sound Shard19.box6 Shard19.tree6 Shard19.ok6) rfl rfl

def box101 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node101 : Good box101 :=
  join 1 (raw 525 1023) node99 node100 rfl rfl

def box102 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 875 511) (raw 175 63))⟩
private theorem node102 : Good box102 :=
  join 2 (raw 1225 1023) (checkMixedTreeAt_sound Shard20.box4 Shard20.tree4 Shard20.ok4) (checkMixedTreeAt_sound Shard07.box4 Shard07.tree4 Shard07.ok4) rfl rfl

def box103 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node103 : Good box103 :=
  join 3 (raw 875 511) node102 (checkMixedTreeAt_sound Shard06.box3 Shard06.tree3 Shard06.ok3) rfl rfl

def box104 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node104 : Good box104 :=
  join 0 (raw 525 1023) node101 node103 rfl rfl

def box105 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node105 : Good box105 :=
  join 2 (raw 525 511) node98 node104 rfl rfl

def box106 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node106 : Good box106 :=
  join 4 (raw 525 255) node95 node105 rfl rfl

def box107 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node107 : Good box107 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard18.box5 Shard18.tree5 Shard18.ok5) (checkMixedTreeAt_sound Shard23.box1 Shard23.tree1 Shard23.ok1) rfl rfl

def box108 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node108 : Good box108 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard11.box3 Shard11.tree3 Shard11.ok3) (checkMixedTreeAt_sound Shard18.box6 Shard18.tree6 Shard18.ok6) rfl rfl

def box109 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node109 : Good box109 :=
  join 2 (raw 525 511) node107 node108 rfl rfl

def box110 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node110 : Good box110 :=
  join 3 (raw 525 255) node106 node109 rfl rfl

def box111 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node111 : Good box111 :=
  join 0 (raw 175 511) node80 node110 rfl rfl

def box112 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node112 : Good box112 :=
  join 2 (raw 175 255) node72 node111 rfl rfl

def box113 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 159) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node113 : Good box113 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard21.box2 Shard21.tree2 Shard21.ok2) (checkMixedTreeAt_sound Shard24.box5 Shard24.tree5 Shard24.ok5) rfl rfl

def box114 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node114 : Good box114 :=
  join 1 (raw 525 511) node113 (checkMixedTreeAt_sound Shard11.box4 Shard11.tree4 Shard11.ok4) rfl rfl

def box115 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node115 : Good box115 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard13.box2 Shard13.tree2 Shard13.ok2) (checkMixedTreeAt_sound Shard22.box6 Shard22.tree6 Shard22.ok6) rfl rfl

def box116 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node116 : Good box116 :=
  join 1 (raw 525 511) node115 (checkMixedTreeAt_sound Shard07.box5 Shard07.tree5 Shard07.ok5) rfl rfl

def box117 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node117 : Good box117 :=
  join 0 (raw 23 159) node114 node116 rfl rfl

def box118 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 159) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node118 : Good box118 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard15.box3 Shard15.tree3 Shard15.ok3) (checkMixedTreeAt_sound Shard27.box2 Shard27.tree2 Shard27.ok2) rfl rfl

def box119 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node119 : Good box119 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard19.box7 Shard19.tree7 Shard19.ok7) (checkMixedTreeAt_sound Shard29.box1 Shard29.tree1 Shard29.ok1) rfl rfl

def box120 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node120 : Good box120 :=
  join 0 (raw 23 159) node118 node119 rfl rfl

def box121 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node121 : Good box121 :=
  join 4 (raw 525 255) node117 node120 rfl rfl

def box122 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node122 : Good box122 :=
  join 3 (raw 525 255) node121 (checkMixedTreeAt_sound Shard25.box3 Shard25.tree3 Shard25.ok3) rfl rfl

def box123 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 525 255))⟩
private theorem node123 : Good box123 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard13.box3 Shard13.tree3 Shard13.ok3) (checkMixedTreeAt_sound Shard04.box3 Shard04.tree3 Shard04.ok3) rfl rfl

def box124 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 525 511) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node124 : Good box124 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard04.box4 Shard04.tree4 Shard04.ok4) (checkMixedTreeAt_sound Shard18.box7 Shard18.tree7 Shard18.ok7) rfl rfl

def box125 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node125 : Good box125 :=
  join 2 (raw 525 511) node123 node124 rfl rfl

def box126 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 255))⟩
private theorem node126 : Good box126 :=
  join 1 (raw 525 511) node125 (checkMixedTreeAt_sound Shard15.box4 Shard15.tree4 Shard15.ok4) rfl rfl

def box127 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node127 : Good box127 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard06.box4 Shard06.tree4 Shard06.ok4) (checkMixedTreeAt_sound Shard06.box5 Shard06.tree5 Shard06.ok5) rfl rfl

def box128 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 525 255) (raw 175 63))⟩
private theorem node128 : Good box128 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard03.box3 Shard03.tree3 Shard03.ok3) node127 rfl rfl

def box129 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node129 : Good box129 :=
  join 2 (raw 525 511) node128 (checkMixedTreeAt_sound Shard22.box7 Shard22.tree7 Shard22.ok7) rfl rfl

def box130 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node130 : Good box130 :=
  join 1 (raw 525 511) node129 (checkMixedTreeAt_sound Shard21.box3 Shard21.tree3 Shard21.ok3) rfl rfl

def box131 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node131 : Good box131 :=
  join 4 (raw 525 255) node126 node130 rfl rfl

def box132 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 875 1023) (raw 875 1023) (raw 175 63) (raw 175 63))⟩
private theorem node132 : Good box132 :=
  join 3 (raw 1225 511) (checkMixedTreeAt_sound Shard11.box5 Shard11.tree5 Shard11.ok5) (checkMixedTreeAt_sound Shard27.box3 Shard27.tree3 Shard27.ok3) rfl rfl

def box133 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 875 1023) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node133 : Good box133 :=
  join 2 (raw 875 1023) node132 (checkMixedTreeAt_sound Shard14.box3 Shard14.tree3 Shard14.ok3) rfl rfl

def box134 : PureBox := ⟨(vec (raw 69 159) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node134 : Good box134 :=
  join 1 (raw 875 1023) node133 (checkMixedTreeAt_sound Shard20.box5 Shard20.tree5 Shard20.ok5) rfl rfl

def box135 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 175 63))⟩
private theorem node135 : Good box135 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard01.box1 Shard01.tree1 Shard01.ok1) node134 rfl rfl

def box136 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node136 : Good box136 :=
  join 2 (raw 525 511) node135 (checkMixedTreeAt_sound Shard31.box2 Shard31.tree2 Shard31.ok2) rfl rfl

def box137 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node137 : Good box137 :=
  join 1 (raw 525 511) node136 (checkMixedTreeAt_sound Shard29.box2 Shard29.tree2 Shard29.ok2) rfl rfl

def box138 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node138 : Good box138 :=
  join 3 (raw 525 255) node131 node137 rfl rfl

def box139 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node139 : Good box139 :=
  join 0 (raw 23 79) node122 node138 rfl rfl

def box140 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 525 255) (raw 175 63))⟩
private theorem node140 : Good box140 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard10.box4 Shard10.tree4 Shard10.ok4) (checkMixedTreeAt_sound Shard23.box2 Shard23.tree2 Shard23.ok2) rfl rfl

def box141 : PureBox := ⟨(vec (raw 23 39) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node141 : Good box141 :=
  join 3 (raw 525 255) node140 (checkMixedTreeAt_sound Shard14.box4 Shard14.tree4 Shard14.ok4) rfl rfl

def box142 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node142 : Good box142 :=
  join 0 (raw 23 39) node139 node141 rfl rfl

def box143 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
private theorem node143 : Good box143 :=
  join 1 (raw 175 255) node112 node142 rfl rfl

def box144 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63))⟩
theorem node144 : Good box144 :=
  join 3 (raw 175 127) node65 node143 rfl rfl

def box145 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node145 : Good box145 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard08.box5 Shard08.tree5 Shard08.ok5) (checkMixedTreeAt_sound Shard29.box3 Shard29.tree3 Shard29.ok3) rfl rfl

def box146 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node146 : Good box146 :=
  join 3 (raw 525 255) node145 (checkMixedTreeAt_sound Shard25.box4 Shard25.tree4 Shard25.ok4) rfl rfl

def box147 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node147 : Good box147 :=
  join 2 (raw 525 255) node146 (checkMixedTreeAt_sound Shard24.box6 Shard24.tree6 Shard24.ok6) rfl rfl

def box148 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node148 : Good box148 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard28.box4 Shard28.tree4 Shard28.ok4) (checkMixedTreeAt_sound Shard32.box6 Shard32.tree6 Shard32.ok6) rfl rfl

def box149 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node149 : Good box149 :=
  join 3 (raw 525 255) node148 (checkMixedTreeAt_sound Shard01.box2 Shard01.tree2 Shard01.ok2) rfl rfl

def box150 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node150 : Good box150 :=
  join 2 (raw 525 255) node149 (checkMixedTreeAt_sound Shard19.box8 Shard19.tree8 Shard19.ok8) rfl rfl

def box151 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node151 : Good box151 :=
  join 0 (raw 175 1023) node147 node150 rfl rfl

def box152 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
theorem node152 : Good box152 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard08.box4 Shard08.tree4 Shard08.ok4) node151 rfl rfl

def box153 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 511) (raw 875 511) (raw 525 255))⟩
private theorem node153 : Good box153 :=
  join 4 (raw 875 511) (checkMixedTreeAt_sound Shard22.box8 Shard22.tree8 Shard22.ok8) (checkMixedTreeAt_sound Shard17.box3 Shard17.tree3 Shard17.ok3) rfl rfl

def box154 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node154 : Good box154 :=
  join 3 (raw 875 511) node153 (checkMixedTreeAt_sound Shard09.box5 Shard09.tree5 Shard09.ok5) rfl rfl

def box155 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 525 1023) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node155 : Good box155 :=
  join 2 (raw 875 511) node154 (checkMixedTreeAt_sound Shard14.box5 Shard14.tree5 Shard14.ok5) rfl rfl

def box156 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node156 : Good box156 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard30.box2 Shard30.tree2 Shard30.ok2) (checkMixedTreeAt_sound Shard20.box6 Shard20.tree6 Shard20.ok6) rfl rfl

def box157 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node157 : Good box157 :=
  join 2 (raw 875 511) node156 (checkMixedTreeAt_sound Shard22.box9 Shard22.tree9 Shard22.ok9) rfl rfl

def box158 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node158 : Good box158 :=
  join 1 (raw 525 1023) node155 node157 rfl rfl

def box159 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 875 511) (raw 525 255) (raw 525 255))⟩
private theorem node159 : Good box159 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard14.box6 Shard14.tree6 Shard14.ok6) (checkMixedTreeAt_sound Shard15.box5 Shard15.tree5 Shard15.ok5) rfl rfl

def box160 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node160 : Good box160 :=
  join 2 (raw 875 511) node159 (checkMixedTreeAt_sound Shard23.box3 Shard23.tree3 Shard23.ok3) rfl rfl

def box161 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node161 : Good box161 :=
  join 0 (raw 525 1023) node158 node160 rfl rfl

def box162 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 525 1023) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node162 : Good box162 :=
  join 2 (raw 875 511) (checkMixedTreeAt_sound Shard16.box3 Shard16.tree3 Shard16.ok3) (checkMixedTreeAt_sound Shard22.box10 Shard22.tree10 Shard22.ok10) rfl rfl

def box163 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 875 511) (raw 525 255) (raw 175 63))⟩
private theorem node163 : Good box163 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard29.box4 Shard29.tree4 Shard29.ok4) (checkMixedTreeAt_sound Shard27.box4 Shard27.tree4 Shard27.ok4) rfl rfl

def box164 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node164 : Good box164 :=
  join 2 (raw 875 511) node163 (checkMixedTreeAt_sound Shard07.box6 Shard07.tree6 Shard07.ok6) rfl rfl

def box165 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node165 : Good box165 :=
  join 1 (raw 525 1023) node162 node164 rfl rfl

def box166 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 875 511) (raw 525 255) (raw 175 63))⟩
private theorem node166 : Good box166 :=
  join 3 (raw 875 511) (checkMixedTreeAt_sound Shard23.box4 Shard23.tree4 Shard23.ok4) (checkMixedTreeAt_sound Shard12.box2 Shard12.tree2 Shard12.ok2) rfl rfl

def box167 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node167 : Good box167 :=
  join 2 (raw 875 511) node166 (checkMixedTreeAt_sound Shard26.box6 Shard26.tree6 Shard26.ok6) rfl rfl

def box168 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node168 : Good box168 :=
  join 0 (raw 525 1023) node165 node167 rfl rfl

def box169 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node169 : Good box169 :=
  join 4 (raw 525 255) node161 node168 rfl rfl

def box170 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node170 : Good box170 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box7 Shard14.tree7 Shard14.ok7) (checkMixedTreeAt_sound Shard14.box8 Shard14.tree8 Shard14.ok8) rfl rfl

def box171 : PureBox := ⟨(vec (raw 525 1023) (raw 525 1023) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node171 : Good box171 :=
  join 2 (raw 875 511) (checkMixedTreeAt_sound Shard24.box7 Shard24.tree7 Shard24.ok7) (checkMixedTreeAt_sound Shard16.box4 Shard16.tree4 Shard16.ok4) rfl rfl

def box172 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node172 : Good box172 :=
  join 0 (raw 525 1023) node170 node171 rfl rfl

def box173 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node173 : Good box173 :=
  join 3 (raw 525 255) node169 node172 rfl rfl

def box174 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 525 255)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node174 : Good box174 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard05.box4 Shard05.tree4 Shard05.ok4) (checkMixedTreeAt_sound Shard14.box9 Shard14.tree9 Shard14.ok9) rfl rfl

def box175 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
theorem node175 : Good box175 :=
  join 2 (raw 525 255) node173 node174 rfl rfl

def box176 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63))⟩
end Li5Cert
end AtomicIonization.Unconditional
