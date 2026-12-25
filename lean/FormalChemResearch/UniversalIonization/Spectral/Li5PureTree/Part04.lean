module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureTree.Part03

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion
namespace Li5Cert
private theorem node534 : Good box534 :=
  join 4 (raw 1225 127) (checkMixedTreeAt_sound Shard16.box16 Shard16.tree16 Shard16.ok16) (checkMixedTreeAt_sound Shard27.box15 Shard27.tree15 Shard27.ok15) rfl rfl

def box535 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node535 : Good box535 :=
  join 3 (raw 1225 127) node534 (checkMixedTreeAt_sound Shard21.box15 Shard21.tree15 Shard21.ok15) rfl rfl

def box536 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 1225 127)), (vec (raw 69 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node536 : Good box536 :=
  join 2 (raw 2625 255) (checkMixedTreeAt_sound Shard07.box19 Shard07.tree19 Shard07.ok19) (checkMixedTreeAt_sound Shard16.box17 Shard16.tree17 Shard16.ok17) rfl rfl

def box537 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node537 : Good box537 :=
  join 2 (raw 1225 127) node535 node536 rfl rfl

def box538 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node538 : Good box538 :=
  join 0 (raw 69 159) node537 (checkMixedTreeAt_sound Shard14.box19 Shard14.tree19 Shard14.ok19) rfl rfl

def box539 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 1225 127) (raw 1225 127) (raw 175 15))⟩
private theorem node539 : Good box539 :=
  join 4 (raw 1225 127) (checkMixedTreeAt_sound Shard20.box18 Shard20.tree18 Shard20.ok18) (checkMixedTreeAt_sound Shard12.box18 Shard12.tree18 Shard12.ok18) rfl rfl

def box540 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node540 : Good box540 :=
  join 3 (raw 1225 127) node539 (checkMixedTreeAt_sound Shard18.box18 Shard18.tree18 Shard18.ok18) rfl rfl

def box541 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node541 : Good box541 :=
  join 2 (raw 1225 127) node540 (checkMixedTreeAt_sound Shard08.box17 Shard08.tree17 Shard08.ok17) rfl rfl

def box542 : PureBox := ⟨(vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node542 : Good box542 :=
  join 0 (raw 69 159) node541 (checkMixedTreeAt_sound Shard23.box18 Shard23.tree18 Shard23.ok18) rfl rfl

def box543 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node543 : Good box543 :=
  join 1 (raw 875 255) node538 node542 rfl rfl

def box544 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node544 : Good box544 :=
  join 1 (raw 525 127) node543 (checkMixedTreeAt_sound Shard24.box15 Shard24.tree15 Shard24.ok15) rfl rfl

def box545 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node545 : Good box545 :=
  join 2 (raw 525 63) node533 node544 rfl rfl

def box546 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node546 : Good box546 :=
  join 0 (raw 23 79) node524 node545 rfl rfl

def box547 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node547 : Good box547 :=
  join 0 (raw 23 39) node546 (checkMixedTreeAt_sound Shard23.box19 Shard23.tree19 Shard23.ok19) rfl rfl

def box548 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node548 : Good box548 :=
  join 0 (raw 23 19) node547 (checkMixedTreeAt_sound Shard02.box15 Shard02.tree15 Shard02.ok15) rfl rfl

def box549 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node549 : Good box549 :=
  join 0 (raw 175 127) node548 (checkMixedTreeAt_sound Shard11.box16 Shard11.tree16 Shard11.ok16) rfl rfl

def box550 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node550 : Good box550 :=
  join 1 (raw 175 63) node486 node549 rfl rfl

def box551 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node551 : Good box551 :=
  join 0 (raw 175 63) node550 (checkMixedTreeAt_sound Shard05.box18 Shard05.tree18 Shard05.ok18) rfl rfl

def box552 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node552 : Good box552 :=
  join 2 (raw 175 31) node461 node551 rfl rfl

def box553 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node553 : Good box553 :=
  join 1 (raw 175 31) node552 (checkMixedTreeAt_sound Shard22.box19 Shard22.tree19 Shard22.ok19) rfl rfl

def box554 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node554 : Good box554 :=
  join 0 (raw 175 31) node553 (checkMixedTreeAt_sound Shard31.box13 Shard31.tree13 Shard31.ok13) rfl rfl

def box555 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7))⟩
private theorem node555 : Good box555 :=
  join 3 (raw 175 63) (checkMixedTreeAt_sound Shard30.box17 Shard30.tree17 Shard30.ok17) (checkMixedTreeAt_sound Shard04.box17 Shard04.tree17 Shard04.ok17) rfl rfl

def box556 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node556 : Good box556 :=
  join 2 (raw 175 63) node555 (checkMixedTreeAt_sound Shard04.box18 Shard04.tree18 Shard04.ok18) rfl rfl

def box557 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node557 : Good box557 :=
  join 1 (raw 175 63) node556 (checkMixedTreeAt_sound Shard20.box19 Shard20.tree19 Shard20.ok19) rfl rfl

def box558 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7))⟩
private theorem node558 : Good box558 :=
  join 0 (raw 175 63) node557 (checkMixedTreeAt_sound Shard27.box16 Shard27.tree16 Shard27.ok16) rfl rfl

def box559 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node559 : Good box559 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard11.box17 Shard11.tree17 Shard11.ok17) (checkMixedTreeAt_sound Shard17.box13 Shard17.tree13 Shard17.ok13) rfl rfl

def box560 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node560 : Good box560 :=
  join 0 (raw 23 19) node559 (checkMixedTreeAt_sound Shard01.box14 Shard01.tree14 Shard01.ok14) rfl rfl

def box561 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7))⟩
private theorem node561 : Good box561 :=
  join 0 (raw 175 127) node560 (checkMixedTreeAt_sound Shard17.box14 Shard17.tree14 Shard17.ok14) rfl rfl

def box562 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node562 : Good box562 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard32.box19 Shard32.tree19 Shard32.ok19) (checkMixedTreeAt_sound Shard14.box20 Shard14.tree20 Shard14.ok20) rfl rfl

def box563 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node563 : Good box563 :=
  join 0 (raw 23 19) node562 (checkMixedTreeAt_sound Shard31.box14 Shard31.tree14 Shard31.ok14) rfl rfl

def box564 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node564 : Good box564 :=
  join 0 (raw 175 127) node563 (checkMixedTreeAt_sound Shard26.box15 Shard26.tree15 Shard26.ok15) rfl rfl

def box565 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node565 : Good box565 :=
  join 2 (raw 175 63) node561 node564 rfl rfl

def box566 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node566 : Good box566 :=
  join 1 (raw 175 63) node565 (checkMixedTreeAt_sound Shard01.box15 Shard01.tree15 Shard01.ok15) rfl rfl

def box567 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node567 : Good box567 :=
  join 0 (raw 175 63) node566 (checkMixedTreeAt_sound Shard24.box16 Shard24.tree16 Shard24.ok16) rfl rfl

def box568 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7))⟩
private theorem node568 : Good box568 :=
  join 3 (raw 175 31) node558 node567 rfl rfl

def box569 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node569 : Good box569 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard07.box20 Shard07.tree20 Shard07.ok20) (checkMixedTreeAt_sound Shard05.box19 Shard05.tree19 Shard05.ok19) rfl rfl

def box570 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node570 : Good box570 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard19.box18 Shard19.tree18 Shard19.ok18) (checkMixedTreeAt_sound Shard22.box20 Shard22.tree20 Shard22.ok20) rfl rfl

def box571 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node571 : Good box571 :=
  join 1 (raw 175 127) node569 node570 rfl rfl

def box572 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node572 : Good box572 :=
  join 0 (raw 23 19) node571 (checkMixedTreeAt_sound Shard22.box21 Shard22.tree21 Shard22.ok21) rfl rfl

def box573 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node573 : Good box573 :=
  join 0 (raw 175 127) node572 (checkMixedTreeAt_sound Shard08.box18 Shard08.tree18 Shard08.ok18) rfl rfl

def box574 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 1575 127))⟩
private theorem node574 : Good box574 :=
  join 1 (raw 1575 511) (checkMixedTreeAt_sound Shard27.box17 Shard27.tree17 Shard27.ok17) (checkMixedTreeAt_sound Shard19.box19 Shard19.tree19 Shard19.ok19) rfl rfl

def box575 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 1225 127) (raw 1225 127) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node575 : Good box575 :=
  join 4 (raw 1575 127) node574 (checkMixedTreeAt_sound Shard31.box15 Shard31.tree15 Shard31.ok15) rfl rfl

def box576 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node576 : Good box576 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard01.box16 Shard01.tree16 Shard01.ok16) node575 rfl rfl

def box577 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 875 63))⟩
private theorem node577 : Good box577 :=
  join 1 (raw 875 255) node576 (checkMixedTreeAt_sound Shard14.box21 Shard14.tree21 Shard14.ok21) rfl rfl

def box578 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node578 : Good box578 :=
  join 4 (raw 875 63) node577 (checkMixedTreeAt_sound Shard05.box20 Shard05.tree20 Shard05.ok20) rfl rfl

def box579 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node579 : Good box579 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard17.box15 Shard17.tree15 Shard17.ok15) node578 rfl rfl

def box580 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node580 : Good box580 :=
  join 1 (raw 525 127) node579 (checkMixedTreeAt_sound Shard27.box18 Shard27.tree18 Shard27.ok18) rfl rfl

def box581 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node581 : Good box581 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard09.box19 Shard09.tree19 Shard09.ok19) node580 rfl rfl

def box582 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node582 : Good box582 :=
  join 4 (raw 525 31) node581 (checkMixedTreeAt_sound Shard12.box19 Shard12.tree19 Shard12.ok19) rfl rfl

def box583 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 525 31))⟩
private theorem node583 : Good box583 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard08.box19 Shard08.tree19 Shard08.ok19) (checkMixedTreeAt_sound Shard21.box16 Shard21.tree16 Shard21.ok16) rfl rfl

def box584 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node584 : Good box584 :=
  join 4 (raw 525 31) node583 (checkMixedTreeAt_sound Shard09.box20 Shard09.tree20 Shard09.ok20) rfl rfl

def box585 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node585 : Good box585 :=
  join 0 (raw 23 79) node582 node584 rfl rfl

def box586 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node586 : Good box586 :=
  join 0 (raw 23 39) node585 (checkMixedTreeAt_sound Shard03.box17 Shard03.tree17 Shard03.ok17) rfl rfl

def box587 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node587 : Good box587 :=
  join 0 (raw 23 19) node586 (checkMixedTreeAt_sound Shard31.box16 Shard31.tree16 Shard31.ok16) rfl rfl

def box588 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node588 : Good box588 :=
  join 0 (raw 175 127) node587 (checkMixedTreeAt_sound Shard29.box15 Shard29.tree15 Shard29.ok15) rfl rfl

def box589 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node589 : Good box589 :=
  join 1 (raw 175 63) node573 node588 rfl rfl

def box590 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node590 : Good box590 :=
  join 0 (raw 175 63) node589 (checkMixedTreeAt_sound Shard07.box21 Shard07.tree21 Shard07.ok21) rfl rfl

def box591 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node591 : Good box591 :=
  join 2 (raw 175 31) node568 node590 rfl rfl

def box592 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node592 : Good box592 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard04.box19 Shard04.tree19 Shard04.ok19) (checkMixedTreeAt_sound Shard07.box22 Shard07.tree22 Shard07.ok22) rfl rfl

def box593 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node593 : Good box593 :=
  join 0 (raw 175 63) node592 (checkMixedTreeAt_sound Shard19.box20 Shard19.tree20 Shard19.ok20) rfl rfl

def box594 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node594 : Good box594 :=
  join 1 (raw 175 31) node591 node593 rfl rfl

def box595 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node595 : Good box595 :=
  join 0 (raw 175 31) node594 (checkMixedTreeAt_sound Shard01.box17 Shard01.tree17 Shard01.ok17) rfl rfl

def box596 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7))⟩
private theorem node596 : Good box596 :=
  join 4 (raw 175 15) node554 node595 rfl rfl

def box597 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node597 : Good box597 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard13.box17 Shard13.tree17 Shard13.ok17) (checkMixedTreeAt_sound Shard12.box20 Shard12.tree20 Shard12.ok20) rfl rfl

def box598 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node598 : Good box598 :=
  join 2 (raw 175 127) (checkMixedTreeAt_sound Shard17.box16 Shard17.tree16 Shard17.ok16) node597 rfl rfl

def box599 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node599 : Good box599 :=
  join 1 (raw 175 127) node598 (checkMixedTreeAt_sound Shard04.box20 Shard04.tree20 Shard04.ok20) rfl rfl

def box600 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node600 : Good box600 :=
  join 0 (raw 23 19) node599 (checkMixedTreeAt_sound Shard21.box17 Shard21.tree17 Shard21.ok17) rfl rfl

def box601 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7))⟩
private theorem node601 : Good box601 :=
  join 0 (raw 175 127) node600 (checkMixedTreeAt_sound Shard02.box16 Shard02.tree16 Shard02.ok16) rfl rfl

def box602 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node602 : Good box602 :=
  join 2 (raw 175 63) node601 (checkMixedTreeAt_sound Shard10.box15 Shard10.tree15 Shard10.ok15) rfl rfl

def box603 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node603 : Good box603 :=
  join 1 (raw 175 63) node602 (checkMixedTreeAt_sound Shard25.box18 Shard25.tree18 Shard25.ok18) rfl rfl

def box604 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7))⟩
private theorem node604 : Good box604 :=
  join 0 (raw 175 63) node603 (checkMixedTreeAt_sound Shard30.box18 Shard30.tree18 Shard30.ok18) rfl rfl

def box605 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node605 : Good box605 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard10.box16 Shard10.tree16 Shard10.ok16) (checkMixedTreeAt_sound Shard26.box16 Shard26.tree16 Shard26.ok16) rfl rfl

def box606 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node606 : Good box606 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard03.box18 Shard03.tree18 Shard03.ok18) (checkMixedTreeAt_sound Shard06.box18 Shard06.tree18 Shard06.ok18) rfl rfl

def box607 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node607 : Good box607 :=
  join 1 (raw 175 127) node605 node606 rfl rfl

def box608 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node608 : Good box608 :=
  join 0 (raw 23 19) node607 (checkMixedTreeAt_sound Shard20.box20 Shard20.tree20 Shard20.ok20) rfl rfl

def box609 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node609 : Good box609 :=
  join 0 (raw 175 127) node608 (checkMixedTreeAt_sound Shard30.box19 Shard30.tree19 Shard30.ok19) rfl rfl

def box610 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 875 63) (raw 875 63))⟩
private theorem node610 : Good box610 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard31.box17 Shard31.tree17 Shard31.ok17) (checkMixedTreeAt_sound Shard15.box19 Shard15.tree19 Shard15.ok19) rfl rfl

def box611 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 875 63) (raw 875 63))⟩
private theorem node611 : Good box611 :=
  join 1 (raw 875 255) node610 (checkMixedTreeAt_sound Shard11.box18 Shard11.tree18 Shard11.ok18) rfl rfl

def box612 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 875 63) (raw 525 31))⟩
private theorem node612 : Good box612 :=
  join 4 (raw 875 63) node611 (checkMixedTreeAt_sound Shard20.box21 Shard20.tree21 Shard20.ok21) rfl rfl

def box613 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node613 : Good box613 :=
  join 3 (raw 875 63) node612 (checkMixedTreeAt_sound Shard16.box18 Shard16.tree18 Shard16.ok18) rfl rfl

def box614 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node614 : Good box614 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard29.box16 Shard29.tree16 Shard29.ok16) node613 rfl rfl

def box615 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node615 : Good box615 :=
  join 1 (raw 525 127) node614 (checkMixedTreeAt_sound Shard10.box17 Shard10.tree17 Shard10.ok17) rfl rfl

def box616 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node616 : Good box616 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard02.box17 Shard02.tree17 Shard02.ok17) node615 rfl rfl

def box617 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 525 31) (raw 175 7))⟩
private theorem node617 : Good box617 :=
  join 4 (raw 525 31) node616 (checkMixedTreeAt_sound Shard01.box18 Shard01.tree18 Shard01.ok18) rfl rfl

def box618 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node618 : Good box618 :=
  join 3 (raw 525 31) node617 (checkMixedTreeAt_sound Shard04.box21 Shard04.tree21 Shard04.ok21) rfl rfl

def box619 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 525 31) (raw 525 31))⟩
private theorem node619 : Good box619 :=
  join 2 (raw 525 63) (checkMixedTreeAt_sound Shard11.box19 Shard11.tree19 Shard11.ok19) (checkMixedTreeAt_sound Shard19.box21 Shard19.tree21 Shard19.ok21) rfl rfl

def box620 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 525 31) (raw 175 7))⟩
private theorem node620 : Good box620 :=
  join 4 (raw 525 31) node619 (checkMixedTreeAt_sound Shard19.box22 Shard19.tree22 Shard19.ok22) rfl rfl

def box621 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node621 : Good box621 :=
  join 3 (raw 525 31) node620 (checkMixedTreeAt_sound Shard03.box19 Shard03.tree19 Shard03.ok19) rfl rfl

def box622 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node622 : Good box622 :=
  join 0 (raw 23 79) node618 node621 rfl rfl

def box623 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node623 : Good box623 :=
  join 0 (raw 23 39) node622 (checkMixedTreeAt_sound Shard16.box19 Shard16.tree19 Shard16.ok19) rfl rfl

def box624 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node624 : Good box624 :=
  join 0 (raw 23 19) node623 (checkMixedTreeAt_sound Shard21.box18 Shard21.tree18 Shard21.ok18) rfl rfl

def box625 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node625 : Good box625 :=
  join 0 (raw 175 127) node624 (checkMixedTreeAt_sound Shard25.box19 Shard25.tree19 Shard25.ok19) rfl rfl

def box626 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node626 : Good box626 :=
  join 1 (raw 175 63) node609 node625 rfl rfl

def box627 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node627 : Good box627 :=
  join 0 (raw 175 63) node626 (checkMixedTreeAt_sound Shard16.box20 Shard16.tree20 Shard16.ok20) rfl rfl

def box628 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node628 : Good box628 :=
  join 2 (raw 175 31) node604 node627 rfl rfl

def box629 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node629 : Good box629 :=
  join 1 (raw 175 31) node628 (checkMixedTreeAt_sound Shard05.box21 Shard05.tree21 Shard05.ok21) rfl rfl

def box630 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node630 : Good box630 :=
  join 0 (raw 175 31) node629 (checkMixedTreeAt_sound Shard32.box20 Shard32.tree20 Shard32.ok20) rfl rfl

def box631 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7))⟩
private theorem node631 : Good box631 :=
  join 3 (raw 175 15) node596 node630 rfl rfl

def box632 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 127) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node632 : Good box632 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard26.box17 Shard26.tree17 Shard26.ok17) (checkMixedTreeAt_sound Shard24.box17 Shard24.tree17 Shard24.ok17) rfl rfl

def box633 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node633 : Good box633 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard23.box20 Shard23.tree20 Shard23.ok20) (checkMixedTreeAt_sound Shard08.box20 Shard08.tree20 Shard08.ok20) rfl rfl

def box634 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node634 : Good box634 :=
  join 1 (raw 175 127) node632 node633 rfl rfl

def box635 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node635 : Good box635 :=
  join 0 (raw 23 19) node634 (checkMixedTreeAt_sound Shard12.box21 Shard12.tree21 Shard12.ok21) rfl rfl

def box636 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node636 : Good box636 :=
  join 0 (raw 175 127) node635 (checkMixedTreeAt_sound Shard30.box20 Shard30.tree20 Shard30.ok20) rfl rfl

def box637 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 875 63) (raw 875 63))⟩
private theorem node637 : Good box637 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard09.box21 Shard09.tree21 Shard09.ok21) (checkMixedTreeAt_sound Shard18.box19 Shard18.tree19 Shard18.ok19) rfl rfl

def box638 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 875 63) (raw 525 31))⟩
private theorem node638 : Good box638 :=
  join 4 (raw 875 63) node637 (checkMixedTreeAt_sound Shard25.box20 Shard25.tree20 Shard25.ok20) rfl rfl

def box639 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 875 63) (raw 525 31) (raw 525 31))⟩
private theorem node639 : Good box639 :=
  join 3 (raw 875 63) node638 (checkMixedTreeAt_sound Shard27.box19 Shard27.tree19 Shard27.ok19) rfl rfl

def box640 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node640 : Good box640 :=
  join 2 (raw 875 63) node639 (checkMixedTreeAt_sound Shard28.box17 Shard28.tree17 Shard28.ok17) rfl rfl

def box641 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 525 127) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node641 : Good box641 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard05.box22 Shard05.tree22 Shard05.ok22) node640 rfl rfl

def box642 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 525 31) (raw 525 31))⟩
private theorem node642 : Good box642 :=
  join 1 (raw 525 127) node641 (checkMixedTreeAt_sound Shard10.box18 Shard10.tree18 Shard10.ok18) rfl rfl

def box643 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 525 31) (raw 175 7))⟩
private theorem node643 : Good box643 :=
  join 4 (raw 525 31) node642 (checkMixedTreeAt_sound Shard02.box18 Shard02.tree18 Shard02.ok18) rfl rfl

def box644 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 525 31) (raw 175 7) (raw 175 7))⟩
private theorem node644 : Good box644 :=
  join 3 (raw 525 31) node643 (checkMixedTreeAt_sound Shard01.box19 Shard01.tree19 Shard01.ok19) rfl rfl

def box645 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 79) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node645 : Good box645 :=
  join 2 (raw 525 31) node644 (checkMixedTreeAt_sound Shard18.box20 Shard18.tree20 Shard18.ok20) rfl rfl

def box646 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 525 31) (raw 525 31) (raw 175 7))⟩
private theorem node646 : Good box646 :=
  join 4 (raw 525 31) (checkMixedTreeAt_sound Shard30.box21 Shard30.tree21 Shard30.ok21) (checkMixedTreeAt_sound Shard25.box21 Shard25.tree21 Shard25.ok21) rfl rfl

def box647 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 525 31) (raw 175 7) (raw 175 7))⟩
private theorem node647 : Good box647 :=
  join 3 (raw 525 31) node646 (checkMixedTreeAt_sound Shard10.box19 Shard10.tree19 Shard10.ok19) rfl rfl

def box648 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node648 : Good box648 :=
  join 2 (raw 525 31) node647 (checkMixedTreeAt_sound Shard13.box18 Shard13.tree18 Shard13.ok18) rfl rfl

def box649 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 39) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node649 : Good box649 :=
  join 0 (raw 23 79) node645 node648 rfl rfl

def box650 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 23 19) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node650 : Good box650 :=
  join 0 (raw 23 39) node649 (checkMixedTreeAt_sound Shard29.box17 Shard29.tree17 Shard29.ok17) rfl rfl

def box651 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 127) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node651 : Good box651 :=
  join 0 (raw 23 19) node650 (checkMixedTreeAt_sound Shard17.box17 Shard17.tree17 Shard17.ok17) rfl rfl

def box652 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node652 : Good box652 :=
  join 0 (raw 175 127) node651 (checkMixedTreeAt_sound Shard11.box20 Shard11.tree20 Shard11.ok20) rfl rfl

def box653 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node653 : Good box653 :=
  join 1 (raw 175 63) node636 node652 rfl rfl

def box654 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node654 : Good box654 :=
  join 0 (raw 175 63) node653 (checkMixedTreeAt_sound Shard11.box21 Shard11.tree21 Shard11.ok21) rfl rfl

def box655 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node655 : Good box655 :=
  join 1 (raw 175 31) node654 (checkMixedTreeAt_sound Shard11.box22 Shard11.tree22 Shard11.ok22) rfl rfl

def box656 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 15)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node656 : Good box656 :=
  join 0 (raw 175 31) node655 (checkMixedTreeAt_sound Shard10.box20 Shard10.tree20 Shard10.ok20) rfl rfl

def box657 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node657 : Good box657 :=
  join 2 (raw 175 15) node631 node656 rfl rfl

def box658 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node658 : Good box658 :=
  join 1 (raw 175 15) node657 (checkMixedTreeAt_sound Shard16.box21 Shard16.tree21 Shard16.ok21) rfl rfl

def box659 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7))⟩
private theorem node659 : Good box659 :=
  join 0 (raw 175 15) node658 (checkMixedTreeAt_sound Shard21.box19 Shard21.tree19 Shard21.ok19) rfl rfl

def box660 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node660 : Good box660 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard08.box21 Shard08.tree21 Shard08.ok21) (checkMixedTreeAt_sound Shard25.box22 Shard25.tree22 Shard25.ok22) rfl rfl

def box661 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node661 : Good box661 :=
  join 0 (raw 175 63) node660 (checkMixedTreeAt_sound Shard09.box22 Shard09.tree22 Shard09.ok22) rfl rfl

def box662 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node662 : Good box662 :=
  join 2 (raw 175 31) (checkMixedTreeAt_sound Shard18.box21 Shard18.tree21 Shard18.ok21) node661 rfl rfl

def box663 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node663 : Good box663 :=
  join 1 (raw 175 31) node662 (checkMixedTreeAt_sound Shard24.box18 Shard24.tree18 Shard24.ok18) rfl rfl

def box664 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3))⟩
private theorem node664 : Good box664 :=
  join 0 (raw 175 31) node663 (checkMixedTreeAt_sound Shard21.box20 Shard21.tree20 Shard21.ok20) rfl rfl

def box665 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node665 : Good box665 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard06.box19 Shard06.tree19 Shard06.ok19) (checkMixedTreeAt_sound Shard05.box23 Shard05.tree23 Shard05.ok23) rfl rfl

def box666 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node666 : Good box666 :=
  join 2 (raw 175 63) (checkMixedTreeAt_sound Shard31.box18 Shard31.tree18 Shard31.ok18) node665 rfl rfl

def box667 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node667 : Good box667 :=
  join 1 (raw 175 63) node666 (checkMixedTreeAt_sound Shard30.box22 Shard30.tree22 Shard30.ok22) rfl rfl

def box668 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3))⟩
private theorem node668 : Good box668 :=
  join 0 (raw 175 63) node667 (checkMixedTreeAt_sound Shard28.box18 Shard28.tree18 Shard28.ok18) rfl rfl

def box669 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node669 : Good box669 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard17.box18 Shard17.tree18 Shard17.ok18) (checkMixedTreeAt_sound Shard03.box20 Shard03.tree20 Shard03.ok20) rfl rfl

def box670 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node670 : Good box670 :=
  join 0 (raw 175 127) node669 (checkMixedTreeAt_sound Shard26.box18 Shard26.tree18 Shard26.ok18) rfl rfl

def box671 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node671 : Good box671 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard06.box20 Shard06.tree20 Shard06.ok20) (checkMixedTreeAt_sound Shard16.box22 Shard16.tree22 Shard16.ok22) rfl rfl

def box672 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node672 : Good box672 :=
  join 1 (raw 175 63) node670 node671 rfl rfl

def box673 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node673 : Good box673 :=
  join 0 (raw 175 63) node672 (checkMixedTreeAt_sound Shard18.box22 Shard18.tree22 Shard18.ok22) rfl rfl

def box674 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node674 : Good box674 :=
  join 2 (raw 175 31) node668 node673 rfl rfl

def box675 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 23 19) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node675 : Good box675 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard21.box21 Shard21.tree21 Shard21.ok21) (checkMixedTreeAt_sound Shard03.box21 Shard03.tree21 Shard03.ok21) rfl rfl

def box676 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node676 : Good box676 :=
  join 0 (raw 23 19) node675 (checkMixedTreeAt_sound Shard20.box22 Shard20.tree22 Shard20.ok22) rfl rfl

def box677 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node677 : Good box677 :=
  join 0 (raw 175 127) node676 (checkMixedTreeAt_sound Shard04.box22 Shard04.tree22 Shard04.ok22) rfl rfl

def box678 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node678 : Good box678 :=
  join 0 (raw 175 63) node677 (checkMixedTreeAt_sound Shard10.box21 Shard10.tree21 Shard10.ok21) rfl rfl

def box679 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node679 : Good box679 :=
  join 1 (raw 175 31) node674 node678 rfl rfl

def box680 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 15) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node680 : Good box680 :=
  join 0 (raw 175 31) node679 (checkMixedTreeAt_sound Shard22.box22 Shard22.tree22 Shard22.ok22) rfl rfl

def box681 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3))⟩
private theorem node681 : Good box681 :=
  join 3 (raw 175 15) node664 node680 rfl rfl

def box682 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node682 : Good box682 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard12.box22 Shard12.tree22 Shard12.ok22) (checkMixedTreeAt_sound Shard20.box23 Shard20.tree23 Shard20.ok23) rfl rfl

def box683 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node683 : Good box683 :=
  join 0 (raw 175 63) node682 (checkMixedTreeAt_sound Shard31.box19 Shard31.tree19 Shard31.ok19) rfl rfl

def box684 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node684 : Good box684 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard03.box22 Shard03.tree22 Shard03.ok22) (checkMixedTreeAt_sound Shard26.box19 Shard26.tree19 Shard26.ok19) rfl rfl

def box685 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node685 : Good box685 :=
  join 1 (raw 175 31) node683 node684 rfl rfl

def box686 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node686 : Good box686 :=
  join 0 (raw 175 31) node685 (checkMixedTreeAt_sound Shard12.box23 Shard12.tree23 Shard12.ok23) rfl rfl

def box687 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node687 : Good box687 :=
  join 2 (raw 175 15) node681 node686 rfl rfl

def box688 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node688 : Good box688 :=
  join 1 (raw 175 15) node687 (checkMixedTreeAt_sound Shard06.box21 Shard06.tree21 Shard06.ok21) rfl rfl

def box689 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
private theorem node689 : Good box689 :=
  join 0 (raw 175 15) node688 (checkMixedTreeAt_sound Shard14.box22 Shard14.tree22 Shard14.ok22) rfl rfl

def box690 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3))⟩
theorem node690 : Good box690 :=
  join 4 (raw 175 7) node659 node689 rfl rfl

def box691 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node691 : Good box691 :=
  join 2 (raw 175 63) (checkMixedTreeAt_sound Shard32.box21 Shard32.tree21 Shard32.ok21) (checkMixedTreeAt_sound Shard32.box22 Shard32.tree22 Shard32.ok22) rfl rfl

def box692 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node692 : Good box692 :=
  join 1 (raw 175 63) node691 (checkMixedTreeAt_sound Shard29.box18 Shard29.tree18 Shard29.ok18) rfl rfl

def box693 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3))⟩
private theorem node693 : Good box693 :=
  join 0 (raw 175 63) node692 (checkMixedTreeAt_sound Shard24.box19 Shard24.tree19 Shard24.ok19) rfl rfl

def box694 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node694 : Good box694 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard31.box20 Shard31.tree20 Shard31.ok20) (checkMixedTreeAt_sound Shard12.box24 Shard12.tree24 Shard12.ok24) rfl rfl

def box695 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node695 : Good box695 :=
  join 1 (raw 175 63) node694 (checkMixedTreeAt_sound Shard30.box23 Shard30.tree23 Shard30.ok23) rfl rfl

def box696 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node696 : Good box696 :=
  join 0 (raw 175 63) node695 (checkMixedTreeAt_sound Shard19.box23 Shard19.tree23 Shard19.ok23) rfl rfl

def box697 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node697 : Good box697 :=
  join 2 (raw 175 31) node693 node696 rfl rfl

def box698 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node698 : Good box698 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard31.box21 Shard31.tree21 Shard31.ok21) (checkMixedTreeAt_sound Shard24.box20 Shard24.tree20 Shard24.ok20) rfl rfl

def box699 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node699 : Good box699 :=
  join 1 (raw 175 31) node697 node698 rfl rfl

def box700 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3))⟩
private theorem node700 : Good box700 :=
  join 0 (raw 175 31) node699 (checkMixedTreeAt_sound Shard30.box24 Shard30.tree24 Shard30.ok24) rfl rfl

def box701 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 127) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node701 : Good box701 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard04.box23 Shard04.tree23 Shard04.ok23) (checkMixedTreeAt_sound Shard15.box20 Shard15.tree20 Shard15.ok20) rfl rfl

def box702 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node702 : Good box702 :=
  join 1 (raw 175 127) node701 (checkMixedTreeAt_sound Shard28.box19 Shard28.tree19 Shard28.ok19) rfl rfl

def box703 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node703 : Good box703 :=
  join 0 (raw 23 19) node702 (checkMixedTreeAt_sound Shard07.box23 Shard07.tree23 Shard07.ok23) rfl rfl

def box704 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node704 : Good box704 :=
  join 0 (raw 175 127) node703 (checkMixedTreeAt_sound Shard23.box21 Shard23.tree21 Shard23.ok21) rfl rfl

def box705 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node705 : Good box705 :=
  join 1 (raw 175 63) node704 (checkMixedTreeAt_sound Shard03.box23 Shard03.tree23 Shard03.ok23) rfl rfl

def box706 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node706 : Good box706 :=
  join 0 (raw 175 63) node705 (checkMixedTreeAt_sound Shard27.box20 Shard27.tree20 Shard27.ok20) rfl rfl

def box707 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node707 : Good box707 :=
  join 0 (raw 175 63) (checkMixedTreeAt_sound Shard21.box22 Shard21.tree22 Shard21.ok22) (checkMixedTreeAt_sound Shard18.box23 Shard18.tree23 Shard18.ok23) rfl rfl

def box708 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node708 : Good box708 :=
  join 1 (raw 175 31) node706 node707 rfl rfl

def box709 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node709 : Good box709 :=
  join 0 (raw 175 31) node708 (checkMixedTreeAt_sound Shard13.box19 Shard13.tree19 Shard13.ok19) rfl rfl

def box710 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node710 : Good box710 :=
  join 2 (raw 175 15) node700 node709 rfl rfl

def box711 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
private theorem node711 : Good box711 :=
  join 1 (raw 175 15) node710 (checkMixedTreeAt_sound Shard02.box19 Shard02.tree19 Shard02.ok19) rfl rfl

def box712 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
theorem node712 : Good box712 :=
  join 0 (raw 175 15) node711 (checkMixedTreeAt_sound Shard11.box23 Shard11.tree23 Shard11.ok23) rfl rfl

def box713 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3))⟩
end Li5Cert
end AtomicIonization.Unconditional
