module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureTree.Part04

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion
namespace Li5Cert
private theorem node713 : Good box713 :=
  join 3 (raw 175 7) node690 node712 rfl rfl

def box714 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 127) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node714 : Good box714 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard04.box24 Shard04.tree24 Shard04.ok24) (checkMixedTreeAt_sound Shard28.box20 Shard28.tree20 Shard28.ok20) rfl rfl

def box715 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node715 : Good box715 :=
  join 1 (raw 175 127) node714 (checkMixedTreeAt_sound Shard13.box20 Shard13.tree20 Shard13.ok20) rfl rfl

def box716 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node716 : Good box716 :=
  join 0 (raw 23 19) node715 (checkMixedTreeAt_sound Shard04.box25 Shard04.tree25 Shard04.ok25) rfl rfl

def box717 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node717 : Good box717 :=
  join 0 (raw 175 127) node716 (checkMixedTreeAt_sound Shard10.box22 Shard10.tree22 Shard10.ok22) rfl rfl

def box718 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node718 : Good box718 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard20.box24 Shard20.tree24 Shard20.ok24) (checkMixedTreeAt_sound Shard10.box23 Shard10.tree23 Shard10.ok23) rfl rfl

def box719 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node719 : Good box719 :=
  join 1 (raw 175 63) node717 node718 rfl rfl

def box720 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node720 : Good box720 :=
  join 0 (raw 175 63) node719 (checkMixedTreeAt_sound Shard22.box23 Shard22.tree23 Shard22.ok23) rfl rfl

def box721 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 127) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node721 : Good box721 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard19.box24 Shard19.tree24 Shard19.ok24) (checkMixedTreeAt_sound Shard25.box23 Shard25.tree23 Shard25.ok23) rfl rfl

def box722 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node722 : Good box722 :=
  join 0 (raw 175 127) node721 (checkMixedTreeAt_sound Shard14.box23 Shard14.tree23 Shard14.ok23) rfl rfl

def box723 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node723 : Good box723 :=
  join 0 (raw 175 63) node722 (checkMixedTreeAt_sound Shard06.box22 Shard06.tree22 Shard06.ok22) rfl rfl

def box724 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node724 : Good box724 :=
  join 1 (raw 175 31) node720 node723 rfl rfl

def box725 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node725 : Good box725 :=
  join 0 (raw 175 31) node724 (checkMixedTreeAt_sound Shard32.box23 Shard32.tree23 Shard32.ok23) rfl rfl

def box726 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node726 : Good box726 :=
  join 1 (raw 175 15) node725 (checkMixedTreeAt_sound Shard27.box21 Shard27.tree21 Shard27.ok21) rfl rfl

def box727 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 7)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node727 : Good box727 :=
  join 0 (raw 175 15) node726 (checkMixedTreeAt_sound Shard01.box20 Shard01.tree20 Shard01.ok20) rfl rfl

def box728 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node728 : Good box728 :=
  join 2 (raw 175 7) node713 node727 rfl rfl

def box729 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node729 : Good box729 :=
  join 1 (raw 175 7) node728 (checkMixedTreeAt_sound Shard19.box25 Shard19.tree25 Shard19.ok25) rfl rfl

def box730 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3))⟩
private theorem node730 : Good box730 :=
  join 0 (raw 175 7) node729 (checkMixedTreeAt_sound Shard03.box24 Shard03.tree24 Shard03.ok24) rfl rfl

def box731 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node731 : Good box731 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard26.box20 Shard26.tree20 Shard26.ok20) (checkMixedTreeAt_sound Shard17.box19 Shard17.tree19 Shard17.ok19) rfl rfl

def box732 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node732 : Good box732 :=
  join 1 (raw 175 63) node731 (checkMixedTreeAt_sound Shard16.box23 Shard16.tree23 Shard16.ok23) rfl rfl

def box733 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node733 : Good box733 :=
  join 0 (raw 175 63) node732 (checkMixedTreeAt_sound Shard08.box22 Shard08.tree22 Shard08.ok22) rfl rfl

def box734 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node734 : Good box734 :=
  join 1 (raw 175 31) node733 (checkMixedTreeAt_sound Shard29.box19 Shard29.tree19 Shard29.ok19) rfl rfl

def box735 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 15) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node735 : Good box735 :=
  join 0 (raw 175 31) node734 (checkMixedTreeAt_sound Shard29.box20 Shard29.tree20 Shard29.ok20) rfl rfl

def box736 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node736 : Good box736 :=
  join 2 (raw 175 15) (checkMixedTreeAt_sound Shard28.box21 Shard28.tree21 Shard28.ok21) node735 rfl rfl

def box737 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node737 : Good box737 :=
  join 1 (raw 175 15) node736 (checkMixedTreeAt_sound Shard17.box20 Shard17.tree20 Shard17.ok20) rfl rfl

def box738 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1))⟩
private theorem node738 : Good box738 :=
  join 0 (raw 175 15) node737 (checkMixedTreeAt_sound Shard26.box21 Shard26.tree21 Shard26.ok21) rfl rfl

def box739 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1))⟩
private theorem node739 : Good box739 :=
  join 1 (raw 175 31) (checkMixedTreeAt_sound Shard31.box22 Shard31.tree22 Shard31.ok22) (checkMixedTreeAt_sound Shard01.box21 Shard01.tree21 Shard01.ok21) rfl rfl

def box740 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1))⟩
private theorem node740 : Good box740 :=
  join 0 (raw 175 31) node739 (checkMixedTreeAt_sound Shard26.box22 Shard26.tree22 Shard26.ok22) rfl rfl

def box741 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node741 : Good box741 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard28.box22 Shard28.tree22 Shard28.ok22) (checkMixedTreeAt_sound Shard17.box21 Shard17.tree21 Shard17.ok21) rfl rfl

def box742 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node742 : Good box742 :=
  join 0 (raw 175 127) node741 (checkMixedTreeAt_sound Shard16.box24 Shard16.tree24 Shard16.ok24) rfl rfl

def box743 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node743 : Good box743 :=
  join 1 (raw 175 63) node742 (checkMixedTreeAt_sound Shard13.box21 Shard13.tree21 Shard13.ok21) rfl rfl

def box744 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node744 : Good box744 :=
  join 0 (raw 175 63) node743 (checkMixedTreeAt_sound Shard27.box22 Shard27.tree22 Shard27.ok22) rfl rfl

def box745 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node745 : Good box745 :=
  join 1 (raw 175 31) node744 (checkMixedTreeAt_sound Shard09.box23 Shard09.tree23 Shard09.ok23) rfl rfl

def box746 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node746 : Good box746 :=
  join 0 (raw 175 31) node745 (checkMixedTreeAt_sound Shard01.box22 Shard01.tree22 Shard01.ok22) rfl rfl

def box747 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node747 : Good box747 :=
  join 2 (raw 175 15) node740 node746 rfl rfl

def box748 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node748 : Good box748 :=
  join 1 (raw 175 15) node747 (checkMixedTreeAt_sound Shard24.box21 Shard24.tree21 Shard24.ok21) rfl rfl

def box749 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 7) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node749 : Good box749 :=
  join 0 (raw 175 15) node748 (checkMixedTreeAt_sound Shard22.box24 Shard22.tree24 Shard22.ok24) rfl rfl

def box750 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1))⟩
private theorem node750 : Good box750 :=
  join 3 (raw 175 7) node738 node749 rfl rfl

def box751 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node751 : Good box751 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard23.box23 Shard23.tree23 Shard23.ok23) (checkMixedTreeAt_sound Shard07.box24 Shard07.tree24 Shard07.ok24) rfl rfl

def box752 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node752 : Good box752 :=
  join 1 (raw 175 127) (checkMixedTreeAt_sound Shard23.box22 Shard23.tree22 Shard23.ok22) node751 rfl rfl

def box753 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node753 : Good box753 :=
  join 0 (raw 23 19) node752 (checkMixedTreeAt_sound Shard20.box25 Shard20.tree25 Shard20.ok25) rfl rfl

def box754 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node754 : Good box754 :=
  join 0 (raw 175 127) node753 (checkMixedTreeAt_sound Shard21.box23 Shard21.tree23 Shard21.ok23) rfl rfl

def box755 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 23 19) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node755 : Good box755 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard17.box22 Shard17.tree22 Shard17.ok22) (checkMixedTreeAt_sound Shard17.box23 Shard17.tree23 Shard17.ok23) rfl rfl

def box756 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 127) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node756 : Good box756 :=
  join 0 (raw 23 19) node755 (checkMixedTreeAt_sound Shard10.box24 Shard10.tree24 Shard10.ok24) rfl rfl

def box757 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node757 : Good box757 :=
  join 0 (raw 175 127) node756 (checkMixedTreeAt_sound Shard27.box23 Shard27.tree23 Shard27.ok23) rfl rfl

def box758 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node758 : Good box758 :=
  join 1 (raw 175 63) node754 node757 rfl rfl

def box759 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node759 : Good box759 :=
  join 0 (raw 175 63) node758 (checkMixedTreeAt_sound Shard02.box20 Shard02.tree20 Shard02.ok20) rfl rfl

def box760 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node760 : Good box760 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard09.box24 Shard09.tree24 Shard09.ok24) (checkMixedTreeAt_sound Shard23.box24 Shard23.tree24 Shard23.ok24) rfl rfl

def box761 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node761 : Good box761 :=
  join 0 (raw 175 63) node760 (checkMixedTreeAt_sound Shard15.box21 Shard15.tree21 Shard15.ok21) rfl rfl

def box762 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node762 : Good box762 :=
  join 1 (raw 175 31) node759 node761 rfl rfl

def box763 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node763 : Good box763 :=
  join 0 (raw 175 31) node762 (checkMixedTreeAt_sound Shard15.box22 Shard15.tree22 Shard15.ok22) rfl rfl

def box764 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node764 : Good box764 :=
  join 1 (raw 175 15) node763 (checkMixedTreeAt_sound Shard28.box23 Shard28.tree23 Shard28.ok23) rfl rfl

def box765 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 7) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node765 : Good box765 :=
  join 0 (raw 175 15) node764 (checkMixedTreeAt_sound Shard08.box23 Shard08.tree23 Shard08.ok23) rfl rfl

def box766 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node766 : Good box766 :=
  join 2 (raw 175 7) node750 node765 rfl rfl

def box767 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node767 : Good box767 :=
  join 1 (raw 175 7) node766 (checkMixedTreeAt_sound Shard25.box24 Shard25.tree24 Shard25.ok24) rfl rfl

def box768 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node768 : Good box768 :=
  join 0 (raw 175 7) node767 (checkMixedTreeAt_sound Shard10.box25 Shard10.tree25 Shard10.ok25) rfl rfl

def box769 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1))⟩
private theorem node769 : Good box769 :=
  join 4 (raw 175 3) node730 node768 rfl rfl

def box770 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node770 : Good box770 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard02.box21 Shard02.tree21 Shard02.ok21) (checkMixedTreeAt_sound Shard32.box24 Shard32.tree24 Shard32.ok24) rfl rfl

def box771 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node771 : Good box771 :=
  join 0 (raw 175 63) node770 (checkMixedTreeAt_sound Shard15.box23 Shard15.tree23 Shard15.ok23) rfl rfl

def box772 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node772 : Good box772 :=
  join 1 (raw 175 31) node771 (checkMixedTreeAt_sound Shard01.box23 Shard01.tree23 Shard01.ok23) rfl rfl

def box773 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 15) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node773 : Good box773 :=
  join 0 (raw 175 31) node772 (checkMixedTreeAt_sound Shard06.box23 Shard06.tree23 Shard06.ok23) rfl rfl

def box774 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node774 : Good box774 :=
  join 2 (raw 175 15) (checkMixedTreeAt_sound Shard30.box25 Shard30.tree25 Shard30.ok25) node773 rfl rfl

def box775 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node775 : Good box775 :=
  join 1 (raw 175 15) node774 (checkMixedTreeAt_sound Shard05.box24 Shard05.tree24 Shard05.ok24) rfl rfl

def box776 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1))⟩
private theorem node776 : Good box776 :=
  join 0 (raw 175 15) node775 (checkMixedTreeAt_sound Shard31.box23 Shard31.tree23 Shard31.ok23) rfl rfl

def box777 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 127) (raw 175 63) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node777 : Good box777 :=
  join 0 (raw 23 19) (checkMixedTreeAt_sound Shard25.box25 Shard25.tree25 Shard25.ok25) (checkMixedTreeAt_sound Shard08.box24 Shard08.tree24 Shard08.ok24) rfl rfl

def box778 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 63) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node778 : Good box778 :=
  join 0 (raw 175 127) node777 (checkMixedTreeAt_sound Shard02.box22 Shard02.tree22 Shard02.ok22) rfl rfl

def box779 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 23 19) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node779 : Good box779 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard24.box22 Shard24.tree22 Shard24.ok22) (checkMixedTreeAt_sound Shard21.box24 Shard21.tree24 Shard21.ok24) rfl rfl

def box780 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 127) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node780 : Good box780 :=
  join 0 (raw 23 19) node779 (checkMixedTreeAt_sound Shard26.box23 Shard26.tree23 Shard26.ok23) rfl rfl

def box781 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node781 : Good box781 :=
  join 0 (raw 175 127) node780 (checkMixedTreeAt_sound Shard32.box25 Shard32.tree25 Shard32.ok25) rfl rfl

def box782 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node782 : Good box782 :=
  join 1 (raw 175 63) node778 node781 rfl rfl

def box783 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node783 : Good box783 :=
  join 0 (raw 175 63) node782 (checkMixedTreeAt_sound Shard16.box25 Shard16.tree25 Shard16.ok25) rfl rfl

def box784 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node784 : Good box784 :=
  join 0 (raw 175 127) (checkMixedTreeAt_sound Shard13.box22 Shard13.tree22 Shard13.ok22) (checkMixedTreeAt_sound Shard28.box24 Shard28.tree24 Shard28.ok24) rfl rfl

def box785 : PureBox := ⟨(vec (0 : Q) (raw 175 31) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node785 : Good box785 :=
  join 0 (raw 175 63) node784 (checkMixedTreeAt_sound Shard06.box24 Shard06.tree24 Shard06.ok24) rfl rfl

def box786 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node786 : Good box786 :=
  join 1 (raw 175 31) node783 node785 rfl rfl

def box787 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node787 : Good box787 :=
  join 0 (raw 175 31) node786 (checkMixedTreeAt_sound Shard24.box23 Shard24.tree23 Shard24.ok23) rfl rfl

def box788 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node788 : Good box788 :=
  join 1 (raw 175 15) node787 (checkMixedTreeAt_sound Shard18.box24 Shard18.tree24 Shard18.ok24) rfl rfl

def box789 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 7) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node789 : Good box789 :=
  join 0 (raw 175 15) node788 (checkMixedTreeAt_sound Shard24.box24 Shard24.tree24 Shard24.ok24) rfl rfl

def box790 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node790 : Good box790 :=
  join 2 (raw 175 7) node776 node789 rfl rfl

def box791 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node791 : Good box791 :=
  join 1 (raw 175 7) node790 (checkMixedTreeAt_sound Shard28.box25 Shard28.tree25 Shard28.ok25) rfl rfl

def box792 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node792 : Good box792 :=
  join 0 (raw 175 7) node791 (checkMixedTreeAt_sound Shard18.box25 Shard18.tree25 Shard18.ok25) rfl rfl

def box793 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1))⟩
private theorem node793 : Good box793 :=
  join 3 (raw 175 3) node769 node792 rfl rfl

def box794 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 63) (raw 175 31) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node794 : Good box794 :=
  join 1 (raw 175 63) (checkMixedTreeAt_sound Shard11.box24 Shard11.tree24 Shard11.ok24) (checkMixedTreeAt_sound Shard29.box21 Shard29.tree21 Shard29.ok21) rfl rfl

def box795 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 31) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node795 : Good box795 :=
  join 0 (raw 175 63) node794 (checkMixedTreeAt_sound Shard02.box23 Shard02.tree23 Shard02.ok23) rfl rfl

def box796 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 31) (raw 175 15) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node796 : Good box796 :=
  join 1 (raw 175 31) node795 (checkMixedTreeAt_sound Shard29.box22 Shard29.tree22 Shard29.ok22) rfl rfl

def box797 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 15) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node797 : Good box797 :=
  join 0 (raw 175 31) node796 (checkMixedTreeAt_sound Shard21.box25 Shard21.tree25 Shard21.ok25) rfl rfl

def box798 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 15) (raw 175 7) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node798 : Good box798 :=
  join 1 (raw 175 15) node797 (checkMixedTreeAt_sound Shard13.box23 Shard13.tree23 Shard13.ok23) rfl rfl

def box799 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 7) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node799 : Good box799 :=
  join 0 (raw 175 15) node798 (checkMixedTreeAt_sound Shard29.box23 Shard29.tree23 Shard29.ok23) rfl rfl

def box800 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node800 : Good box800 :=
  join 1 (raw 175 7) node799 (checkMixedTreeAt_sound Shard13.box24 Shard13.tree24 Shard13.ok24) rfl rfl

def box801 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 3) (raw 175 3) (raw 175 3)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node801 : Good box801 :=
  join 0 (raw 175 7) node800 (checkMixedTreeAt_sound Shard15.box24 Shard15.tree24 Shard15.ok24) rfl rfl

def box802 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node802 : Good box802 :=
  join 2 (raw 175 3) node793 node801 rfl rfl

def box803 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node803 : Good box803 :=
  join 1 (raw 175 3) node802 (checkMixedTreeAt_sound Shard06.box25 Shard06.tree25 Shard06.ok25) rfl rfl

def box804 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1))⟩
private theorem node804 : Good box804 :=
  join 0 (raw 175 3) node803 (checkMixedTreeAt_sound Shard14.box24 Shard14.tree24 Shard14.ok24) rfl rfl

def box805 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node805 : Good box805 :=
  join 2 (raw 175 7) (checkMixedTreeAt_sound Shard14.box25 Shard14.tree25 Shard14.ok25) (checkMixedTreeAt_sound Shard29.box24 Shard29.tree24 Shard29.ok24) rfl rfl

def box806 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node806 : Good box806 :=
  join 1 (raw 175 7) node805 (checkMixedTreeAt_sound Shard23.box25 Shard23.tree25 Shard23.ok25) rfl rfl

def box807 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 0))⟩
private theorem node807 : Good box807 :=
  join 0 (raw 175 7) node806 (checkMixedTreeAt_sound Shard02.box24 Shard02.tree24 Shard02.ok24) rfl rfl

def box808 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 7) (raw 175 7) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node808 : Good box808 :=
  join 2 (raw 175 7) (checkMixedTreeAt_sound Shard02.box25 Shard02.tree25 Shard02.ok25) (checkMixedTreeAt_sound Shard09.box25 Shard09.tree25 Shard09.ok25) rfl rfl

def box809 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 7) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node809 : Good box809 :=
  join 1 (raw 175 7) node808 (checkMixedTreeAt_sound Shard11.box25 Shard11.tree25 Shard11.ok25) rfl rfl

def box810 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 3) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node810 : Good box810 :=
  join 0 (raw 175 7) node809 (checkMixedTreeAt_sound Shard27.box24 Shard27.tree24 Shard27.ok24) rfl rfl

def box811 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0))⟩
private theorem node811 : Good box811 :=
  join 3 (raw 175 3) node807 node810 rfl rfl

def box812 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node812 : Good box812 :=
  join 2 (raw 175 3) node811 (checkMixedTreeAt_sound Shard17.box24 Shard17.tree24 Shard17.ok24) rfl rfl

def box813 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node813 : Good box813 :=
  join 1 (raw 175 3) node812 (checkMixedTreeAt_sound Shard01.box24 Shard01.tree24 Shard01.ok24) rfl rfl

def box814 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 1)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node814 : Good box814 :=
  join 0 (raw 175 3) node813 (checkMixedTreeAt_sound Shard17.box25 Shard17.tree25 Shard17.ok25) rfl rfl

def box815 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0))⟩
private theorem node815 : Good box815 :=
  join 4 (raw 175 1) node804 node814 rfl rfl

def box816 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 3) (raw 175 3) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node816 : Good box816 :=
  join 2 (raw 175 3) (checkMixedTreeAt_sound Shard07.box25 Shard07.tree25 Shard07.ok25) (checkMixedTreeAt_sound Shard12.box25 Shard12.tree25 Shard12.ok25) rfl rfl

def box817 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 3) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node817 : Good box817 :=
  join 1 (raw 175 3) node816 (checkMixedTreeAt_sound Shard26.box24 Shard26.tree24 Shard26.ok24) rfl rfl

def box818 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 1) (raw 175 1)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node818 : Good box818 :=
  join 0 (raw 175 3) node817 (checkMixedTreeAt_sound Shard24.box25 Shard24.tree25 Shard24.ok25) rfl rfl

def box819 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0))⟩
private theorem node819 : Good box819 :=
  join 3 (raw 175 1) node815 node818 rfl rfl

def box820 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 1) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node820 : Good box820 :=
  join 2 (raw 175 1) node819 (checkMixedTreeAt_sound Shard03.box25 Shard03.tree25 Shard03.ok25) rfl rfl

def box821 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 1) (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node821 : Good box821 :=
  join 1 (raw 175 1) node820 (checkMixedTreeAt_sound Shard22.box25 Shard22.tree25 Shard22.ok25) rfl rfl

def box822 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0))⟩
private theorem node822 : Good box822 :=
  join 0 (raw 175 1) node821 (checkMixedTreeAt_sound Shard08.box25 Shard08.tree25 Shard08.ok25) rfl rfl

def box823 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 175 0) (raw 350 0))⟩
private theorem node823 : Good box823 :=
  join 4 (raw 175 0) node822 (checkMixedTreeAt_sound Shard27.box25 Shard27.tree25 Shard27.ok25) rfl rfl

def box824 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 175 0) (raw 350 0) (raw 350 0))⟩
private theorem node824 : Good box824 :=
  join 3 (raw 175 0) node823 (checkMixedTreeAt_sound Shard26.box25 Shard26.tree25 Shard26.ok25) rfl rfl

def box825 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 175 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node825 : Good box825 :=
  join 2 (raw 175 0) node824 (checkMixedTreeAt_sound Shard13.box25 Shard13.tree25 Shard13.ok25) rfl rfl

def box826 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node826 : Good box826 :=
  join 1 (raw 175 0) node825 (checkMixedTreeAt_sound Shard05.box25 Shard05.tree25 Shard05.ok25) rfl rfl

def box827 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0))⟩
private theorem node827 : Good box827 :=
  join 0 (raw 175 0) node826 (checkMixedTreeAt_sound Shard31.box24 Shard31.tree24 Shard31.ok24) rfl rfl

def box828 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 350 0) (raw 700 0))⟩
private theorem node828 : Good box828 :=
  join 4 (raw 350 0) node827 (checkMixedTreeAt_sound Shard31.box25 Shard31.tree25 Shard31.ok25) rfl rfl

def box829 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 350 0) (raw 700 0) (raw 700 0))⟩
private theorem node829 : Good box829 :=
  join 3 (raw 350 0) node828 (checkMixedTreeAt_sound Shard01.box25 Shard01.tree25 Shard01.ok25) rfl rfl

def box830 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 350 0) (raw 700 0) (raw 700 0) (raw 700 0))⟩
private theorem node830 : Good box830 :=
  join 2 (raw 350 0) node829 (checkMixedTreeAt_sound Shard15.box25 Shard15.tree25 Shard15.ok25) rfl rfl

def box831 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 350 0) (raw 700 0) (raw 700 0) (raw 700 0) (raw 700 0))⟩
private theorem node831 : Good box831 :=
  join 1 (raw 350 0) node830 (checkMixedTreeAt_sound Shard29.box25 Shard29.tree25 Shard29.ok25) rfl rfl

private theorem node832 : Good pureRoot :=
  join 0 (raw 350 0) node831 (checkMixedTreeAt_sound Shard20.box26 Shard20.tree26 Shard20.ok26) rfl rfl

end Li5Cert

theorem li5_pure_tree_root_ok :
    ∀ r : Fin 5 → ℝ, Monotone r → AtomicIonization.LithiumDianion.Li5Box.root.Mem r →
      AtomicIonization.LithiumDianion.AngularFibreBound r (77 / 2) := by
  intro r hm hr
  exact Li5Cert.node832 r hm (by rwa [toLi5Box_pureRoot])

end AtomicIonization.Unconditional
