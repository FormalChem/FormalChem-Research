module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureTree.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion
namespace Li5Cert
private theorem node176 : Good box176 :=
  join 0 (raw 175 511) node152 node175 rfl rfl

def box177 : PureBox := ⟨(vec (raw 23 159) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node177 : Good box177 :=
  join 1 (raw 525 511) (checkMixedTreeAt_sound Shard08.box6 Shard08.tree6 Shard08.ok6) (checkMixedTreeAt_sound Shard05.box5 Shard05.tree5 Shard05.ok5) rfl rfl

def box178 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node178 : Good box178 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard28.box5 Shard28.tree5 Shard28.ok5) node177 rfl rfl

def box179 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 255)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node179 : Good box179 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard15.box6 Shard15.tree6 Shard15.ok6) (checkMixedTreeAt_sound Shard03.box4 Shard03.tree4 Shard03.ok4) rfl rfl

def box180 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node180 : Good box180 :=
  join 4 (raw 525 255) node178 node179 rfl rfl

def box181 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node181 : Good box181 :=
  join 3 (raw 525 255) node180 (checkMixedTreeAt_sound Shard13.box4 Shard13.tree4 Shard13.ok4) rfl rfl

def box182 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node182 : Good box182 :=
  join 2 (raw 525 255) node181 (checkMixedTreeAt_sound Shard18.box8 Shard18.tree8 Shard18.ok8) rfl rfl

def box183 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 525 511) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node183 : Good box183 :=
  join 0 (raw 69 159) (checkMixedTreeAt_sound Shard21.box4 Shard21.tree4 Shard21.ok4) (checkMixedTreeAt_sound Shard26.box7 Shard26.tree7 Shard26.ok7) rfl rfl

def box184 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 525 255) (raw 525 255))⟩
private theorem node184 : Good box184 :=
  join 1 (raw 525 511) node183 (checkMixedTreeAt_sound Shard32.box7 Shard32.tree7 Shard32.ok7) rfl rfl

def box185 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node185 : Good box185 :=
  join 4 (raw 525 255) node184 (checkMixedTreeAt_sound Shard09.box6 Shard09.tree6 Shard09.ok6) rfl rfl

def box186 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node186 : Good box186 :=
  join 3 (raw 525 255) node185 (checkMixedTreeAt_sound Shard06.box6 Shard06.tree6 Shard06.ok6) rfl rfl

def box187 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node187 : Good box187 :=
  join 2 (raw 525 255) node186 (checkMixedTreeAt_sound Shard18.box9 Shard18.tree9 Shard18.ok9) rfl rfl

def box188 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node188 : Good box188 :=
  join 0 (raw 23 79) node182 node187 rfl rfl

def box189 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node189 : Good box189 :=
  join 0 (raw 23 39) node188 (checkMixedTreeAt_sound Shard24.box8 Shard24.tree8 Shard24.ok8) rfl rfl

def box190 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node190 : Good box190 :=
  join 1 (raw 175 255) node176 node189 rfl rfl

def box191 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node191 : Good box191 :=
  join 2 (raw 175 127) node144 node190 rfl rfl

def box192 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 525 255) (raw 525 255) (raw 175 63))⟩
private theorem node192 : Good box192 :=
  join 4 (raw 525 255) (checkMixedTreeAt_sound Shard10.box5 Shard10.tree5 Shard10.ok5) (checkMixedTreeAt_sound Shard30.box3 Shard30.tree3 Shard30.ok3) rfl rfl

def box193 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 525 255) (raw 175 63) (raw 175 63))⟩
private theorem node193 : Good box193 :=
  join 3 (raw 525 255) node192 (checkMixedTreeAt_sound Shard04.box5 Shard04.tree5 Shard04.ok5) rfl rfl

def box194 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node194 : Good box194 :=
  join 2 (raw 525 255) node193 (checkMixedTreeAt_sound Shard01.box3 Shard01.tree3 Shard01.ok3) rfl rfl

def box195 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node195 : Good box195 :=
  join 0 (raw 23 79) node194 (checkMixedTreeAt_sound Shard22.box11 Shard22.tree11 Shard22.ok11) rfl rfl

def box196 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node196 : Good box196 :=
  join 0 (raw 23 39) node195 (checkMixedTreeAt_sound Shard12.box3 Shard12.tree3 Shard12.ok3) rfl rfl

def box197 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 127)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node197 : Good box197 :=
  join 1 (raw 2 0) node196 (checkMixedTreeAt_sound Shard25.box5 Shard25.tree5 Shard25.ok5) rfl rfl

def box198 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node198 : Good box198 :=
  join 1 (raw 175 127) node191 node197 rfl rfl

def box199 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node199 : Good box199 :=
  join 0 (raw 23 19) node198 (checkMixedTreeAt_sound Shard09.box7 Shard09.tree7 Shard09.ok7) rfl rfl

def box200 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63))⟩
private theorem node200 : Good box200 :=
  join 0 (raw 175 127) node199 (checkMixedTreeAt_sound Shard30.box4 Shard30.tree4 Shard30.ok4) rfl rfl

def box201 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node201 : Good box201 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard03.box5 Shard03.tree5 Shard03.ok5) (checkMixedTreeAt_sound Shard03.box6 Shard03.tree6 Shard03.ok6) rfl rfl

def box202 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node202 : Good box202 :=
  join 0 (raw 175 511) node201 (checkMixedTreeAt_sound Shard27.box5 Shard27.tree5 Shard27.ok5) rfl rfl

def box203 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31))⟩
private theorem node203 : Good box203 :=
  join 3 (raw 175 255) (checkMixedTreeAt_sound Shard23.box5 Shard23.tree5 Shard23.ok5) node202 rfl rfl

def box204 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 525 127))⟩
private theorem node204 : Good box204 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard25.box6 Shard25.tree6 Shard25.ok6) (checkMixedTreeAt_sound Shard10.box6 Shard10.tree6 Shard10.ok6) rfl rfl

def box205 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node205 : Good box205 :=
  join 4 (raw 525 127) node204 (checkMixedTreeAt_sound Shard29.box5 Shard29.tree5 Shard29.ok5) rfl rfl

def box206 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node206 : Good box206 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box6 Shard23.tree6 Shard23.ok6) node205 rfl rfl

def box207 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node207 : Good box207 :=
  join 0 (raw 175 511) node206 (checkMixedTreeAt_sound Shard16.box5 Shard16.tree5 Shard16.ok5) rfl rfl

def box208 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node208 : Good box208 :=
  join 2 (raw 175 255) node203 node207 rfl rfl

def box209 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 525 127))⟩
private theorem node209 : Good box209 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard22.box12 Shard22.tree12 Shard22.ok12) (checkMixedTreeAt_sound Shard19.box9 Shard19.tree9 Shard19.ok9) rfl rfl

def box210 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node210 : Good box210 :=
  join 4 (raw 525 127) node209 (checkMixedTreeAt_sound Shard32.box8 Shard32.tree8 Shard32.ok8) rfl rfl

def box211 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node211 : Good box211 :=
  join 0 (raw 23 79) node210 (checkMixedTreeAt_sound Shard16.box6 Shard16.tree6 Shard16.ok6) rfl rfl

def box212 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node212 : Good box212 :=
  join 0 (raw 23 39) node211 (checkMixedTreeAt_sound Shard23.box7 Shard23.tree7 Shard23.ok7) rfl rfl

def box213 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 31))⟩
private theorem node213 : Good box213 :=
  join 1 (raw 175 255) node208 node212 rfl rfl

def box214 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node214 : Good box214 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard10.box7 Shard10.tree7 Shard10.ok7) (checkMixedTreeAt_sound Shard13.box5 Shard13.tree5 Shard13.ok5) rfl rfl

def box215 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node215 : Good box215 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard07.box7 Shard07.tree7 Shard07.ok7) node214 rfl rfl

def box216 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node216 : Good box216 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard12.box4 Shard12.tree4 Shard12.ok4) (checkMixedTreeAt_sound Shard05.box6 Shard05.tree6 Shard05.ok6) rfl rfl

def box217 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31))⟩
private theorem node217 : Good box217 :=
  join 0 (raw 175 511) node215 node216 rfl rfl

def box218 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node218 : Good box218 :=
  join 3 (raw 525 255) (checkMixedTreeAt_sound Shard06.box7 Shard06.tree7 Shard06.ok7) (checkMixedTreeAt_sound Shard31.box3 Shard31.tree3 Shard31.ok3) rfl rfl

def box219 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node219 : Good box219 :=
  join 0 (raw 175 1023) node218 (checkMixedTreeAt_sound Shard08.box8 Shard08.tree8 Shard08.ok8) rfl rfl

def box220 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node220 : Good box220 :=
  join 4 (raw 525 127) node219 (checkMixedTreeAt_sound Shard03.box7 Shard03.tree7 Shard03.ok7) rfl rfl

def box221 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node221 : Good box221 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard08.box7 Shard08.tree7 Shard08.ok7) node220 rfl rfl

def box222 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 511) (raw 525 255) (raw 525 127))⟩
private theorem node222 : Good box222 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard10.box8 Shard10.tree8 Shard10.ok8) (checkMixedTreeAt_sound Shard09.box8 Shard09.tree8 Shard09.ok8) rfl rfl

def box223 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 511) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node223 : Good box223 :=
  join 0 (raw 525 1023) (checkMixedTreeAt_sound Shard21.box5 Shard21.tree5 Shard21.ok5) (checkMixedTreeAt_sound Shard08.box9 Shard08.tree9 Shard08.ok9) rfl rfl

def box224 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node224 : Good box224 :=
  join 2 (raw 525 511) node222 node223 rfl rfl

def box225 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node225 : Good box225 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard32.box9 Shard32.tree9 Shard32.ok9) (checkMixedTreeAt_sound Shard25.box7 Shard25.tree7 Shard25.ok7) rfl rfl

def box226 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node226 : Good box226 :=
  join 3 (raw 525 255) node224 node225 rfl rfl

def box227 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node227 : Good box227 :=
  join 4 (raw 525 127) node226 (checkMixedTreeAt_sound Shard12.box5 Shard12.tree5 Shard12.ok5) rfl rfl

def box228 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node228 : Good box228 :=
  join 0 (raw 175 511) node221 node227 rfl rfl

def box229 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node229 : Good box229 :=
  join 2 (raw 175 255) node217 node228 rfl rfl

def box230 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node230 : Good box230 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard28.box6 Shard28.tree6 Shard28.ok6) (checkMixedTreeAt_sound Shard02.box1 Shard02.tree1 Shard02.ok1) rfl rfl

def box231 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node231 : Good box231 :=
  join 3 (raw 525 255) node230 (checkMixedTreeAt_sound Shard27.box6 Shard27.tree6 Shard27.ok6) rfl rfl

def box232 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node232 : Good box232 :=
  join 4 (raw 525 127) node231 (checkMixedTreeAt_sound Shard28.box7 Shard28.tree7 Shard28.ok7) rfl rfl

def box233 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node233 : Good box233 :=
  join 2 (raw 525 511) (checkMixedTreeAt_sound Shard08.box10 Shard08.tree10 Shard08.ok10) (checkMixedTreeAt_sound Shard16.box7 Shard16.tree7 Shard16.ok7) rfl rfl

def box234 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 525 255) (raw 525 127))⟩
private theorem node234 : Good box234 :=
  join 1 (raw 525 511) node233 (checkMixedTreeAt_sound Shard31.box4 Shard31.tree4 Shard31.ok4) rfl rfl

def box235 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 525 511) (raw 175 63) (raw 525 127))⟩
private theorem node235 : Good box235 :=
  join 4 (raw 875 255) (checkMixedTreeAt_sound Shard03.box8 Shard03.tree8 Shard03.ok8) (checkMixedTreeAt_sound Shard21.box6 Shard21.tree6 Shard21.ok6) rfl rfl

def box236 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 525 511) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node236 : Good box236 :=
  join 2 (raw 525 511) node235 (checkMixedTreeAt_sound Shard09.box9 Shard09.tree9 Shard09.ok9) rfl rfl

def box237 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node237 : Good box237 :=
  join 1 (raw 525 511) node236 (checkMixedTreeAt_sound Shard15.box7 Shard15.tree7 Shard15.ok7) rfl rfl

def box238 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 525 127))⟩
private theorem node238 : Good box238 :=
  join 3 (raw 525 255) node234 node237 rfl rfl

def box239 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node239 : Good box239 :=
  join 4 (raw 525 127) node238 (checkMixedTreeAt_sound Shard29.box6 Shard29.tree6 Shard29.ok6) rfl rfl

def box240 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node240 : Good box240 :=
  join 0 (raw 23 79) node232 node239 rfl rfl

def box241 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node241 : Good box241 :=
  join 0 (raw 23 39) node240 (checkMixedTreeAt_sound Shard13.box6 Shard13.tree6 Shard13.ok6) rfl rfl

def box242 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node242 : Good box242 :=
  join 1 (raw 175 255) node229 node241 rfl rfl

def box243 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 31))⟩
private theorem node243 : Good box243 :=
  join 3 (raw 175 127) node213 node242 rfl rfl

def box244 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node244 : Good box244 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard14.box10 Shard14.tree10 Shard14.ok10) (checkMixedTreeAt_sound Shard01.box5 Shard01.tree5 Shard01.ok5) rfl rfl

def box245 : PureBox := ⟨(vec (raw 175 1023) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node245 : Good box245 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard01.box6 Shard01.tree6 Shard01.ok6) (checkMixedTreeAt_sound Shard15.box8 Shard15.tree8 Shard15.ok8) rfl rfl

def box246 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node246 : Good box246 :=
  join 0 (raw 175 1023) node244 node245 rfl rfl

def box247 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node247 : Good box247 :=
  join 4 (raw 525 127) node246 (checkMixedTreeAt_sound Shard20.box7 Shard20.tree7 Shard20.ok7) rfl rfl

def box248 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node248 : Good box248 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard01.box4 Shard01.tree4 Shard01.ok4) node247 rfl rfl

def box249 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 127))⟩
private theorem node249 : Good box249 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard14.box11 Shard14.tree11 Shard14.ok11) (checkMixedTreeAt_sound Shard07.box8 Shard07.tree8 Shard07.ok8) rfl rfl

def box250 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 525 255) (raw 525 127))⟩
private theorem node250 : Good box250 :=
  join 0 (raw 525 1023) node249 (checkMixedTreeAt_sound Shard12.box6 Shard12.tree6 Shard12.ok6) rfl rfl

def box251 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node251 : Good box251 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard28.box8 Shard28.tree8 Shard28.ok8) (checkMixedTreeAt_sound Shard29.box7 Shard29.tree7 Shard29.ok7) rfl rfl

def box252 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node252 : Good box252 :=
  join 0 (raw 525 1023) node251 (checkMixedTreeAt_sound Shard18.box10 Shard18.tree10 Shard18.ok10) rfl rfl

def box253 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node253 : Good box253 :=
  join 3 (raw 525 255) node250 node252 rfl rfl

def box254 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node254 : Good box254 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard10.box9 Shard10.tree9 Shard10.ok9) (checkMixedTreeAt_sound Shard23.box8 Shard23.tree8 Shard23.ok8) rfl rfl

def box255 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 525 255) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node255 : Good box255 :=
  join 0 (raw 525 1023) node254 (checkMixedTreeAt_sound Shard20.box8 Shard20.tree8 Shard20.ok8) rfl rfl

def box256 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node256 : Good box256 :=
  join 2 (raw 525 255) node253 node255 rfl rfl

def box257 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node257 : Good box257 :=
  join 4 (raw 525 127) node256 (checkMixedTreeAt_sound Shard12.box7 Shard12.tree7 Shard12.ok7) rfl rfl

def box258 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node258 : Good box258 :=
  join 0 (raw 175 511) node248 node257 rfl rfl

def box259 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 255) (raw 175 63) (raw 525 127))⟩
private theorem node259 : Good box259 :=
  join 3 (raw 525 255) (checkMixedTreeAt_sound Shard03.box9 Shard03.tree9 Shard03.ok9) (checkMixedTreeAt_sound Shard30.box5 Shard30.tree5 Shard30.ok5) rfl rfl

def box260 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node260 : Good box260 :=
  join 2 (raw 525 255) node259 (checkMixedTreeAt_sound Shard20.box9 Shard20.tree9 Shard20.ok9) rfl rfl

def box261 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node261 : Good box261 :=
  join 4 (raw 525 127) node260 (checkMixedTreeAt_sound Shard30.box6 Shard30.tree6 Shard30.ok6) rfl rfl

def box262 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node262 : Good box262 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard13.box7 Shard13.tree7 Shard13.ok7) (checkMixedTreeAt_sound Shard06.box8 Shard06.tree8 Shard06.ok8) rfl rfl

def box263 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node263 : Good box263 :=
  join 4 (raw 525 127) node262 (checkMixedTreeAt_sound Shard09.box10 Shard09.tree10 Shard09.ok10) rfl rfl

def box264 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node264 : Good box264 :=
  join 0 (raw 23 79) node261 node263 rfl rfl

def box265 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node265 : Good box265 :=
  join 0 (raw 23 39) node264 (checkMixedTreeAt_sound Shard13.box8 Shard13.tree8 Shard13.ok8) rfl rfl

def box266 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node266 : Good box266 :=
  join 1 (raw 175 255) node258 node265 rfl rfl

def box267 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node267 : Good box267 :=
  join 2 (raw 175 127) node243 node266 rfl rfl

def box268 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127))⟩
private theorem node268 : Good box268 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard05.box7 Shard05.tree7 Shard05.ok7) (checkMixedTreeAt_sound Shard20.box10 Shard20.tree10 Shard20.ok10) rfl rfl

def box269 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node269 : Good box269 :=
  join 4 (raw 525 127) node268 (checkMixedTreeAt_sound Shard09.box11 Shard09.tree11 Shard09.ok11) rfl rfl

def box270 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node270 : Good box270 :=
  join 0 (raw 23 79) node269 (checkMixedTreeAt_sound Shard31.box5 Shard31.tree5 Shard31.ok5) rfl rfl

def box271 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node271 : Good box271 :=
  join 0 (raw 23 39) node270 (checkMixedTreeAt_sound Shard07.box9 Shard07.tree9 Shard07.ok9) rfl rfl

def box272 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node272 : Good box272 :=
  join 1 (raw 2 0) node271 (checkMixedTreeAt_sound Shard28.box9 Shard28.tree9 Shard28.ok9) rfl rfl

def box273 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node273 : Good box273 :=
  join 1 (raw 175 127) node267 node272 rfl rfl

def box274 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node274 : Good box274 :=
  join 0 (raw 23 19) node273 (checkMixedTreeAt_sound Shard16.box8 Shard16.tree8 Shard16.ok8) rfl rfl

def box275 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node275 : Good box275 :=
  join 0 (raw 175 127) node274 (checkMixedTreeAt_sound Shard21.box7 Shard21.tree7 Shard21.ok7) rfl rfl

def box276 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31))⟩
private theorem node276 : Good box276 :=
  join 4 (raw 175 63) node200 node275 rfl rfl

def box277 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31))⟩
private theorem node277 : Good box277 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard25.box8 Shard25.tree8 Shard25.ok8) (checkMixedTreeAt_sound Shard15.box9 Shard15.tree9 Shard15.ok9) rfl rfl

def box278 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31))⟩
private theorem node278 : Good box278 :=
  join 0 (raw 175 511) node277 (checkMixedTreeAt_sound Shard02.box2 Shard02.tree2 Shard02.ok2) rfl rfl

def box279 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 127) (raw 525 127))⟩
private theorem node279 : Good box279 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard02.box3 Shard02.tree3 Shard02.ok3) (checkMixedTreeAt_sound Shard16.box9 Shard16.tree9 Shard16.ok9) rfl rfl

def box280 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node280 : Good box280 :=
  join 4 (raw 525 127) node279 (checkMixedTreeAt_sound Shard21.box8 Shard21.tree8 Shard21.ok8) rfl rfl

def box281 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node281 : Good box281 :=
  join 3 (raw 525 127) node280 (checkMixedTreeAt_sound Shard08.box11 Shard08.tree11 Shard08.ok11) rfl rfl

def box282 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node282 : Good box282 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box9 Shard23.tree9 Shard23.ok9) node281 rfl rfl

def box283 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node283 : Good box283 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard02.box4 Shard02.tree4 Shard02.ok4) (checkMixedTreeAt_sound Shard32.box10 Shard32.tree10 Shard32.ok10) rfl rfl

def box284 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node284 : Good box284 :=
  join 3 (raw 525 127) node283 (checkMixedTreeAt_sound Shard04.box6 Shard04.tree6 Shard04.ok6) rfl rfl

def box285 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node285 : Good box285 :=
  join 0 (raw 175 511) node282 node284 rfl rfl

def box286 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node286 : Good box286 :=
  join 2 (raw 175 255) node278 node285 rfl rfl

def box287 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 525 127) (raw 175 31))⟩
private theorem node287 : Good box287 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard02.box5 Shard02.tree5 Shard02.ok5) (checkMixedTreeAt_sound Shard07.box10 Shard07.tree10 Shard07.ok10) rfl rfl

def box288 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node288 : Good box288 :=
  join 3 (raw 525 127) node287 (checkMixedTreeAt_sound Shard12.box8 Shard12.tree8 Shard12.ok8) rfl rfl

def box289 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node289 : Good box289 :=
  join 3 (raw 525 127) (checkMixedTreeAt_sound Shard24.box9 Shard24.tree9 Shard24.ok9) (checkMixedTreeAt_sound Shard19.box10 Shard19.tree10 Shard19.ok10) rfl rfl

def box290 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node290 : Good box290 :=
  join 0 (raw 23 79) node288 node289 rfl rfl

def box291 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node291 : Good box291 :=
  join 0 (raw 23 39) node290 (checkMixedTreeAt_sound Shard22.box13 Shard22.tree13 Shard22.ok13) rfl rfl

def box292 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 31))⟩
private theorem node292 : Good box292 :=
  join 1 (raw 175 255) node286 node291 rfl rfl

def box293 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 1023) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node293 : Good box293 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard18.box11 Shard18.tree11 Shard18.ok11) (checkMixedTreeAt_sound Shard13.box9 Shard13.tree9 Shard13.ok9) rfl rfl

def box294 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node294 : Good box294 :=
  join 0 (raw 175 1023) node293 (checkMixedTreeAt_sound Shard05.box8 Shard05.tree8 Shard05.ok8) rfl rfl

def box295 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node295 : Good box295 :=
  join 4 (raw 525 127) node294 (checkMixedTreeAt_sound Shard15.box10 Shard15.tree10 Shard15.ok10) rfl rfl

def box296 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node296 : Good box296 :=
  join 3 (raw 525 127) node295 (checkMixedTreeAt_sound Shard04.box7 Shard04.tree7 Shard04.ok7) rfl rfl

def box297 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node297 : Good box297 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard23.box10 Shard23.tree10 Shard23.ok10) node296 rfl rfl

def box298 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node298 : Good box298 :=
  join 1 (raw 525 1023) (checkMixedTreeAt_sound Shard29.box8 Shard29.tree8 Shard29.ok8) (checkMixedTreeAt_sound Shard11.box6 Shard11.tree6 Shard11.ok6) rfl rfl

def box299 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 525 255) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node299 : Good box299 :=
  join 0 (raw 525 1023) node298 (checkMixedTreeAt_sound Shard15.box11 Shard15.tree11 Shard15.ok11) rfl rfl

def box300 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node300 : Good box300 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard26.box8 Shard26.tree8 Shard26.ok8) node299 rfl rfl

def box301 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node301 : Good box301 :=
  join 4 (raw 525 127) node300 (checkMixedTreeAt_sound Shard21.box9 Shard21.tree9 Shard21.ok9) rfl rfl

def box302 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node302 : Good box302 :=
  join 3 (raw 525 127) node301 (checkMixedTreeAt_sound Shard09.box12 Shard09.tree12 Shard09.ok12) rfl rfl

def box303 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node303 : Good box303 :=
  join 0 (raw 175 511) node297 node302 rfl rfl

def box304 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node304 : Good box304 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard27.box7 Shard27.tree7 Shard27.ok7) (checkMixedTreeAt_sound Shard30.box7 Shard30.tree7 Shard30.ok7) rfl rfl

def box305 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node305 : Good box305 :=
  join 4 (raw 525 127) node304 (checkMixedTreeAt_sound Shard32.box11 Shard32.tree11 Shard32.ok11) rfl rfl

def box306 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node306 : Good box306 :=
  join 3 (raw 525 127) node305 (checkMixedTreeAt_sound Shard29.box9 Shard29.tree9 Shard29.ok9) rfl rfl

def box307 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node307 : Good box307 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard12.box9 Shard12.tree9 Shard12.ok9) (checkMixedTreeAt_sound Shard20.box11 Shard20.tree11 Shard20.ok11) rfl rfl

def box308 : PureBox := ⟨(vec (raw 23 79) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node308 : Good box308 :=
  join 3 (raw 525 127) node307 (checkMixedTreeAt_sound Shard30.box8 Shard30.tree8 Shard30.ok8) rfl rfl

def box309 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node309 : Good box309 :=
  join 0 (raw 23 79) node306 node308 rfl rfl

def box310 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node310 : Good box310 :=
  join 0 (raw 23 39) node309 (checkMixedTreeAt_sound Shard31.box6 Shard31.tree6 Shard31.ok6) rfl rfl

def box311 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node311 : Good box311 :=
  join 1 (raw 175 255) node303 node310 rfl rfl

def box312 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node312 : Good box312 :=
  join 2 (raw 175 127) node292 node311 rfl rfl

def box313 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node313 : Good box313 :=
  join 2 (raw 525 255) (checkMixedTreeAt_sound Shard01.box7 Shard01.tree7 Shard01.ok7) (checkMixedTreeAt_sound Shard02.box6 Shard02.tree6 Shard02.ok6) rfl rfl

def box314 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node314 : Good box314 :=
  join 4 (raw 525 127) node313 (checkMixedTreeAt_sound Shard08.box12 Shard08.tree12 Shard08.ok12) rfl rfl

def box315 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node315 : Good box315 :=
  join 3 (raw 525 127) node314 (checkMixedTreeAt_sound Shard16.box10 Shard16.tree10 Shard16.ok10) rfl rfl

def box316 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node316 : Good box316 :=
  join 0 (raw 23 79) node315 (checkMixedTreeAt_sound Shard18.box12 Shard18.tree12 Shard18.ok12) rfl rfl

def box317 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node317 : Good box317 :=
  join 0 (raw 23 39) node316 (checkMixedTreeAt_sound Shard03.box10 Shard03.tree10 Shard03.ok10) rfl rfl

def box318 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 525 127) (raw 525 127))⟩
private theorem node318 : Good box318 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard25.box9 Shard25.tree9 Shard25.ok9) (checkMixedTreeAt_sound Shard02.box7 Shard02.tree7 Shard02.ok7) rfl rfl

def box319 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 525 127) (raw 175 31))⟩
private theorem node319 : Good box319 :=
  join 4 (raw 525 127) node318 (checkMixedTreeAt_sound Shard30.box9 Shard30.tree9 Shard30.ok9) rfl rfl

def box320 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node320 : Good box320 :=
  join 3 (raw 525 127) node319 (checkMixedTreeAt_sound Shard10.box10 Shard10.tree10 Shard10.ok10) rfl rfl

def box321 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node321 : Good box321 :=
  join 0 (raw 23 79) node320 (checkMixedTreeAt_sound Shard05.box9 Shard05.tree9 Shard05.ok9) rfl rfl

def box322 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 2 0) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node322 : Good box322 :=
  join 0 (raw 23 39) node321 (checkMixedTreeAt_sound Shard06.box9 Shard06.tree9 Shard06.ok9) rfl rfl

def box323 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node323 : Good box323 :=
  join 1 (raw 2 0) node317 node322 rfl rfl

def box324 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node324 : Good box324 :=
  join 1 (raw 175 127) node312 node323 rfl rfl

def box325 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node325 : Good box325 :=
  join 0 (raw 23 19) node324 (checkMixedTreeAt_sound Shard32.box12 Shard32.tree12 Shard32.ok12) rfl rfl

def box326 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
private theorem node326 : Good box326 :=
  join 0 (raw 175 127) node325 (checkMixedTreeAt_sound Shard12.box10 Shard12.tree10 Shard12.ok10) rfl rfl

def box327 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31))⟩
theorem node327 : Good box327 :=
  join 3 (raw 175 63) node276 node326 rfl rfl

def box328 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node328 : Good box328 :=
  join 0 (raw 175 1023) (checkMixedTreeAt_sound Shard31.box7 Shard31.tree7 Shard31.ok7) (checkMixedTreeAt_sound Shard19.box11 Shard19.tree11 Shard19.ok11) rfl rfl

def box329 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node329 : Good box329 :=
  join 4 (raw 525 127) node328 (checkMixedTreeAt_sound Shard16.box11 Shard16.tree11 Shard16.ok11) rfl rfl

def box330 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node330 : Good box330 :=
  join 3 (raw 525 127) node329 (checkMixedTreeAt_sound Shard31.box8 Shard31.tree8 Shard31.ok8) rfl rfl

def box331 : PureBox := ⟨(vec (0 : Q) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node331 : Good box331 :=
  join 2 (raw 525 127) node330 (checkMixedTreeAt_sound Shard20.box12 Shard20.tree12 Shard20.ok12) rfl rfl

def box332 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node332 : Good box332 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard01.box8 Shard01.tree8 Shard01.ok8) node331 rfl rfl

def box333 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 525 1023) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node333 : Good box333 :=
  join 2 (raw 875 255) (checkMixedTreeAt_sound Shard22.box14 Shard22.tree14 Shard22.ok14) (checkMixedTreeAt_sound Shard04.box8 Shard04.tree8 Shard04.ok8) rfl rfl

def box334 : PureBox := ⟨(vec (raw 175 511) (raw 525 1023) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node334 : Good box334 :=
  join 2 (raw 875 255) (checkMixedTreeAt_sound Shard31.box9 Shard31.tree9 Shard31.ok9) (checkMixedTreeAt_sound Shard27.box8 Shard27.tree8 Shard27.ok8) rfl rfl

def box335 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 525 1023) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node335 : Good box335 :=
  join 1 (raw 525 1023) node333 node334 rfl rfl

def box336 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node336 : Good box336 :=
  join 0 (raw 525 1023) node335 (checkMixedTreeAt_sound Shard02.box8 Shard02.tree8 Shard02.ok8) rfl rfl

def box337 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node337 : Good box337 :=
  join 4 (raw 525 127) node336 (checkMixedTreeAt_sound Shard11.box7 Shard11.tree7 Shard11.ok7) rfl rfl

def box338 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node338 : Good box338 :=
  join 3 (raw 525 127) node337 (checkMixedTreeAt_sound Shard06.box10 Shard06.tree10 Shard06.ok10) rfl rfl

def box339 : PureBox := ⟨(vec (raw 175 511) (raw 175 511) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node339 : Good box339 :=
  join 2 (raw 525 127) node338 (checkMixedTreeAt_sound Shard12.box11 Shard12.tree11 Shard12.ok11) rfl rfl

def box340 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node340 : Good box340 :=
  join 0 (raw 175 511) node332 node339 rfl rfl

def box341 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node341 : Good box341 :=
  join 4 (raw 525 127) (checkMixedTreeAt_sound Shard17.box4 Shard17.tree4 Shard17.ok4) (checkMixedTreeAt_sound Shard06.box11 Shard06.tree11 Shard06.ok11) rfl rfl

def box342 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node342 : Good box342 :=
  join 3 (raw 525 127) node341 (checkMixedTreeAt_sound Shard16.box12 Shard16.tree12 Shard16.ok12) rfl rfl

def box343 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node343 : Good box343 :=
  join 2 (raw 525 127) node342 (checkMixedTreeAt_sound Shard07.box11 Shard07.tree11 Shard07.ok11) rfl rfl

def box344 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node344 : Good box344 :=
  join 0 (raw 23 79) node343 (checkMixedTreeAt_sound Shard27.box9 Shard27.tree9 Shard27.ok9) rfl rfl

def box345 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node345 : Good box345 :=
  join 0 (raw 23 39) node344 (checkMixedTreeAt_sound Shard28.box10 Shard28.tree10 Shard28.ok10) rfl rfl

def box346 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
theorem node346 : Good box346 :=
  join 1 (raw 175 255) node340 node345 rfl rfl

def box347 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127))⟩
private theorem node347 : Good box347 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard11.box8 Shard11.tree8 Shard11.ok8) (checkMixedTreeAt_sound Shard26.box9 Shard26.tree9 Shard26.ok9) rfl rfl

def box348 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node348 : Good box348 :=
  join 4 (raw 525 127) node347 (checkMixedTreeAt_sound Shard14.box12 Shard14.tree12 Shard14.ok12) rfl rfl

def box349 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node349 : Good box349 :=
  join 3 (raw 525 127) node348 (checkMixedTreeAt_sound Shard25.box10 Shard25.tree10 Shard25.ok10) rfl rfl

def box350 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node350 : Good box350 :=
  join 2 (raw 525 127) node349 (checkMixedTreeAt_sound Shard07.box12 Shard07.tree12 Shard07.ok12) rfl rfl

def box351 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node351 : Good box351 :=
  join 0 (raw 23 79) node350 (checkMixedTreeAt_sound Shard24.box10 Shard24.tree10 Shard24.ok10) rfl rfl

def box352 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31))⟩
theorem node352 : Good box352 :=
  join 0 (raw 23 39) node351 (checkMixedTreeAt_sound Shard28.box11 Shard28.tree11 Shard28.ok11) rfl rfl

def box353 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 875 255) (raw 525 127) (raw 525 127))⟩
private theorem node353 : Good box353 :=
  join 3 (raw 875 255) (checkMixedTreeAt_sound Shard17.box5 Shard17.tree5 Shard17.ok5) (checkMixedTreeAt_sound Shard10.box11 Shard10.tree11 Shard10.ok11) rfl rfl

def box354 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 525 127))⟩
theorem node354 : Good box354 :=
  join 2 (raw 875 255) node353 (checkMixedTreeAt_sound Shard18.box13 Shard18.tree13 Shard18.ok13) rfl rfl

def box355 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 525 127))⟩
end Li5Cert
end AtomicIonization.Unconditional
