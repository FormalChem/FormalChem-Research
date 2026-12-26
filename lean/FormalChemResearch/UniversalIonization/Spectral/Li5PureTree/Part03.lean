module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureTree.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion
namespace Li5Cert
private theorem node355 : Good box355 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard06.box12 Shard06.tree12 Shard06.ok12) node354 rfl rfl

def box356 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 875 255) (raw 525 127) (raw 175 31))⟩
private theorem node356 : Good box356 :=
  join 3 (raw 875 255) (checkMixedTreeAt_sound Shard21.box10 Shard21.tree10 Shard21.ok10) (checkMixedTreeAt_sound Shard13.box10 Shard13.tree10 Shard13.ok10) rfl rfl

def box357 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node357 : Good box357 :=
  join 2 (raw 875 255) node356 (checkMixedTreeAt_sound Shard29.box10 Shard29.tree10 Shard29.ok10) rfl rfl

def box358 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node358 : Good box358 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard18.box14 Shard18.tree14 Shard18.ok14) node357 rfl rfl

def box359 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 525 127) (raw 175 31))⟩
private theorem node359 : Good box359 :=
  join 4 (raw 525 127) node355 node358 rfl rfl

def box360 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 525 127) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node360 : Good box360 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard14.box13 Shard14.tree13 Shard14.ok13) (checkMixedTreeAt_sound Shard12.box12 Shard12.tree12 Shard12.ok12) rfl rfl

def box361 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node361 : Good box361 :=
  join 3 (raw 525 127) node359 node360 rfl rfl

def box362 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node362 : Good box362 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard20.box13 Shard20.tree13 Shard20.ok13) (checkMixedTreeAt_sound Shard09.box13 Shard09.tree13 Shard09.ok13) rfl rfl

def box363 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node363 : Good box363 :=
  join 2 (raw 525 127) node361 node362 rfl rfl

def box364 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31))⟩
private theorem node364 : Good box364 :=
  join 3 (raw 525 127) (checkMixedTreeAt_sound Shard11.box9 Shard11.tree9 Shard11.ok9) (checkMixedTreeAt_sound Shard01.box9 Shard01.tree9 Shard01.ok9) rfl rfl

def box365 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 69 159) (raw 175 63) (raw 1225 255) (raw 175 31) (raw 175 31))⟩
private theorem node365 : Good box365 :=
  join 3 (raw 1225 255) (checkMixedTreeAt_sound Shard02.box9 Shard02.tree9 Shard02.ok9) (checkMixedTreeAt_sound Shard14.box14 Shard14.tree14 Shard14.ok14) rfl rfl

def box366 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 69 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node366 : Good box366 :=
  join 2 (raw 1225 255) node365 (checkMixedTreeAt_sound Shard13.box11 Shard13.tree11 Shard13.ok11) rfl rfl

def box367 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 525 127) (raw 525 127) (raw 525 127)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node367 : Good box367 :=
  join 0 (raw 69 159) node366 (checkMixedTreeAt_sound Shard09.box14 Shard09.tree14 Shard09.ok14) rfl rfl

def box368 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node368 : Good box368 :=
  join 2 (raw 525 127) node364 node367 rfl rfl

def box369 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node369 : Good box369 :=
  join 0 (raw 23 79) node363 node368 rfl rfl

def box370 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node370 : Good box370 :=
  join 0 (raw 23 39) node369 (checkMixedTreeAt_sound Shard13.box12 Shard13.tree12 Shard13.ok12) rfl rfl

def box371 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node371 : Good box371 :=
  join 1 (raw 2 0) node352 node370 rfl rfl

def box372 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node372 : Good box372 :=
  join 1 (raw 175 127) node346 node371 rfl rfl

def box373 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node373 : Good box373 :=
  join 0 (raw 23 19) node372 (checkMixedTreeAt_sound Shard07.box13 Shard07.tree13 Shard07.ok13) rfl rfl

def box374 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node374 : Good box374 :=
  join 0 (raw 175 127) node373 (checkMixedTreeAt_sound Shard04.box9 Shard04.tree9 Shard04.ok9) rfl rfl

def box375 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node375 : Good box375 :=
  join 2 (raw 175 63) node327 node374 rfl rfl

def box376 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node376 : Good box376 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard17.box6 Shard17.tree6 Shard17.ok6) (checkMixedTreeAt_sound Shard17.box7 Shard17.tree7 Shard17.ok7) rfl rfl

def box377 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node377 : Good box377 :=
  join 1 (raw 525 127) node376 (checkMixedTreeAt_sound Shard19.box12 Shard19.tree12 Shard19.ok12) rfl rfl

def box378 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 525 127) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node378 : Good box378 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard27.box10 Shard27.tree10 Shard27.ok10) (checkMixedTreeAt_sound Shard24.box11 Shard24.tree11 Shard24.ok11) rfl rfl

def box379 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node379 : Good box379 :=
  join 1 (raw 525 127) node378 (checkMixedTreeAt_sound Shard03.box11 Shard03.tree11 Shard03.ok11) rfl rfl

def box380 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node380 : Good box380 :=
  join 0 (raw 23 79) node377 node379 rfl rfl

def box381 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node381 : Good box381 :=
  join 0 (raw 23 39) node380 (checkMixedTreeAt_sound Shard17.box8 Shard17.tree8 Shard17.ok8) rfl rfl

def box382 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node382 : Good box382 :=
  join 0 (raw 23 19) node381 (checkMixedTreeAt_sound Shard25.box11 Shard25.tree11 Shard25.ok11) rfl rfl

def box383 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node383 : Good box383 :=
  join 0 (raw 175 127) node382 (checkMixedTreeAt_sound Shard10.box12 Shard10.tree12 Shard10.ok12) rfl rfl

def box384 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node384 : Good box384 :=
  join 1 (raw 175 63) node375 node383 rfl rfl

def box385 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31))⟩
private theorem node385 : Good box385 :=
  join 0 (raw 175 63) node384 (checkMixedTreeAt_sound Shard28.box12 Shard28.tree12 Shard28.ok12) rfl rfl

def box386 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 127) (raw 175 15))⟩
private theorem node386 : Good box386 :=
  join 2 (raw 175 255) (checkMixedTreeAt_sound Shard28.box13 Shard28.tree13 Shard28.ok13) (checkMixedTreeAt_sound Shard03.box12 Shard03.tree12 Shard03.ok12) rfl rfl

def box387 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 127) (raw 175 15))⟩
private theorem node387 : Good box387 :=
  join 1 (raw 175 255) node386 (checkMixedTreeAt_sound Shard21.box11 Shard21.tree11 Shard21.ok11) rfl rfl

def box388 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node388 : Good box388 :=
  join 2 (raw 175 255) (checkMixedTreeAt_sound Shard26.box10 Shard26.tree10 Shard26.ok10) (checkMixedTreeAt_sound Shard23.box11 Shard23.tree11 Shard23.ok11) rfl rfl

def box389 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 127) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node389 : Good box389 :=
  join 1 (raw 175 255) node388 (checkMixedTreeAt_sound Shard10.box13 Shard10.tree13 Shard10.ok13) rfl rfl

def box390 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 63) (raw 175 15))⟩
private theorem node390 : Good box390 :=
  join 3 (raw 175 127) node387 node389 rfl rfl

def box391 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 127) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node391 : Good box391 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard16.box13 Shard16.tree13 Shard16.ok13) (checkMixedTreeAt_sound Shard32.box13 Shard32.tree13 Shard32.ok13) rfl rfl

def box392 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node392 : Good box392 :=
  join 2 (raw 175 127) node390 node391 rfl rfl

def box393 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node393 : Good box393 :=
  join 1 (raw 175 127) node392 (checkMixedTreeAt_sound Shard19.box13 Shard19.tree13 Shard19.ok13) rfl rfl

def box394 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node394 : Good box394 :=
  join 0 (raw 23 19) node393 (checkMixedTreeAt_sound Shard18.box15 Shard18.tree15 Shard18.ok15) rfl rfl

def box395 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15))⟩
private theorem node395 : Good box395 :=
  join 0 (raw 175 127) node394 (checkMixedTreeAt_sound Shard13.box13 Shard13.tree13 Shard13.ok13) rfl rfl

def box396 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 15))⟩
private theorem node396 : Good box396 :=
  join 0 (raw 175 511) (checkMixedTreeAt_sound Shard05.box10 Shard05.tree10 Shard05.ok10) (checkMixedTreeAt_sound Shard22.box15 Shard22.tree15 Shard22.ok15) rfl rfl

def box397 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 127) (raw 175 31) (raw 175 15))⟩
private theorem node397 : Good box397 :=
  join 2 (raw 175 255) node396 (checkMixedTreeAt_sound Shard01.box10 Shard01.tree10 Shard01.ok10) rfl rfl

def box398 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 31) (raw 175 15))⟩
private theorem node398 : Good box398 :=
  join 1 (raw 175 255) node397 (checkMixedTreeAt_sound Shard04.box10 Shard04.tree10 Shard04.ok10) rfl rfl

def box399 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node399 : Good box399 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard17.box9 Shard17.tree9 Shard17.ok9) (checkMixedTreeAt_sound Shard05.box11 Shard05.tree11 Shard05.ok11) rfl rfl

def box400 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node400 : Good box400 :=
  join 0 (raw 175 511) node399 (checkMixedTreeAt_sound Shard23.box12 Shard23.tree12 Shard23.ok12) rfl rfl

def box401 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node401 : Good box401 :=
  join 1 (raw 175 255) node400 (checkMixedTreeAt_sound Shard20.box14 Shard20.tree14 Shard20.ok14) rfl rfl

def box402 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node402 : Good box402 :=
  join 2 (raw 175 127) node398 node401 rfl rfl

def box403 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node403 : Good box403 :=
  join 1 (raw 175 127) node402 (checkMixedTreeAt_sound Shard28.box14 Shard28.tree14 Shard28.ok14) rfl rfl

def box404 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node404 : Good box404 :=
  join 0 (raw 23 19) node403 (checkMixedTreeAt_sound Shard15.box12 Shard15.tree12 Shard15.ok12) rfl rfl

def box405 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node405 : Good box405 :=
  join 0 (raw 175 127) node404 (checkMixedTreeAt_sound Shard20.box15 Shard20.tree15 Shard20.ok15) rfl rfl

def box406 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15))⟩
private theorem node406 : Good box406 :=
  join 3 (raw 175 63) node395 node405 rfl rfl

def box407 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node407 : Good box407 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard04.box11 Shard04.tree11 Shard04.ok11) (checkMixedTreeAt_sound Shard29.box11 Shard29.tree11 Shard29.ok11) rfl rfl

def box408 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node408 : Good box408 :=
  join 0 (raw 175 511) node407 (checkMixedTreeAt_sound Shard05.box12 Shard05.tree12 Shard05.ok12) rfl rfl

def box409 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node409 : Good box409 :=
  join 0 (raw 23 79) (checkMixedTreeAt_sound Shard30.box10 Shard30.tree10 Shard30.ok10) (checkMixedTreeAt_sound Shard23.box13 Shard23.tree13 Shard23.ok13) rfl rfl

def box410 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node410 : Good box410 :=
  join 0 (raw 23 39) node409 (checkMixedTreeAt_sound Shard14.box15 Shard14.tree15 Shard14.ok15) rfl rfl

def box411 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node411 : Good box411 :=
  join 1 (raw 175 255) node408 node410 rfl rfl

def box412 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node412 : Good box412 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard11.box10 Shard11.tree10 Shard11.ok10) (checkMixedTreeAt_sound Shard04.box12 Shard04.tree12 Shard04.ok12) rfl rfl

def box413 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node413 : Good box413 :=
  join 4 (raw 525 63) node412 (checkMixedTreeAt_sound Shard02.box10 Shard02.tree10 Shard02.ok10) rfl rfl

def box414 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node414 : Good box414 :=
  join 0 (raw 23 79) node413 (checkMixedTreeAt_sound Shard32.box14 Shard32.tree14 Shard32.ok14) rfl rfl

def box415 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node415 : Good box415 :=
  join 0 (raw 23 39) node414 (checkMixedTreeAt_sound Shard08.box13 Shard08.tree13 Shard08.ok13) rfl rfl

def box416 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node416 : Good box416 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard07.box14 Shard07.tree14 Shard07.ok14) node415 rfl rfl

def box417 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node417 : Good box417 :=
  join 1 (raw 175 127) node411 node416 rfl rfl

def box418 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node418 : Good box418 :=
  join 0 (raw 23 19) node417 (checkMixedTreeAt_sound Shard30.box11 Shard30.tree11 Shard30.ok11) rfl rfl

def box419 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node419 : Good box419 :=
  join 0 (raw 175 127) node418 (checkMixedTreeAt_sound Shard16.box14 Shard16.tree14 Shard16.ok14) rfl rfl

def box420 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node420 : Good box420 :=
  join 2 (raw 175 63) node406 node419 rfl rfl

def box421 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node421 : Good box421 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard17.box10 Shard17.tree10 Shard17.ok10) (checkMixedTreeAt_sound Shard05.box13 Shard05.tree13 Shard05.ok13) rfl rfl

def box422 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 525 63))⟩
private theorem node422 : Good box422 :=
  join 1 (raw 525 127) node421 (checkMixedTreeAt_sound Shard21.box12 Shard21.tree12 Shard21.ok12) rfl rfl

def box423 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node423 : Good box423 :=
  join 4 (raw 525 63) node422 (checkMixedTreeAt_sound Shard14.box16 Shard14.tree16 Shard14.ok16) rfl rfl

def box424 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node424 : Good box424 :=
  join 0 (raw 23 79) node423 (checkMixedTreeAt_sound Shard13.box14 Shard13.tree14 Shard13.ok14) rfl rfl

def box425 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node425 : Good box425 :=
  join 0 (raw 23 39) node424 (checkMixedTreeAt_sound Shard23.box14 Shard23.tree14 Shard23.ok14) rfl rfl

def box426 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node426 : Good box426 :=
  join 0 (raw 23 19) node425 (checkMixedTreeAt_sound Shard32.box15 Shard32.tree15 Shard32.ok15) rfl rfl

def box427 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node427 : Good box427 :=
  join 0 (raw 175 127) node426 (checkMixedTreeAt_sound Shard12.box13 Shard12.tree13 Shard12.ok13) rfl rfl

def box428 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node428 : Good box428 :=
  join 1 (raw 175 63) node420 node427 rfl rfl

def box429 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node429 : Good box429 :=
  join 0 (raw 175 63) node428 (checkMixedTreeAt_sound Shard09.box15 Shard09.tree15 Shard09.ok15) rfl rfl

def box430 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15))⟩
private theorem node430 : Good box430 :=
  join 4 (raw 175 31) node385 node429 rfl rfl

def box431 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 127) (raw 175 15) (raw 175 15))⟩
private theorem node431 : Good box431 :=
  join 1 (raw 175 255) (checkMixedTreeAt_sound Shard26.box11 Shard26.tree11 Shard26.ok11) (checkMixedTreeAt_sound Shard03.box13 Shard03.tree13 Shard03.ok13) rfl rfl

def box432 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node432 : Good box432 :=
  join 2 (raw 175 127) node431 (checkMixedTreeAt_sound Shard15.box13 Shard15.tree13 Shard15.ok13) rfl rfl

def box433 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node433 : Good box433 :=
  join 1 (raw 175 127) node432 (checkMixedTreeAt_sound Shard02.box11 Shard02.tree11 Shard02.ok11) rfl rfl

def box434 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node434 : Good box434 :=
  join 0 (raw 23 19) node433 (checkMixedTreeAt_sound Shard07.box15 Shard07.tree15 Shard07.ok15) rfl rfl

def box435 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15))⟩
private theorem node435 : Good box435 :=
  join 0 (raw 175 127) node434 (checkMixedTreeAt_sound Shard04.box13 Shard04.tree13 Shard04.ok13) rfl rfl

def box436 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node436 : Good box436 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard31.box10 Shard31.tree10 Shard31.ok10) (checkMixedTreeAt_sound Shard21.box13 Shard21.tree13 Shard21.ok13) rfl rfl

def box437 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node437 : Good box437 :=
  join 0 (raw 175 511) node436 (checkMixedTreeAt_sound Shard19.box14 Shard19.tree14 Shard19.ok14) rfl rfl

def box438 : PureBox := ⟨(vec (0 : Q) (raw 175 255) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node438 : Good box438 :=
  join 0 (raw 23 39) (checkMixedTreeAt_sound Shard28.box15 Shard28.tree15 Shard28.ok15) (checkMixedTreeAt_sound Shard07.box16 Shard07.tree16 Shard07.ok16) rfl rfl

def box439 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node439 : Good box439 :=
  join 1 (raw 175 255) node437 node438 rfl rfl

def box440 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node440 : Good box440 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard04.box14 Shard04.tree14 Shard04.ok14) (checkMixedTreeAt_sound Shard31.box11 Shard31.tree11 Shard31.ok11) rfl rfl

def box441 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 175 15))⟩
private theorem node441 : Good box441 :=
  join 4 (raw 525 63) node440 (checkMixedTreeAt_sound Shard26.box12 Shard26.tree12 Shard26.ok12) rfl rfl

def box442 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node442 : Good box442 :=
  join 3 (raw 525 63) node441 (checkMixedTreeAt_sound Shard11.box11 Shard11.tree11 Shard11.ok11) rfl rfl

def box443 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node443 : Good box443 :=
  join 0 (raw 23 79) node442 (checkMixedTreeAt_sound Shard31.box12 Shard31.tree12 Shard31.ok12) rfl rfl

def box444 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node444 : Good box444 :=
  join 0 (raw 23 39) node443 (checkMixedTreeAt_sound Shard02.box12 Shard02.tree12 Shard02.ok12) rfl rfl

def box445 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node445 : Good box445 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard15.box14 Shard15.tree14 Shard15.ok14) node444 rfl rfl

def box446 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node446 : Good box446 :=
  join 1 (raw 175 127) node439 node445 rfl rfl

def box447 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node447 : Good box447 :=
  join 0 (raw 23 19) node446 (checkMixedTreeAt_sound Shard19.box15 Shard19.tree15 Shard19.ok15) rfl rfl

def box448 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node448 : Good box448 :=
  join 0 (raw 175 127) node447 (checkMixedTreeAt_sound Shard03.box14 Shard03.tree14 Shard03.ok14) rfl rfl

def box449 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node449 : Good box449 :=
  join 2 (raw 175 63) node435 node448 rfl rfl

def box450 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 127) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node450 : Good box450 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard04.box15 Shard04.tree15 Shard04.ok15) (checkMixedTreeAt_sound Shard09.box16 Shard09.tree16 Shard09.ok16) rfl rfl

def box451 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node451 : Good box451 :=
  join 2 (raw 525 127) (checkMixedTreeAt_sound Shard30.box12 Shard30.tree12 Shard30.ok12) node450 rfl rfl

def box452 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 525 63) (raw 525 63))⟩
private theorem node452 : Good box452 :=
  join 1 (raw 525 127) node451 (checkMixedTreeAt_sound Shard25.box12 Shard25.tree12 Shard25.ok12) rfl rfl

def box453 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 525 63) (raw 175 15))⟩
private theorem node453 : Good box453 :=
  join 4 (raw 525 63) node452 (checkMixedTreeAt_sound Shard23.box15 Shard23.tree15 Shard23.ok15) rfl rfl

def box454 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node454 : Good box454 :=
  join 3 (raw 525 63) node453 (checkMixedTreeAt_sound Shard11.box12 Shard11.tree12 Shard11.ok12) rfl rfl

def box455 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node455 : Good box455 :=
  join 0 (raw 23 79) node454 (checkMixedTreeAt_sound Shard13.box15 Shard13.tree15 Shard13.ok15) rfl rfl

def box456 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node456 : Good box456 :=
  join 0 (raw 23 39) node455 (checkMixedTreeAt_sound Shard04.box16 Shard04.tree16 Shard04.ok16) rfl rfl

def box457 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node457 : Good box457 :=
  join 0 (raw 23 19) node456 (checkMixedTreeAt_sound Shard10.box14 Shard10.tree14 Shard10.ok14) rfl rfl

def box458 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 63) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node458 : Good box458 :=
  join 0 (raw 175 127) node457 (checkMixedTreeAt_sound Shard28.box16 Shard28.tree16 Shard28.ok16) rfl rfl

def box459 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node459 : Good box459 :=
  join 1 (raw 175 63) node449 node458 rfl rfl

def box460 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (raw 175 31) (raw 175 31)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
private theorem node460 : Good box460 :=
  join 0 (raw 175 63) node459 (checkMixedTreeAt_sound Shard18.box16 Shard18.tree16 Shard18.ok16) rfl rfl

def box461 : PureBox := ⟨(vec (0 : Q) (0 : Q) (0 : Q) (0 : Q) (0 : Q)), (vec (raw 175 31) (raw 175 31) (raw 175 31) (raw 175 15) (raw 175 15))⟩
theorem node461 : Good box461 :=
  join 3 (raw 175 31) node430 node460 rfl rfl

def box462 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 511) (raw 175 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node462 : Good box462 :=
  join 1 (raw 175 511) (checkMixedTreeAt_sound Shard12.box14 Shard12.tree14 Shard12.ok14) (checkMixedTreeAt_sound Shard11.box13 Shard11.tree13 Shard11.ok13) rfl rfl

def box463 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 255) (raw 175 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node463 : Good box463 :=
  join 0 (raw 175 511) node462 (checkMixedTreeAt_sound Shard14.box17 Shard14.tree17 Shard14.ok17) rfl rfl

def box464 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node464 : Good box464 :=
  join 1 (raw 175 255) node463 (checkMixedTreeAt_sound Shard15.box15 Shard15.tree15 Shard15.ok15) rfl rfl

def box465 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node465 : Good box465 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard27.box11 Shard27.tree11 Shard27.ok11) (checkMixedTreeAt_sound Shard05.box14 Shard05.tree14 Shard05.ok14) rfl rfl

def box466 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node466 : Good box466 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard29.box13 Shard29.tree13 Shard29.ok13) (checkMixedTreeAt_sound Shard24.box12 Shard24.tree12 Shard24.ok12) rfl rfl

def box467 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node467 : Good box467 :=
  join 3 (raw 875 127) node466 (checkMixedTreeAt_sound Shard09.box17 Shard09.tree17 Shard09.ok17) rfl rfl

def box468 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node468 : Good box468 :=
  join 2 (raw 875 127) node467 (checkMixedTreeAt_sound Shard11.box14 Shard11.tree14 Shard11.ok14) rfl rfl

def box469 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node469 : Good box469 :=
  join 0 (raw 23 159) node465 node468 rfl rfl

def box470 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node470 : Good box470 :=
  join 4 (raw 525 63) node469 (checkMixedTreeAt_sound Shard30.box13 Shard30.tree13 Shard30.ok13) rfl rfl

def box471 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node471 : Good box471 :=
  join 3 (raw 525 63) node470 (checkMixedTreeAt_sound Shard20.box16 Shard20.tree16 Shard20.ok16) rfl rfl

def box472 : PureBox := ⟨(vec (raw 23 159) (raw 2 0) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node472 : Good box472 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard07.box17 Shard07.tree17 Shard07.ok17) (checkMixedTreeAt_sound Shard24.box13 Shard24.tree13 Shard24.ok13) rfl rfl

def box473 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node473 : Good box473 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard15.box16 Shard15.tree16 Shard15.ok16) node472 rfl rfl

def box474 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node474 : Good box474 :=
  join 2 (raw 525 63) node471 node473 rfl rfl

def box475 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node475 : Good box475 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard06.box13 Shard06.tree13 Shard06.ok13) (checkMixedTreeAt_sound Shard21.box14 Shard21.tree14 Shard21.ok14) rfl rfl

def box476 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node476 : Good box476 :=
  join 3 (raw 875 127) node475 (checkMixedTreeAt_sound Shard32.box16 Shard32.tree16 Shard32.ok16) rfl rfl

def box477 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node477 : Good box477 :=
  join 2 (raw 875 127) node476 (checkMixedTreeAt_sound Shard22.box16 Shard22.tree16 Shard22.ok16) rfl rfl

def box478 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node478 : Good box478 :=
  join 4 (raw 525 63) node477 (checkMixedTreeAt_sound Shard17.box11 Shard17.tree11 Shard17.ok11) rfl rfl

def box479 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node479 : Good box479 :=
  join 3 (raw 525 63) node478 (checkMixedTreeAt_sound Shard06.box14 Shard06.tree14 Shard06.ok14) rfl rfl

def box480 : PureBox := ⟨(vec (raw 23 79) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node480 : Good box480 :=
  join 2 (raw 525 63) node479 (checkMixedTreeAt_sound Shard25.box13 Shard25.tree13 Shard25.ok13) rfl rfl

def box481 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node481 : Good box481 :=
  join 0 (raw 23 79) node474 node480 rfl rfl

def box482 : PureBox := ⟨(vec (0 : Q) (raw 2 0) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node482 : Good box482 :=
  join 0 (raw 23 39) node481 (checkMixedTreeAt_sound Shard02.box13 Shard02.tree13 Shard02.ok13) rfl rfl

def box483 : PureBox := ⟨(vec (0 : Q) (raw 175 127) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node483 : Good box483 :=
  join 1 (raw 2 0) (checkMixedTreeAt_sound Shard29.box12 Shard29.tree12 Shard29.ok12) node482 rfl rfl

def box484 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 19) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node484 : Good box484 :=
  join 1 (raw 175 127) node464 node483 rfl rfl

def box485 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 127) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node485 : Good box485 :=
  join 0 (raw 23 19) node484 (checkMixedTreeAt_sound Shard13.box16 Shard13.tree16 Shard13.ok16) rfl rfl

def box486 : PureBox := ⟨(vec (0 : Q) (0 : Q) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 175 63) (raw 175 63) (raw 175 15) (raw 175 15) (raw 175 15))⟩
theorem node486 : Good box486 :=
  join 0 (raw 175 127) node485 (checkMixedTreeAt_sound Shard15.box17 Shard15.tree17 Shard15.ok17) rfl rfl

def box487 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node487 : Good box487 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard05.box15 Shard05.tree15 Shard05.ok15) (checkMixedTreeAt_sound Shard03.box15 Shard03.tree15 Shard03.ok15) rfl rfl

def box488 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node488 : Good box488 :=
  join 3 (raw 875 127) node487 (checkMixedTreeAt_sound Shard18.box17 Shard18.tree17 Shard18.ok17) rfl rfl

def box489 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 1925 255) (raw 1925 255))⟩
private theorem node489 : Good box489 :=
  join 1 (raw 1575 511) (checkMixedTreeAt_sound Shard15.box18 Shard15.tree18 Shard15.ok18) (checkMixedTreeAt_sound Shard12.box15 Shard12.tree15 Shard12.ok15) rfl rfl

def box490 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 1925 255) (raw 525 63))⟩
private theorem node490 : Good box490 :=
  join 4 (raw 1925 255) node489 (checkMixedTreeAt_sound Shard05.box16 Shard05.tree16 Shard05.ok16) rfl rfl

def box491 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 1925 255) (raw 525 63) (raw 525 63))⟩
private theorem node491 : Good box491 :=
  join 3 (raw 1925 255) node490 (checkMixedTreeAt_sound Shard19.box16 Shard19.tree16 Shard19.ok16) rfl rfl

def box492 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node492 : Good box492 :=
  join 2 (raw 1925 255) node491 (checkMixedTreeAt_sound Shard29.box14 Shard29.tree14 Shard29.ok14) rfl rfl

def box493 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node493 : Good box493 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard23.box16 Shard23.tree16 Shard23.ok16) node492 rfl rfl

def box494 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 875 127) (raw 875 127) (raw 875 127)), (vec (raw 23 159) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node494 : Good box494 :=
  join 1 (raw 875 255) node493 (checkMixedTreeAt_sound Shard03.box16 Shard03.tree16 Shard03.ok16) rfl rfl

def box495 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 159) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node495 : Good box495 :=
  join 2 (raw 875 127) node488 node494 rfl rfl

def box496 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node496 : Good box496 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard25.box14 Shard25.tree14 Shard25.ok14) (checkMixedTreeAt_sound Shard16.box15 Shard16.tree15 Shard16.ok15) rfl rfl

def box497 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node497 : Good box497 :=
  join 3 (raw 875 127) node496 (checkMixedTreeAt_sound Shard12.box16 Shard12.tree16 Shard12.ok16) rfl rfl

def box498 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node498 : Good box498 :=
  join 2 (raw 875 127) node497 (checkMixedTreeAt_sound Shard08.box14 Shard08.tree14 Shard08.ok14) rfl rfl

def box499 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node499 : Good box499 :=
  join 0 (raw 23 159) node495 node498 rfl rfl

def box500 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node500 : Good box500 :=
  join 1 (raw 525 127) node499 (checkMixedTreeAt_sound Shard27.box12 Shard27.tree12 Shard27.ok12) rfl rfl

def box501 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 875 127) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node501 : Good box501 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard05.box17 Shard05.tree17 Shard05.ok17) (checkMixedTreeAt_sound Shard22.box17 Shard22.tree17 Shard22.ok17) rfl rfl

def box502 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node502 : Good box502 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard01.box11 Shard01.tree11 Shard01.ok11) node501 rfl rfl

def box503 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node503 : Good box503 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard08.box15 Shard08.tree15 Shard08.ok15) node502 rfl rfl

def box504 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node504 : Good box504 :=
  join 1 (raw 525 127) node503 (checkMixedTreeAt_sound Shard01.box12 Shard01.tree12 Shard01.ok12) rfl rfl

def box505 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node505 : Good box505 :=
  join 4 (raw 525 63) node500 node504 rfl rfl

def box506 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node506 : Good box506 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard20.box17 Shard20.tree17 Shard20.ok17) (checkMixedTreeAt_sound Shard26.box13 Shard26.tree13 Shard26.ok13) rfl rfl

def box507 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node507 : Good box507 :=
  join 1 (raw 875 255) node506 (checkMixedTreeAt_sound Shard08.box16 Shard08.tree16 Shard08.ok16) rfl rfl

def box508 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node508 : Good box508 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard27.box13 Shard27.tree13 Shard27.ok13) node507 rfl rfl

def box509 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node509 : Good box509 :=
  join 0 (raw 23 159) (checkMixedTreeAt_sound Shard07.box18 Shard07.tree18 Shard07.ok18) node508 rfl rfl

def box510 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node510 : Good box510 :=
  join 1 (raw 525 127) node509 (checkMixedTreeAt_sound Shard17.box12 Shard17.tree12 Shard17.ok12) rfl rfl

def box511 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node511 : Good box511 :=
  join 3 (raw 525 63) node505 node510 rfl rfl

def box512 : PureBox := ⟨(vec (raw 23 319) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node512 : Good box512 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard30.box14 Shard30.tree14 Shard30.ok14) (checkMixedTreeAt_sound Shard30.box15 Shard30.tree15 Shard30.ok15) rfl rfl

def box513 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node513 : Good box513 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard24.box14 Shard24.tree14 Shard24.ok14) node512 rfl rfl

def box514 : PureBox := ⟨(vec (raw 23 319) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node514 : Good box514 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard30.box16 Shard30.tree16 Shard30.ok16) (checkMixedTreeAt_sound Shard22.box18 Shard22.tree18 Shard22.ok18) rfl rfl

def box515 : PureBox := ⟨(vec (raw 23 319) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node515 : Good box515 :=
  join 2 (raw 1225 127) node514 (checkMixedTreeAt_sound Shard25.box15 Shard25.tree15 Shard25.ok15) rfl rfl

def box516 : PureBox := ⟨(vec (0 : Q) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node516 : Good box516 :=
  join 0 (raw 23 319) (checkMixedTreeAt_sound Shard19.box17 Shard19.tree17 Shard19.ok17) node515 rfl rfl

def box517 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 159) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node517 : Good box517 :=
  join 1 (raw 875 255) node513 node516 rfl rfl

def box518 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 1225 127) (raw 175 15) (raw 175 15))⟩
private theorem node518 : Good box518 :=
  join 3 (raw 1225 127) (checkMixedTreeAt_sound Shard11.box15 Shard11.tree15 Shard11.ok15) (checkMixedTreeAt_sound Shard02.box14 Shard02.tree14 Shard02.ok14) rfl rfl

def box519 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 875 255) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node519 : Good box519 :=
  join 2 (raw 1225 127) node518 (checkMixedTreeAt_sound Shard06.box15 Shard06.tree15 Shard06.ok15) rfl rfl

def box520 : PureBox := ⟨(vec (raw 23 159) (raw 875 255) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node520 : Good box520 :=
  join 2 (raw 1225 127) (checkMixedTreeAt_sound Shard32.box17 Shard32.tree17 Shard32.ok17) (checkMixedTreeAt_sound Shard14.box18 Shard14.tree18 Shard14.ok18) rfl rfl

def box521 : PureBox := ⟨(vec (raw 23 159) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node521 : Good box521 :=
  join 1 (raw 875 255) node519 node520 rfl rfl

def box522 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 525 127) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node522 : Good box522 :=
  join 0 (raw 23 159) node517 node521 rfl rfl

def box523 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
private theorem node523 : Good box523 :=
  join 1 (raw 525 127) node522 (checkMixedTreeAt_sound Shard32.box18 Shard32.tree18 Shard32.ok18) rfl rfl

def box524 : PureBox := ⟨(vec (0 : Q) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 79) (raw 175 31) (raw 175 15) (raw 175 15) (raw 175 15))⟩
theorem node524 : Good box524 :=
  join 2 (raw 525 63) node511 node523 rfl rfl

def box525 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 875 127) (raw 875 127) (raw 525 63))⟩
private theorem node525 : Good box525 :=
  join 4 (raw 875 127) (checkMixedTreeAt_sound Shard25.box16 Shard25.tree16 Shard25.ok16) (checkMixedTreeAt_sound Shard06.box16 Shard06.tree16 Shard06.ok16) rfl rfl

def box526 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 875 127) (raw 525 63) (raw 525 63))⟩
private theorem node526 : Good box526 :=
  join 3 (raw 875 127) node525 (checkMixedTreeAt_sound Shard27.box14 Shard27.tree14 Shard27.ok14) rfl rfl

def box527 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node527 : Good box527 :=
  join 2 (raw 875 127) node526 (checkMixedTreeAt_sound Shard01.box13 Shard01.tree13 Shard01.ok13) rfl rfl

def box528 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 525 63) (raw 525 63))⟩
private theorem node528 : Good box528 :=
  join 1 (raw 525 127) node527 (checkMixedTreeAt_sound Shard06.box17 Shard06.tree17 Shard06.ok17) rfl rfl

def box529 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 525 63) (raw 175 15))⟩
private theorem node529 : Good box529 :=
  join 4 (raw 525 63) node528 (checkMixedTreeAt_sound Shard12.box17 Shard12.tree17 Shard12.ok17) rfl rfl

def box530 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 875 127) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node530 : Good box530 :=
  join 1 (raw 875 255) (checkMixedTreeAt_sound Shard09.box18 Shard09.tree18 Shard09.ok18) (checkMixedTreeAt_sound Shard23.box17 Shard23.tree17 Shard23.ok17) rfl rfl

def box531 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 525 127) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node531 : Good box531 :=
  join 2 (raw 875 127) (checkMixedTreeAt_sound Shard25.box17 Shard25.tree17 Shard25.ok17) node530 rfl rfl

def box532 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 525 63) (raw 525 63)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
private theorem node532 : Good box532 :=
  join 1 (raw 525 127) node531 (checkMixedTreeAt_sound Shard26.box14 Shard26.tree14 Shard26.ok14) rfl rfl

def box533 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 175 31) (raw 175 31) (raw 175 31)), (vec (raw 23 39) (raw 175 31) (raw 525 63) (raw 175 15) (raw 175 15))⟩
theorem node533 : Good box533 :=
  join 3 (raw 525 63) node529 node532 rfl rfl

def box534 : PureBox := ⟨(vec (raw 23 79) (raw 175 63) (raw 525 63) (raw 525 63) (raw 525 63)), (vec (raw 69 159) (raw 875 255) (raw 1225 127) (raw 1225 127) (raw 175 15))⟩
end Li5Cert
end AtomicIonization.Unconditional
