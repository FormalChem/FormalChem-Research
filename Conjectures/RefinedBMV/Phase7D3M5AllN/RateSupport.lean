import SpectralCore

namespace RefinedBMV.Phase7H.Newton.Code

def rateKey (r : Rate) := 1024*r.1+r.2

def axisBits : List Rate → Nat
  | [] => 0
  | r :: rs =>
    if r.2 < 1024 then (2^rateKey r) ||| axisBits rs else axisBits rs

def atStage (stride stage i : Nat) : Rate :=
  (if stage = 51 then i / stride else 0, (i/stride)*stage + 5*(i%stride))

def containsAxis (stride count x stage : Nat) (rs : List Rate) :=
  let code := axisBits rs
  (List.range count).all fun i =>
    let r := atStage stride stage i
    flag x i == 0 || (r.2 < 1024 && code.testBit (rateKey r))

def Axes.includes (a : Axes) (stage : Nat) (r : Record) :=
  containsAxis 18 108 a.x stage r.xs && containsAxis 14 140 a.y stage r.ys

def stages := [26,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,46,47,48,49,51]

def Axes.checkStages (a : Axes) (rs : List Record) :=
  stages.all fun j => a.includes j (selectRecord rs j)

end RefinedBMV.Phase7H.Newton.Code
