module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

def li5ScreenKnots : List (ℚ × ℚ) :=
  [(0, 0), ((3/25), (-1/5)), ((27/100), (-631/1000)), ((43/100), (-1327/1000)), ((31/50), (-322/125)), ((17/20), (-1011/250)), ((28/25), (-5299/1000)), ((29/20), (-51/8)), ((37/20), (-7237/1000)), ((47/20), (-7849/1000)), (3, (-8321/1000)), (4, (-8687/1000)), ((11/2), (-4479/500)), (8, (-4473/500)), (12, (-8613/1000)), (20, (-39/5))]

def li5Beta : ℚ := 5/2
def li5Theta : ℚ := 1/2
def li5B : Fin 2 → ℚ := ![23/20, 2]
def li5D : Fin 2 → ℚ := ![22189/6250, 126409/200000]
def li5Rate : Fin 2 → ℚ := ![2407/10000, 5161/10000]

def li5ScreenValue {F : Type*} [Field F] [LinearOrder F] (f : ℚ → F) (r : F) : F :=
  if r < f 0 then f 0 else
  if r < (f (3/25)) then (f (0)) + (f (-5/3)) * (r - (f (0))) else
  if r < (f (27/100)) then (f (-1/5)) + (f (-431/150)) * (r - (f (3/25))) else
  if r < (f (43/100)) then (f (-631/1000)) + (f (-87/20)) * (r - (f (27/100))) else
  if r < (f (31/50)) then (f (-1327/1000)) + (f (-1249/190)) * (r - (f (43/100))) else
  if r < (f (17/20)) then (f (-322/125)) + (f (-734/115)) * (r - (f (31/50))) else
  if r < (f (28/25)) then (f (-1011/250)) + (f (-251/54)) * (r - (f (17/20))) else
  if r < (f (29/20)) then (f (-5299/1000)) + (f (-538/165)) * (r - (f (28/25))) else
  if r < (f (37/20)) then (f (-51/8)) + (f (-431/200)) * (r - (f (29/20))) else
  if r < (f (47/20)) then (f (-7237/1000)) + (f (-153/125)) * (r - (f (37/20))) else
  if r < (f (3)) then (f (-7849/1000)) + (f (-236/325)) * (r - (f (47/20))) else
  if r < (f (4)) then (f (-8321/1000)) + (f (-183/500)) * (r - (f (3))) else
  if r < (f (11/2)) then (f (-8687/1000)) + (f (-271/1500)) * (r - (f (4))) else
  if r < (f (8)) then (f (-4479/500)) + (f (3/625)) * (r - (f (11/2))) else
  if r < (f (12)) then (f (-4473/500)) + (f (333/4000)) * (r - (f (8))) else
  if r < (f (20)) then (f (-8613/1000)) + (f (813/8000)) * (r - (f (12))) else
  f (-39/5)

def li5ScreenRat (r : ℚ) := li5ScreenValue id r
noncomputable def li5Screen (r : ℝ) := li5ScreenValue (fun q : ℚ => (q : ℝ)) r

end AtomicIonization.LithiumDianion
