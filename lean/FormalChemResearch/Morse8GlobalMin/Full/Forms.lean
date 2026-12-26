module

public import FormalChemResearch.Morse8GlobalMin.Full.Hessian

@[expose] public section


namespace Morse8
open MorseSeparationAndTransition GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Line where
  a : ℚ
  b : ℚ
  da : ℚ
  db : ℚ

def lines : Orbit → Line :=
  ![⟨-577/1000,24743/1000,-1402/1000,-6287/1000⟩,
    ⟨1206/1000,-930/1000,-341/1000,-810/1000⟩,
    ⟨457/1000,-867/1000,-94/1000,-248/1000⟩,
    ⟨-849/1000,27926/1000,-1561/1000,-6864/1000⟩,
    ⟨-928/1000,28851/1000,-1607/1000,-7029/1000⟩,
    ⟨787/1000,-1439/1000,-180/1000,-483/1000⟩,
    ⟨-1150/1000,31431/1000,-1734/1000,-7486/1000⟩]

def Line.atStep (v : Line) (s : ℚ) : ℚ × ℚ := (v.a+s*v.da,v.b+s*v.db)

end Morse8
