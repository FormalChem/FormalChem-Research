"""Extract the rho=3 chart boxes only. All pair bounds are checked by Lean."""

from fractions import Fraction
import gzip
import json
from math import isqrt
from pathlib import Path


def vector(values):
    return "![" + ",".join(values) + "]"


def rat(q):
    return f"({q.numerator}/{q.denominator})"


def chart_source(n, path):
    with gzip.open(path, "rt") as stream:
        record = json.loads(stream.readline())
    data = record["rigidity"]["krawczyk"]
    if (data["n"], data["d"], data["potential"]) != (n, 3, ["morse", "3"]):
        raise ValueError("unexpected Morse critical box")
    axes = list(data["critical_box"])
    if len(axes) != 3*n-6:
        raise ValueError("wrong chart dimension")
    coordinates = iter(tuple(map(Fraction, axis)) for axis in axes)
    box = [[next(coordinates) if a < i else (Fraction(0), Fraction(0))
            for a in range(3)] for i in range(n)]
    matrix = vector(vector(f"⟨{rat(a)},{rat(b)}⟩" for a, b in row) for row in box)

    def enclosure(i, j):
        if i >= j:
            return "exactBand 0"
        lo = hi = Fraction(0)
        for (a, b), (c, d) in zip(box[i], box[j]):
            ends = a-d, b-c
            products = [x*y for x in ends for y in ends]
            lo += min(products)
            hi += max(products)
        unit = 10**15
        left = isqrt(int(lo * unit**2))
        right = 1 + isqrt(int(hi * unit**2))
        return f"⟨{left}/{unit},{right}/{unit}⟩"

    radii = vector(vector(enclosure(i, j) for j in range(n)) for i in range(n))
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.ClusterChart
namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def chart{n} : SmallChart {n} := {matrix}

def radii{n} : Fin {n} → Fin {n} → Band := {radii}

theorem critical_floor{n} (X : Config 3 {n}) (h : chart{n}.fits X) :
    (retainedFloor {8-n}:ℝ) ≤ morseEnergy 3 3 {n} X :=
  small_chart_lower chart{n} radii{n} _ (by decide +kernel) X h

end Morse8
"""


def emit_charts(source: Path, out: Path):
    modules = []
    for n in (5, 6, 7):
        folder = (source / "results_m7_rho3/archives" if n == 7
                  else source / f"results_base/rho3/M{n}")
        name = f"Cluster{n}"
        (out / f"{name}.lean").write_text(chart_source(n, folder / "candidate.json.gz"))
        modules.append(dict(module=name, records=n*(n-1)//2, scope="small_critical_box"))
    (out / "ClusterFloors.lean").write_text("""import Cluster5
import Cluster6
import Cluster7
namespace Morse8

theorem smaller_of_localization
    (h5 : ChartLocalization chart5 (retainedFloor 3) (1993/2500) (411/256) NoWeak)
    (h6 : ChartLocalization chart6 (retainedFloor 2) (1583/2000) (859/512) NoWeak)
    (h7 : ChartLocalization chart7 (retainedFloor 1) (3533/5000) (303/128) SevenSurvivor) :
    SmallerClusters := by
  have hc := local_to_stationary critical_floor5
    (fun _ hu _ _ h => by simpa using diameter_five hu h) h5
  have m5 := five_of_candidate hc
  exact smaller_of_stationary hc
    (local_to_stationary critical_floor6
      (fun _ hu _ _ h => by simpa using diameter_six m5 hu h) h6)
    (local_to_stationary critical_floor7
      (fun _ hu _ _ h => by simpa using diameter_seven m5 hu h) h7)

end Morse8
""")
    modules.append(dict(module="ClusterFloors", records=0, scope="assembly"))
    return modules
