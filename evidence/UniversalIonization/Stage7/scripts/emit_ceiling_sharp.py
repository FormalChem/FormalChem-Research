"""Extract two measures. Lean checks positivity, all moments and both intervals."""
import json
from math import comb
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
SEEDS = json.loads((BASE / "probes/universal_break_1052/fine_shells.json").read_text())["seeds"]
OUT = BASE / "lean/W4Ionization/Universal/CeilingSharpData.lean"


def powers(row):
    # Remove the common factor 65. Reflection of the polar axis has no
    # effect on the energy. The coordinate in Lean is x = (1-t)/2.
    a = [0] * 65
    for k, w in row:
        for j in range(65 - k):
            a[k + j] += w * comb(64, k) * comb(64 - k, j) * (-1) ** j
    return a


def main():
    rad = SEEDS["4.63"]["radial"]["counts"]
    masses = [[sum(w for _, i, _, w in rad if i == j)] for j in range(50, 77)]
    polar = SEEDS["4.64"]["polar"]["counts"]
    # Omit the small outer layer i=110, making the z=0 deficit positive.
    polynomials = [powers([(k, w) for _, i, k, w in polar if i == j]) for j in range(40, 110)]
    data = "\n".join(f"private def polar{i} : List ℤ := {p}" for i,p in enumerate(polynomials))
    names = ", ".join(f"polar{i}" for i in range(len(polynomials)))
    OUT.write_text(f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge

namespace W4Ionization.Universal

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def sharpRadial : List (List ℤ) := {masses}

{data}

def sharpPolar : List (List ℤ) :=
  [{names}]

end W4Ionization.Universal
""")


if __name__ == "__main__":
    main()
