"""Translate the existing exact helium proof data to Lean certificate declarations."""

from bisect import bisect_right
from fractions import Fraction as Q
from pathlib import Path
import json
import sys


TRACK = Path(__file__).resolve().parents[1]
PROBES = TRACK / "probes/he_li_dianion"
OUTPUT = TRACK / "lean/W4Ionization/HeliumDianion"
NAMESPACE = "W4Ionization.HeliumDianion"

sys.path.insert(0, str(PROBES))
import he4_geometry as geometry


def rational(value):
    value = Q(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator} / {value.denominator}"


def vector(values):
    return "![" + ", ".join(map(rational, values)) + "]"


def leaf_data(box, source, factors):
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    outer = source == "outer"
    subset = () if isinstance(source, str) else tuple(source)
    matrix = geometry.gram(factors)
    force = geometry.moment_tangent(mid[0])[1]
    linear = [Q(-2)] * 4
    linear[0] += geometry.RATE * force
    if outer:
        for i in range(1, 4):
            linear[i] += geometry.OUTER_C
    cubes = []
    for i, j in geometry.PAIRS:
        a, b = mid[i], mid[j]
        if i in subset and j in subset:
            c = geometry.cube_bracket(matrix[i][j])[0]
            p, q = geometry.cube_bracket(geometry.BETA + a*a + b*b)
            cubes.append((i, j, int(c * geometry.PRECISION), int(p * geometry.PRECISION)))
            dx, dy = 2*c*a/q, 2*c*b/q
        else:
            cap = hi[i] + hi[j]
            if outer and i > 0:
                dx, dy = Q(0), Q(0)
            else:
                _, dx, dy = geometry.tangent_triangle(a, b, Q(0))
            dx -= geometry.BETA / cap**2
            dy -= geometry.BETA / cap**2
        linear[i] += dx
        linear[j] += dy
    minima = []
    for i in range(4):
        quad = -sum(matrix[i][j] for j in subset) / 2 if i in subset else Q(0)
        candidates = (lo[i], hi[i], *geometry.KN[bisect_right(geometry.KN, lo[i]):
                                                bisect_right(geometry.KN, hi[i])])
        minimum = min(linear[i]*r + quad*r*r - geometry.screen(r) for r in candidates)
        scale = 10**9
        minima.append(Q((minimum.numerator*scale) // minimum.denominator, scale))
    bound = geometry.pos_support(box, matrix, subset, outer)
    assert bound - Q(4, 10**9) >= geometry.TARGET
    return ("⟨" + str(outer).lower() + ", [" + ", ".join(map(str, subset)) + "], ["
            + ", ".join(map(vector, factors)) + "], ["
            + ", ".join(map(str, cubes)) + "], " + vector(minima) + "⟩")


def leaf_trees():
    geometry_path = PROBES / "he4_geometry.json"
    data = json.loads(geometry_path.read_text())
    records = {path: (source, factors) for path, source, factors in data["records"]}
    assert len(records) == data["leaves"]
    internal = {}
    counts = {}
    for path in records:
        for i, char in enumerate(path):
            prefix = path[:i]
            axis = int(char) // 2
            assert internal.setdefault(prefix, axis) == axis
            counts[prefix] = counts.get(prefix, 0) + 1
        counts[path] = 1

    def box_term(path, box):
        if not path:
            return "He4Box.root"
        lo, hi = zip(*box)
        return f"(⟨{vector(lo)}, {vector(hi)}⟩ : He4Box)"

    def child_paths(path):
        axis = internal[path]
        return path + str(2 * axis), path + str(2 * axis + 1)

    def tree_term(path, box, indentation):
        if path in records:
            return ".leaf " + leaf_data(box, *records[path])
        lower, upper = child_paths(path)
        left_box, right_box = geometry.split(box, internal[path])
        space = "\n" + " " * indentation
        return (f".split {internal[path]}{space}({tree_term(lower, left_box, indentation+2)})"
                f"{space}({tree_term(upper, right_box, indentation+2)})")

    def emit_declaration(path, box):
        return [f"def he4Tree{path} : He4Tree :=",
                f"  {tree_term(path, box, 4)}", "",
                "set_option maxRecDepth 100000 in",
                "set_option maxHeartbeats 15000000 in",
                f"theorem he4Tree{path}_checked : checkHe4Tree {box_term(path, box)} he4Tree{path} = true := by",
                "  decide +kernel", ""]

    partitions = [[] for _ in range(4)]
    sizes = [0] * len(partitions)
    connectors = []

    def build(path, box):
        if counts[path] <= 12:
            i = min(range(len(partitions)), key=sizes.__getitem__)
            partitions[i].extend(emit_declaration(path, box))
            sizes[i] += counts[path]
            return
        lower, upper = child_paths(path)
        lo, hi = geometry.split(box, internal[path])
        build(lower, lo)
        build(upper, hi)
        parent = box_term(path, box)
        axis = internal[path]
        left = f"({parent}.child {axis} false)"
        right = f"({parent}.child {axis} true)"
        connectors.extend([
            f"private def he4Tree{path} : He4Tree := .split {axis} he4Tree{lower} he4Tree{upper}",
            "", f"private theorem he4Tree{path}_checked :",
            f"    checkHe4Tree {parent} he4Tree{path} = true := by",
            f"  have hlo : {left} = {box_term(lower, lo)} := by",
            "    apply boxes_eq",
            "    · funext i", "      fin_cases i <;> decide +kernel",
            "    · funext i", "      fin_cases i <;> decide +kernel",
            f"  have hhi : {right} = {box_term(upper, hi)} := by",
            "    apply boxes_eq",
            "    · funext i", "      fin_cases i <;> decide +kernel",
            "    · funext i", "      fin_cases i <;> decide +kernel",
            f"  change (checkHe4Tree {left} he4Tree{lower} &&",
            f"    checkHe4Tree {right} he4Tree{upper}) = true",
            "  rewrite [hlo, hhi]",
            f"  exact Bool.and_eq_true_iff.mpr ⟨he4Tree{lower}_checked, he4Tree{upper}_checked⟩", "",
        ])

    build("", ((Q(0), geometry.MAX_R),) * 4)
    for i, partition in enumerate(partitions, 1):
        header = [f"import Conjectures.UniversalIonization.Stage7.lean.{NAMESPACE}.He4Tree", "", f"namespace {NAMESPACE}", ""]
        write(f"He4TreeData{i}", header + partition + [f"end {NAMESPACE}", ""])
    imports = [f"import Conjectures.UniversalIonization.Stage7.lean.{NAMESPACE}.He4TreeData{i}" for i in range(1, 5)]
    preamble = ["", f"namespace {NAMESPACE}", "",
                "private theorem boxes_eq (a b : He4Box) (lo : a.lo = b.lo)",
                "    (hi : a.hi = b.hi) : a = b := by",
                "  cases a", "  cases b", "  rw [He4Box.mk.injEq]", "  exact ⟨lo, hi⟩", ""]
    write("He4TreeData", imports + preamble + connectors + [
        "theorem he4_geometry_ge_25 (x : He4Config) (hx : Function.Injective x) :",
        "    25 ≤ he4GeomPotential x := he4_geometry_of_check he4Tree he4Tree_checked x hx",
        "", f"end {NAMESPACE}", "",
    ])


def radial_certificates():
    data = json.loads((PROBES / "he4_radial.json").read_text())
    rows = [f"import Conjectures.UniversalIonization.Stage7.lean.{NAMESPACE}.He4Riccati", "", f"namespace {NAMESPACE}", ""]
    for name, ell, tau, cert in zip(("he4S0", "he4S1", "he4P0"), (0, 0, 1),
                                    ("-21/2", "-771/100", "-69/10"), data, strict=True):
        rows.extend(["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 20000000 in",
                     f"def {name} : RiccatiCert where", f"  ell := {ell}",
                     f"  tau := {rational(tau)}",
                     f"  cuts := [{', '.join(map(rational, cert['cuts']))}]",
                     f"  tailAlpha := {rational(cert['tail_power'])}", "  knots := ["])
        rows.extend(f"    ({rational(r)}, {rational(z)}){',' if i+1 < len(cert['knots']) else ']'}"
                    for i, (r, z) in enumerate(cert["knots"]))
        rows.extend(["", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 20000000 in",
                     f"theorem {name}_valid : RiccatiCertValid {name} :=",
                     f"  riccatiCertValid_of_check {name} (by decide +kernel)", ""])
    write("He4RiccatiData", rows + [f"end {NAMESPACE}", ""])


def write(name, lines):
    path = OUTPUT / f"{name}.lean"
    contents = "\n".join(lines)
    if not path.is_file() or path.read_text(encoding="utf-8") != contents:
        path.write_text(contents, encoding="utf-8")


if __name__ == "__main__":
    leaf_trees()
    radial_certificates()
