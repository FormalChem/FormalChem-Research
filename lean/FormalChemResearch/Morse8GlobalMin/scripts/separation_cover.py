"""Recreate v4 separation partitions and Gram support cover for kernel replay."""
from fractions import Fraction as F
from pathlib import Path
import sys

from v4_common import FULL, PREFIX, SCALE, gen_file, module_source, repo_root

HERE = Path(__file__).resolve().parent


def partitions():
    sys.path.insert(0, str(repo_root() / "studies/morse8-global-optimality/evidence/m8_engine/morse3d"))
    import morse3_separation as sep
    splits = {}

    def store(box, axis, cut, children):
        splits[box] = axis, (cut * SCALE) >> sep.BITS, children

    def tree(box):
        if box not in splits:
            return (1, ".done", None)
        axis, cut, (left, right) = splits[box]
        a, b = tree(left), tree(right)
        return (a[0] + b[0], f"(.cut {axis} {cut} {a[1]} {b[1]})", (axis, cut, a, b))

    lo = F(1367, 2000)
    sep.radial_comparison(lo, sep.PARAMS, on_split=store)
    yield "radial", tree(next(iter(splits))), (683500000000, 5000000000000, 0, 0, 0, 0)
    splits.clear()
    sep.triangle_cover(lo, F(3987, 5000), F(1265, 512), F(-2204290079, 100000000),
                       F(-4388240251, 250000000), sep.PARAMS, on_split=store)
    yield "tri", tree(next(iter(splits))), (683500000000, 797400000000,
                                            SCALE, 3614781455743, 0, SCALE)


def sources(kind, root, box, limit):
    chunks = []

    def visit(row, bounds):
        n, code, split = row
        if n <= limit:
            label = f"{kind}Part{len(chunks)}"
            region = "⟨" + ",".join(f"⟨{a},{b}⟩" for a, b in zip(bounds[::2], bounds[1::2])) + "⟩"
            chunks.append((n, f"""theorem {label} : Region.covered {region} {kind}Check :=
  Cut.covers {code} (by decide +kernel)
"""))
            return label
        axis, cut, a, b = split
        left, right = list(bounds), list(bounds)
        left[2 * axis + 1] = right[2 * axis] = cut
        return f"(Region.join {axis} {cut} {visit(a, left)} {visit(b, right)})"

    proof = visit(root, box)
    return chunks, f"theorem {kind}Covered : {kind}Box.covered {kind}Check :=\n  {proof}\n"


def header_for(kind):
    base = {"gram": "GramCurve", "fine": "FineCurve"}.get(kind, "SeparationChecks")
    return module_source([FULL + base], "namespace Morse8\nset_option maxHeartbeats 60000000\nset_option maxRecDepth 16384\n")


def emit_cover(out):
    out = Path(out)
    modules = []
    combined_imports = [FULL + "Strong"]
    combined_proofs = []
    for k, tree, root in (*partitions(), gram_cover(), fine_cover()):
        chunks, proof = sources(k, tree, root, 72)
        groups = [([], 0) for _ in range({"radial": 2, "tri": 12, "gram": 1, "fine": 6}[k])]
        for n, code in sorted(chunks, reverse=True):
            j = min(range(len(groups)), key=lambda i: groups[i][1])
            rows, size = groups[j]
            rows.append(code)
            groups[j] = (rows, size + n)
        for i, (rows, size) in enumerate(groups):
            name = f"Cover{k.capitalize()}{i}"
            body = "namespace Morse8\nset_option maxHeartbeats 60000000\nset_option maxRecDepth 16384\n" + "\n".join(rows) + "end Morse8\n"
            base = {"gram": "GramCurve", "fine": "FineCurve"}.get(k, "SeparationChecks")
            gen_file(out, name).write_text(module_source([FULL + base], body))
            modules.append(dict(module=name, scope=f"separation_{k}", records=size))
            combined_imports.append(name)
        combined_proofs.append(proof)
    body = """namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness

""" + "\n".join(combined_proofs) + """
theorem separation_of_seven (prior : SevenFloor) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) : Separated X :=
  separation_from_covers radialCovered triCovered prior X hf hs hu

theorem strong_separation (prior : SmallerClusters) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) : Separated X :=
  separation_of_seven prior.seven X hf hs hu

end Morse8
"""
    gen_file(out, "SeparationData").write_text(module_source(combined_imports, body))
    modules.append(dict(module="SeparationData", scope="assembly", records=0))
    return modules


def gram_cover():
    from math import exp
    lines = [(-20, -152150), (-19, -147600), (-14, -135250), (-8, -121040),
             (0, -102860), (8, -85380), (16, -68450), (24, -51990), (32, -35950)]

    def tree(lo, hi):
        a, b = lo / SCALE, hi / SCALE
        l, u = exp(3 * (1 - b)), exp(3 * (1 - a))
        v = min(x * y for x in (l - 1, u - 1) for y in (l - 1 - .3 * b * u, u - 1 - .3 * a * l)) - 1
        if all(v + min(k * a * a, k * b * b) / 40 > z / 100000 + 1e-7 for k, z in lines):
            return (1, ".done", None)
        c = (lo + hi) // 2
        if not lo < c < hi:
            raise ValueError((lo, hi))
        p, q = tree(lo, c), tree(c, hi)
        return (p[0] + q[0], f"(.cut 0 {c} {p[1]} {q[1]})", (0, c, p, q))

    box = (797400000000, 1604000000000, 0, 0, 0, 0)
    return "gram", tree(*box[:2]), box


def fine_cover():
    import re
    source = (HERE.parent / "Full/FineCurve.lean").read_text()
    sections = source.split("def sharedKnots")[1].split("def limitsList")[0]
    tables = [tuple((int(x), int(y)) for x, y in re.findall(r"\((-?\d+),(-?\d+)\)", group))
              for group in re.findall(r"\[(.*?)\]", sections, re.S)]
    common, seven, broad = tables

    def tree(lo, hi):
        from math import exp
        a, b = lo / SCALE, hi / SCALE
        l, u = exp(3 * (1 - b)), exp(3 * (1 - a))
        v = min(x * y for x in (l - 1, u - 1) for y in (l - 1 - .3 * b * u, u - 1 - .3 * a * l)) - 1
        lines = common + broad
        if lo <= 1496630000000:
            lines += seven
        if all(v + min(k * a * a, k * b * b) / 10000 > z / 100000 + 1e-7 for k, z in lines):
            return (1, ".done", None)
        c = (lo + hi) // 2
        if not lo < c < hi:
            raise ValueError((lo, hi))
        p, q = tree(lo, c), tree(c, hi)
        return (p[0] + q[0], f"(.cut 0 {c} {p[1]} {q[1]})", (0, c, p, q))

    box = (0, 1604000000000, 0, 0, 0, 0)
    return "fine", tree(*box[:2]), box
