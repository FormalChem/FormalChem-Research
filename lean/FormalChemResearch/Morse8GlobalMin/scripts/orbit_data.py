"""Generate v4 proofs of orbit splits and nested distance enclosures.

The per-orbit JSON data under ``evidence/morse8_data/orbits/`` is archived in
git tag ``v3.0-pre-overhaul-archive`` (385 files).  ``groups()`` validates the
directory and its complete file set before reading it.
"""
from fractions import Fraction
from itertools import combinations, permutations
import json
import os
import subprocess
from pathlib import Path

from cell_data import batches, emit_matrices, header
from projection_data import code_of, initial
from v4_common import FULL, PREFIX, UNIT, evidence_dir, gen_file, module_source, rat, repo_root

ORBITS_REL = "studies/morse8-global-optimality/evidence/morse8_data/orbits"
ORBITS_DIR = Path(os.environ.get("MORSE8_ORBITS_DIR", repo_root() / ORBITS_REL))
ORBITS_ARCHIVE_TAG = "v3.0-pre-overhaul-archive"
ORBITS_EXPECTED_FILE_COUNT = 385
ORBITS_SENTINEL = "8_390.json"
ORBITS_RESTORE_CMD = (
    f"git checkout {ORBITS_ARCHIVE_TAG} -- {ORBITS_REL} && "
    f"git restore --staged {ORBITS_REL}"
)


def _orbits_error(reason):
    return FileNotFoundError(
        f"{reason}\nThe orbit data directory {ORBITS_DIR} is archived in git tag "
        f"{ORBITS_ARCHIVE_TAG} ({ORBITS_EXPECTED_FILE_COUNT} files). Restore it with:\n"
        f"  {ORBITS_RESTORE_CMD}\n"
        f"or check out {ORBITS_ARCHIVE_TAG} into a temporary worktree."
    )


def require_orbits():
    if not ORBITS_DIR.is_dir():
        raise _orbits_error(f"orbit data directory missing: {ORBITS_DIR}")
    sentinel = ORBITS_DIR / ORBITS_SENTINEL
    if not sentinel.is_file():
        raise _orbits_error(f"orbit data sentinel missing: {sentinel}")
    actual = sorted(p.relative_to(ORBITS_DIR).as_posix() for p in ORBITS_DIR.rglob("*") if p.is_file())
    if len(actual) != ORBITS_EXPECTED_FILE_COUNT:
        raise _orbits_error(f"orbit data incomplete: found {len(actual)} files, expected {ORBITS_EXPECTED_FILE_COUNT}")
    try:
        listing = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", ORBITS_ARCHIVE_TAG, "--", ORBITS_REL],
            cwd=repo_root(), text=True, stderr=subprocess.DEVNULL)
    except (OSError, subprocess.CalledProcessError):
        return
    expected = sorted(Path(line).relative_to(ORBITS_REL).as_posix()
                      for line in listing.splitlines() if line.strip())
    if expected:
        missing = sorted(set(expected) - set(actual))
        extra = sorted(set(actual) - set(expected))
        if missing or extra:
            raise _orbits_error(f"orbit data does not match tag {ORBITS_ARCHIVE_TAG}: "
                                f"{len(missing)} missing, {len(extra)} unexpected")


def groups(n, *, load_rows=True):
    require_orbits()
    path = evidence_dir() / "orbit_coefficients.json"
    base = [group for group in json.loads(path.read_text()) if group["n"] == n]
    files = sorted(ORBITS_DIR.glob(f"{n}_*.json"))
    if not files:
        raise _orbits_error(f"no orbit JSON files for n={n} under {ORBITS_DIR}")
    for f in files:
        group = json.loads(f.read_text())
        if load_rows and "parts" in group:
            group["rows"] = []
            for i in range(group["parts"]):
                chunk = f.with_suffix("") / f"{i}.json"
                group["rows"].extend(json.loads(chunk.read_text()))
        base.append(group)
    return base


def excluded_octets():
    return [g for g in groups(8, load_rows=False) if g["mask"] != 390]


def automorphisms(n, m):
    pairs = list(combinations(range(n), 2))
    edges = [k for k in range(len(pairs)) if m >> k & 1]
    for p in permutations(range(n)):
        def image(k):
            i, j = pairs[k]
            return pairs.index(tuple(sorted((p[i], p[j]))))
        if all((m >> image(k)) & 1 for k in edges):
            yield (tuple(image(k) for k in range(len(pairs))),
                   sum(v << (3 * i) for i, v in enumerate(p)),
                   sum(i << (3 * v) for i, v in enumerate(p)))


def box_source(name, n, box):
    values = ",".join(f"⟨{a},{b}⟩" for a, b in box)
    return (f"def {name}List : List Fixed := [{values}]\n"
            f"def {name} (e : EdgePair {n}) := {name}List[edgeIndex e]?.getD (fixed 0)\n")


def source(group, subtrees=None):
    n, m, rows = group["n"], group["mask"], group["rows"]
    stem = f"orbit{n}_{m}"
    case = f"SevenCase {m}" if n == 7 else f"Physical {m}"
    candidate = (n, m) == (8, 390)
    region = "(reference centreLarger) limitsLarger.distance"
    predicate = f"Outside {m} {region}" if candidate else case
    stable = f"outside_stable {m} {region}" if candidate else f"stable{n} {m}"
    root = f"(quadBox7 {m} {m.bit_count()})" if n == 7 else f"(quadBox8 {m})"
    retained = group.get("retained", False)
    bproof = "physical_box7_all h (by decide +kernel)" if n == 7 else "physical_box8 h"
    if retained:
        root = f"(retainedBox8 {m})"
        bproof = "retained_box8 prior h"
    batch_size = group.get("batch_size", 3)
    by_suffix = {r["suffix"]: r for r in rows}
    limit = group.get("subtree_limit")
    sizes = {}

    def size(t, tag):
        if isinstance(t, (str, dict)):
            return 1
        sizes[tag] = size(t[2], tag + "L") + size(t[3], tag + "R")
        return sizes[tag]

    if limit:
        size(group["tree"], "")
    modules = {r["suffix"]: PREFIX + name for name, batch in batches(rows, batch_size) for r in batch}
    imports = [FULL + "OrbitRoot"]
    if group.get("compact"):
        imports.append(FULL + "OrbitReuse")
    if candidate:
        imports += [PREFIX + "ParametersLarger", FULL + "LocalizedBox"]
    base_imports = list(dict.fromkeys(imports))
    if not limit:
        imports += header(rows, batch_size)
    pre = """namespace Morse8
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

"""
    perms = list(automorphisms(n, m))
    pairs = list(combinations(range(n), 2))
    defs = []

    images = []

    def transports(box, dest):
        if not images:
            images.extend([[0] * len(pairs) for _ in pairs])
            for k, (p, _, _) in enumerate(perms):
                bit = 1 << k
                for i, j in enumerate(p):
                    images[i][j] |= bit
        candidates = (1 << len(perms)) - 1
        for i, (lo, hi) in enumerate(dest):
            allowed = 0
            for j, (a, b) in enumerate(box):
                if lo <= a and b <= hi:
                    allowed |= images[i][j]
            candidates &= allowed
        return candidates

    def witness(candidates):
        if not candidates:
            raise ValueError("no automorphism transports the cell into its certificate")
        return perms[(candidates & -candidates).bit_length() - 1][1:]

    def move(cut, box, e, lower, v, orbit=None):
        if orbit is None:
            moves = {}
            for p, a, b in perms:
                if p[e] not in moves and all(box[i] == box[j] for i, j in enumerate(p)):
                    moves[p[e]] = (a, b)
            orbit = list(moves)
        elif orbit == [e]:
            moves = {e: perms[0][1:]}
        else:
            stable_box = transports(box, box)
            moves = {i: witness(stable_box & images[e][i]) for i in orbit}
        table = ",".join(f"({pairs[i]},{moves[i][0]},{moves[i][1]})" for i in orbit)
        value = rat(Fraction(v, UNIT) ** 2)
        defs.append(f"def {cut} : OrbitCut {n} := ⟨{pairs[e]},{str(lower).lower()},{value},[{table}]⟩\n")
        left = list(box)
        for i in orbit:
            lo, hi = left[i]
            left[i] = (lo, v) if lower else (v, hi)
        return left

    def terminal(row):
        code = code_of(row)
        return (f"qp{code}Box", f"(qp{code}.refutes{n} pm{code}_ok qp{code}_covered qp{code}_valid)")

    def branch(t, tag, box):
        if candidate and isinstance(t, dict):
            p = t["localized"]
            a = sum(v << (3 * i) for i, v in enumerate(p))
            z = sum(i << (3 * v) for i, v in enumerate(p))
            name = stem + "_" + tag
            defs.append(box_source(name + "Box", n, box))
            defs.append(f"""theorem {name}_local : Refutes ({predicate}) {name}Box :=
  fun _ h hb => h.2 (localizedBox_sound (a := {a}) (z := {z}) (by decide +kernel) hb)
""")
            return name + "Box", name + "_local"
        if isinstance(t, str):
            row = by_suffix[t]
            imports.append(modules[t])
            dest = list(map(tuple, row.setdefault("bounds", box)))
            bn, bp = terminal(row)
            if group.get("compact") and dest != box:
                a, b = witness(transports(box, dest))
                name = stem + "_" + tag
                defs.append(box_source(name + "Box", n, box))
                defs.append(f"""theorem {name}_reuse : Refutes ({case}) {name}Box :=
  refutes_move {a} {b} (dest := {bn}) (by decide +kernel) {bp}
""")
                bn, bp = name + "Box", name + "_reuse"
            return bn, f"(Refutes.outside {bp})" if candidate else bp
        first = len(defs)
        begin = len(imports)
        orbit, v, l, r = t
        lower = v > 0
        v = abs(v) * (UNIT // 1000)
        e = orbit[0]
        name = stem + ("_" + tag if tag else "")
        left = move(name, box, e, lower, v, orbit)
        right = list(box)
        right[e] = (v, box[e][1]) if lower else (box[e][0], v)
        ln, lp = branch(l, tag + "L", left)
        rn, rp = branch(r, tag + "R", right)
        bn = name + "Box" if tag else root
        if tag:
            defs.append(box_source(bn, n, box))
        defs.append(f"""theorem {name}_excluded : Refutes ({predicate}) {bn} :=
  {name}.split (l := {ln}) (r := {rn}) ({stable}) (by decide +kernel)
    {lp} {rp}
""")
        cut = (tag and sizes[tag] <= limit < sizes[tag[:-1]]) if limit else (len(tag) == group.get("split_depth", 3))
        if subtrees is not None and cut:
            subtree_imports = list(dict.fromkeys(base_imports + imports[begin:]))
            subtrees[f"Orbit{n}_{m}_{tag}"] = module_source(
                subtree_imports, pre + "\n".join(defs[first:]))
            del defs[first:]
            del imports[begin:]
        return bn, name + "_excluded"

    box = initial(n, m, retained)
    if "tree" in group:
        cell, proof = branch(group["tree"], "", box)
        if cell != root:
            bproof = f"InCell.weaken ({bproof}) (c := {cell}) (by decide +kernel)"
        theorem = f"septet_{m}" if n == 7 else f"graph_{m}"
        if retained:
            theorem += "_from_floor (prior : SevenFloor)"
        shape = "Septet" if n == 7 else "Shape"
        conclusion = f"Localized X {region}" if candidate else "False"
        body = (f"Classical.byContradiction fun hn => {proof} X ⟨h,hn⟩ ({bproof})"
                if candidate else f"{proof} X h ({bproof})")
        defs.append(f"theorem {theorem} (X : {shape}) (h : {case} X) : {conclusion} :=\n  {body}\n")
    else:
        prev, old = root, f"({bproof})"
        for i, row in enumerate(rows):
            name = f"{stem}_step{i}"
            rn, rp = terminal(row)
            (e, lower, v), = [(j, k == 0, b[k]) for j, b in enumerate(row["bounds"]) for k in (0, 1)
                              if (b[k] > box[j][k] if k == 0 else b[k] < box[j][k])]
            box = move(name, box, e, lower, v)
            bn = name + "Box" if i + 1 < len(rows) else "candidateCell"
            defs.append(box_source(bn, n, box))
            proof = name + "_inside" if i + 1 < len(rows) else "candidate_inside"
            defs.append(f"""theorem {proof} (X : Septet) (h : SevenCase 2380 X) : InCell X {bn} :=
  {name}.reduce (b := {prev}) (r := {rn}) (stable7 2380) (by decide +kernel)
    {rp} X h {old}
""")
            prev, old = bn, f"({proof} X h)"
    if limit:
        imports = base_imports + [mod for mod in dict.fromkeys(imports)]
    if subtrees:
        imports = base_imports + imports + list(subtrees)
    return module_source(list(dict.fromkeys(imports)), pre + "\n".join(defs))


CHUNK = 162


def emit_group(out, group):
    n, mask, rows = group["n"], group["mask"], group["rows"]
    module = f"Orbit{n}_{mask}"
    scope = f"physical_orbit_{n}_{mask}"
    result = []
    subtrees = {} if "parts" in group else None
    gen_file(out, module).write_text(source(group, subtrees))
    for name, text in (subtrees or {}).items():
        gen_file(out, name).write_text(text)
        result.append(dict(module=name, records=0, scope=scope))
    step = CHUNK if "parts" in group else len(rows)
    batch_size = group.get("batch_size", 3)
    if "parts" in group and CHUNK % batch_size:
        raise ValueError("coefficient chunk must contain whole batches")
    for i in range(0, len(rows), step):
        result.extend(emit_matrices(out, rows[i:i + step], scope, group.get("compact", False), batch_size))
    result.append(dict(module=module, records=len(rows), scope=scope))
    return result


def emit_orbits(out, n):
    return [shard for group in groups(n) for shard in emit_group(out, group)]


def emit_octet_cells(out):
    result = emit_orbits(out, 8)
    catalogue = excluded_octets()
    masks = [g["mask"] for g in catalogue]
    imports = [PREFIX + f"Orbit8_{m}" for m in masks] + [PREFIX + "Replay8752"]
    masks.append(8752)
    cases = "|".join("rfl" for _ in masks)
    retained = {g["mask"] for g in catalogue if g.get("retained")}
    proofs = "".join(f"  · exact graph_{m}_from_floor prior X h\n" if m in retained else
                     f"  · exact graph_{m} X h\n" for m in masks)
    body = f"""namespace Morse8

def eightCells : List ℕ := {masks}

theorem eightCells_excluded (prior : SevenFloor) {{m : ℕ}} {{X : Shape}} (hm : m ∈ eightCells) (h : Physical m X) : False := by
  simp only [eightCells,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with {cases}
{proofs}
end Morse8
"""
    gen_file(out, "OrbitOctets").write_text(module_source(imports, body))
    result.append(dict(module="OrbitOctets", scope="assembly", records=0))
    return result


def load_single(path):
    """Load one archived orbit JSON (or directory of parts) as a group."""
    path = Path(path)
    group = json.loads(path.read_text())
    if "parts" in group:
        group["rows"] = []
        for i in range(group["parts"]):
            group["rows"].extend(json.loads((path.with_suffix("") / f"{i}.json").read_text()))
    return group
