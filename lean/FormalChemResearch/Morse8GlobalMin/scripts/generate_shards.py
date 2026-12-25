"""Read a frozen M8 archive directory. Emit Lean sources and a per-file inventory.

Counts keep binary trees, nested trees, flat covers and tables separate.
Projected shards prove physical routing. Four also evaluate the root force
contribution. Independent quadratic certificates prove graph or cell bounds.
Scalar and integer stress shards discharge their analytic bounds.
Stress certificates reprove census roots independently of the archived solver.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Full"))
from v4_common import repo_root
sys.path.insert(0, str(repo_root() / "studies/morse8-global-optimality/evidence/m8_engine"))
TARGET = Fraction(-2204290079, 100000000)


def unique(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("duplicate object key")
    return d


def dual_kind(row, dual):
    if dual is None:
        return "empty"
    if dual["farkas"]:
        return "farkas"
    if "curve_coefficients" in row:
        return "curve"
    return "sdp" if any(dual["factors"]) else "linear"


def compact(row):
    if "split" in row:
        kind = "split"
    elif "sextic_domain" in row:
        kind = "sextic"
    elif "force_premise" in row:
        kind = "force_sextic" if "sparse_leaf" in row else "empty_force"
    elif "moment" in row:
        kind = "moment"
    elif "dual" in row or "proof" in row:
        kind = dual_kind(row, row.get("dual", row.get("proof")))
        if row.get("exterior"):
            kind = "exterior_" + kind
    elif "radial_membership" in row:
        kind = "radial_" + row["radial_membership"]
    else:
        keys = set(row) & {"empty", "radial_obstruction", "interval_floor", "rank_envelope",
                           "chain_budget", "exhausted_graph_cover", "force_cell",
                           "ordered_force_cell", "force_root", "rank", "bundle", "colored_cell"}
        if len(keys) != 1:
            raise ValueError(f"unrecognized terminal {list(row)}")
        kind = keys.pop()
        if kind in ("force_cell", "force_root", "ordered_force_cell"):
            proof = row[kind]
            if "dual" in proof:
                kind += "_" + dual_kind(proof, proof["dual"])
            elif "fixed_partition" in proof:
                kind += "_partition"
            elif "sextic_premise" in proof:
                kind += "_sextic"
            elif proof == {"empty": True}:
                kind += "_empty"
            else:
                raise ValueError(list(proof))
    result = {"kind": kind}
    if kind == "split":
        e, v = row["split"]
        if type(e) is not int or not 0 <= e < 28 or Fraction(v) <= 0:
            raise ValueError(row["split"])
        result.update(edge=e, cut=v, maximum=row.get("orbit_maximum", False))
    if "moment" in row and "floor" in row["moment"]:
        m = row["moment"]
        result.update(floor=m["floor"], mask=m["mask"])
        if m["floor"] is None:
            if m["box"] is not None or "dual" in m:
                raise ValueError("unexpected empty projected cell")
        elif "dual" in m and "gamma_profile" in m["dual"]:
            if m["dual"]["joint_force_errors"] is not True or len(m["box"]) != 28:
                raise ValueError("unexpected projected domain")
            result["projected"] = True
            if kind == "split":
                result["axis"] = m["box"][result["edge"]]
    return result


def read_archive(path):
    # Projected moments and nested candidate receipts can exceed 1 GiB
    # uncompressed. Decode one node at a time, retaining only the fields
    # used by the inventory and the conditional projected theorem.
    with gzip.open(path, "rt", encoding="utf-8") as f:
        if path.parent.name == "exclusion":
            header = json.loads(f.readline(), object_pairs_hook=unique)
            items = [json.loads(line, object_pairs_hook=unique) for line in f]
            if len(items) != header["archive"]["node_count"]:
                raise ValueError("exclusion count differs")
            return items, None
        prefix = f.read(8192)
        match = re.search(r'"(nodes|sublevel_partition)":\{', prefix)
        if not match or (match[1] == "nodes" and path.parent.name != "partitions"):
            return json.loads(prefix + f.read(), object_pairs_hook=unique), None
        decoder = json.JSONDecoder(object_pairs_hook=unique)
        data, pos = prefix, match.end()
        rows = {}
        while True:
            if pos + (1 << 20) > len(data):
                data = data[pos:] + f.read(4 << 20)
                pos = 0
            key, start = decoder.raw_decode(data, pos)
            if data[start] != ":" or key in rows:
                raise ValueError("invalid or repeated tree key")
            while True:
                try:
                    row, end = decoder.raw_decode(data, start+1)
                    break
                except json.JSONDecodeError:
                    more = f.read(4 << 20)
                    if not more:
                        raise
                    data += more
            rows[key] = compact(row)
            if key == "0" and "moment" in row and rows[key].get("projected"):
                rows[key]["root_box"] = row["moment"]["box"]
                if rows[key]["mask"] in (8752,8852,398,8720):
                    rows[key]["force"] = force_receipt(row["moment"]["dual"])
            del row
            if end == len(data):
                data += f.read(1)
            if data[end] == "}":
                break
            if data[end] != ",":
                raise ValueError("unexpected tree separator")
            pos = end + 1
        metadata = json.loads(prefix[:match.end()] + data[end:] + f.read(),
                              object_pairs_hook=unique)
        return metadata, rows


def inventory_file(task):
    root, name = task
    path = root / name
    group = path.parent.name if "/" in name else re.sub(r"\d+", "#", name[:-8])
    try:
        d, streamed = read_archive(path)
        counts, missing, journal, flat = Counter(), [], {}, Counter()
        projected = None

        def heap(rows, label, allow_open=False):
            todo, seen = [0], set()
            while todo:
                i = todo.pop()
                if str(i) not in rows and allow_open:
                    missing.append(i)
                    continue
                node = rows[str(i)]
                seen.add(str(i))
                counts[label, node["kind"]] += 1
                if node["kind"] == "split":
                    todo.extend((2*i+1, 2*i+2))
            if seen != rows.keys():
                raise ValueError(f"unreachable {label} nodes")

        def tree(rows, label, allow_open=False):
            for row in rows.values():
                for key in ("force_root", "force_cell", "ordered_force_cell"):
                    if "fixed_partition" in row.get(key, {}):
                        tree(row[key]["fixed_partition"], "fixed_partition")
            heap({k: compact(row) for k, row in rows.items()}, label, allow_open)

        def shell(row, i):
            if row == {"open": True} and group == "shell_prefixes":
                missing.append(i)
                return
            node = compact(row)
            counts[group, node["kind"]] += 1
            if node["kind"] == "split":
                left, right = row["children"]
                shell(left, 2*i+1)
                shell(right, 2*i+2)
            for key in ("force_root", "force_cell", "ordered_force_cell"):
                if "fixed_partition" in row.get(key, {}):
                    tree(row[key]["fixed_partition"], "fixed_partition")

        if group in ("shell_trees", "shell_prefixes"):
            shell(d, 0)
        elif group == "exclusion":
            for item in d:
                counts[group, item["node"]["kind"]] += 1
        elif group == "polished":
            tree(d, group)
        elif group == "candidate_subcells":
            tree(d["rows"], group, True)
        elif group in ("partitions", "partition_floors", "partition_prefixes"):
            if streamed is not None:
                if d.get("projected_forces"):
                    mask = int(path.name.split(".")[0])
                    for row in streamed.values():
                        if row["mask"] != mask or (row["floor"] is not None and not row.get("projected")):
                            raise ValueError("wrong projected mask or dual")
                        if row["kind"] == "split":
                            if row["maximum"] is not True or Fraction(row["floor"]) > TARGET:
                                raise ValueError("invalid projected split")
                        else:
                            row["kind"] = "projected_empty" if row["floor"] is None else "projected_moment"
                    projected = streamed
                heap(streamed, group)
            else:
                tree(d["nodes"], group, group == "partition_prefixes")
        elif name.startswith("localization_"):
            for k, row in d.get("nodes", d).items():
                node = row["node"]
                if str(node["node_id"]) != k:
                    raise ValueError("ambiguous localization node ID")
                kind = node["kind"]
                journal[k] = node.get("children", [])
                if kind == "split":
                    if len(journal[k]) != 2:
                        raise ValueError("invalid journal split")
                else:
                    receipt = row["receipt"]
                    kind = receipt["closure"]
                    proof = receipt.get("proof", {})
                    inner = proof.get("inner", proof)
                    if "sublevel_partition" in inner:
                        if streamed is None:
                            tree(inner["sublevel_partition"], "sublevel_partition")
                        else:
                            heap(streamed, "sublevel_partition")
                            streamed = None
                counts["localization", kind] += 1
            if streamed is not None:
                raise ValueError("unassigned candidate partition")
        elif group == "physical_shells":
            flat["scalar" if ".scalar." in name else "physical_rank"] = len(d)
        elif group in ("shell_rank", "subcluster_deletions", "subclusters", "weighted_fragments"):
            flat[group] = len(d)
        elif group == "root_bounds":
            flat["root_" + dual_kind(d, d["proof"])] += 1
        elif group == "subcluster_caps":
            flat["cap_proofs"] = len(d["proofs"])
            flat["cap_exclusions"] = len(d["exclusions"])
        elif group == "setup":
            flat["census"] = len(d["census"])
            flat["base_deletions"] = len(d["base_deletions"])
        elif group == "separation":
            for key in ("radial_comparison", "triangle_cover"):
                flat[key + "_reported"] = d[key]["leaves"]
        elif group == "seven_moment_fragments":
            flat["seven_fragments"] = len(d["fragments"])
            flat["seven_weights"] = len(d["weights"])
        elif isinstance(d, list):
            flat[group] = len(d)
        elif "leaves" in d:
            flat[group] = len(d["leaves"])
        elif "rows" in d:
            flat[group] = len(d["rows"])
        else:
            flat[group] = 1
        return dict(path=name, bytes=path.stat().st_size, family=group,
                    nodes=sum(counts.values()), splits=sum(n for (_, k), n in counts.items() if k == "split"),
                    kinds={f"{g}.{k}": n for (g,k),n in sorted(counts.items())},
                    flat=dict(flat), missing=sorted(missing)), journal, projected
    except Exception as exc:
        raise ValueError(f"{name}: {exc}") from exc


def inventory(root, jobs):
    paths = sorted(root.rglob("*.json.gz"), key=lambda p: (-p.stat().st_size, str(p)))
    if not paths:
        raise ValueError("empty archive directory")
    files, journal, projected, kinds, families, flat = [], {}, {}, Counter(), Counter(), Counter()
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for record, nodes, tree in pool.map(inventory_file, [(root,str(p.relative_to(root))) for p in paths]):
            files.append(record)
            if journal.keys() & nodes.keys():
                raise ValueError("duplicate localization node across archives")
            journal.update(nodes)
            if tree is not None:
                projected[record["path"]] = tree
            kinds.update(record["kinds"])
            flat.update(record["flat"])
            families[record["family"]] += 1
    todo, seen, gaps = ([0] if journal else []), set(), []
    while todo:
        i = todo.pop()
        if str(i) in seen:
            raise ValueError("repeated localization node")
        if str(i) not in journal:
            gaps.append(i)
        else:
            seen.add(str(i))
            todo.extend(journal[str(i)])
    if seen != journal.keys():
        raise ValueError("unreachable localization nodes")
    n = sum(kinds.values())
    s = sum(r["splits"] for r in files)
    return dict(total=len(files), bytes=sum(r["bytes"] for r in files), nodes=n, splits=s,
                terminals=n-s, files_with_tree=sum(r["nodes"] > 0 for r in files),
                localization_frontier=sorted(gaps), families=families, kinds=kinds, flat=flat,
                files=sorted(files, key=lambda r: r["path"])), projected


# Exact auxiliary rational tangencies for the seven recorded virial weights.
TANGENTS = {768: (101, 11062767), 896: (120, 11274969), 1024: (138, 11479756),
            1152: (158, 11711662), 1280: (177, 11936311), 1408: (197, 12177441),
            1536: (218, 12435871)}


def rat(value):
    q = Fraction(value)
    return f"({q.numerator}/{q.denominator})"


def scalar_source(path):
    mask = int(path.name.split(".")[0])
    w = mask.bit_count()
    with gzip.open(path) as fp:
        rows = json.load(fp, object_pairs_hook=unique)
    items = []
    for k, (h, floor) in sorted(rows.items(), key=lambda kv: int(kv[0])):
        if str(int(k)) != k or not 0 <= int(k) <= 28-w or type(h) is not int:
            raise ValueError(f"bad scalar row {path.name}: {k}")
        x, a = TANGENTS[-h]
        items.append(f"⟨{k},{-h},{x}/1000,{a}/10000000,{rat(floor)}⟩")
    if not items or not 0 < mask < 2**28:
        raise ValueError(f"invalid shell {path.name}")
    body = ",\n  ".join(items)
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.Shell
open GeneralSoundnessKernel GeneralRigidityUniqueness
namespace Morse8
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def rows{mask} : List Scalar := [
  {body}]

theorem valid{mask} : rows{mask}.all (Scalar.check {w}) = true := by decide +kernel

theorem shell{mask} (c : Scalar) (h : c ∈ rows{mask}) (X : Shape)
    (hf : CollisionFree X) (hs : Stationary E X) (hd : Shell X {w} c.count) :
    (target:ℝ) < c.floor ∧ (c.floor:ℝ) ≤ E X :=
  batch_sound {w} rows{mask} valid{mask} c h X hf hs hd
end Morse8
""", len(items)


def root_support_source(mask, box):
    """Emit only domains covered by the star and diameter bounds.
    The three other roots use additional stationary extent certificates.
    """
    if mask in (135, 395, 409):
        return ""
    choices = []
    indices = []
    for bounds in box:
        if bounds not in choices:
            choices.append(bounds)
        indices.append(choices.index(bounds))
    lines = "\n".join(f"  | {i} => ({rat(a)},{rat(b)})"
                       for i, (a, b) in enumerate(choices))
    return f"""
def rootInterval{mask} : ℕ → ℚ × ℚ
{lines}
  | _ => (0,0)

def rootBox{mask} (e : Pair) :=
  rootInterval{mask} ([{','.join(map(str,indices))}].getD (edgeIndex e) 0)

theorem domain{mask} (prior : SevenFloor) (X : Shape) (h : Physical {mask} X) :
    onSupport rootBox{mask} X :=
  support_sound prior h _ (by decide +kernel)
"""


def force_receipt(dual):
    return {k:dual[k] for k in ("scale", "virial", "force_projections", "gamma_profile",
                                "force_covariance")}


def force_source(mask, row):
    """Recover the signed projection and sparse covariance rows at a root."""
    if "force" not in row:
        return ""
    from math import ceil, floor
    d = row["force"]
    weights = [[0]*8 for _ in range(8)]
    for i,k,sign,w in d["force_projections"]:
        weights[i][k] += sign*w
    matrix = "!["+",".join("!["+','.join(map(str,r))+"]" for r in weights)+"]"
    intervals = [(Fraction(floor(Fraction(a)*4096),4096), Fraction(ceil(Fraction(b)*4096),4096))
                 for a,b in row["root_box"]]
    profiles = dict(zip(sorted(set(intervals)), d["gamma_profile"], strict=True))
    supports = ','.join(f"({rat(a)},{rat(b)})" for a,b in intervals)
    polys = ','.join("["+",".join(map(rat,profiles[x]))+"]" for x in intervals)
    factors = [[] for _ in intervals]
    neighbors = [[] for _ in intervals]
    for e,adj,rows in d["force_covariance"]:
        factors[e] = rows
        neighbors[e] = adj
    name = f"archiveForce{mask}"
    return f"""
def {name}Support : List (ℚ × ℚ) := [{supports}]
def {name}Profiles : List (List ℚ) := [{polys}]
def {name}Factors : List (List (List ℤ)) := {factors}
def {name}Neighbors : List (List ℕ) := {neighbors}

def {name} : ArchivedForce where
  scale := {d["scale"]}
  virial := {d["virial"]}
  weights := {matrix}
  support e := if e.1 < e.2 then {name}Support.getD (edgeIndex e) (0,0) else (0,0)
  profile e := if e.1 < e.2 then {name}Profiles.getD (edgeIndex e) [] else []
  factors e := if e.1 < e.2 then {name}Factors.getD (edgeIndex e) [] else []
  neighbors e := if e.1 < e.2 then {name}Neighbors.getD (edgeIndex e) [] else []
  count := {max(map(len,factors))}

theorem {name}_valid : {name}.valid rootBox{mask} = true := by decide +kernel

theorem {name}_bound (prior : SevenFloor) (X : Shape) (h : Physical {mask} X) :
    let z := {name}.normal X
    UnitCoordinates z ∧
      (∀ e ∈ GeneralSoundnessKernel.unorderedPairs 8, edgeValue X e =
        ((({name}.support e).1:ℝ)+({name}.support e).2)/2 +
        ({name}.terms z).radius e * (2*z e-1)) ∧
      E X + ({name}.virial:ℝ)/{name}.scale * workSum X +
        ({name}.terms z).price X z ≤ E X :=
  {name}.physical {name}_valid h (domain{mask} prior X h)
"""


def projected_source(mask, rows):
    # Lean's code generator traverses the flattened tree. The 4,851-node
    # archive for graph 7 exceeds the depth used for the smaller trees.
    rec_depth = 131072 if len(rows) > 2048 else 16384

    def emit(i):
        row = rows[str(i)]
        if row["kind"] == "split":
            v = Fraction(row["cut"]) * (1 << 64)
            if v.denominator != 1:
                raise ValueError(f"nonrepresentable cut at {mask}/{i}")
            word = 32 * v.numerator + row["edge"]
            lo, hi = row["axis"]
            pivot = f"⟨{word},{rat(lo)},{rat(hi)},{rat(row['floor'])}⟩"
            return f"(Projected.branch {pivot}\n{emit(2*i+1)}\n{emit(2*i+2)})"
        if row["floor"] is None:
            return ".nil"
        q = Fraction(row["floor"])
        return f"(Projected.lower ({q.numerator}) {q.denominator})"

    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.StarBox
import Conjectures.MorseAnd2DLJ.Morse8Lean.ArchiveForce
namespace Morse8
set_option maxRecDepth {rec_depth}
set_option maxHeartbeats 12000000
{root_support_source(mask, rows["0"]["root_box"])}
{force_source(mask,rows["0"])}
def projected{mask} : Projected :=
{emit(0)}

theorem checked{mask} : projected{mask}.check = true := by decide +kernel

theorem route{mask} (X : Shape) (h : Physical {mask} X) :
    ∃ j Y v, Route {mask} projected{mask} ∅ 0 X j Y v ∧ Physical {mask} Y ∧
      E Y = E X ∧ atLeaf v :=
  physical_route h projected{mask} checked{mask} ∅ 0

theorem graph_{mask}_of_leaves (leaves : PhysicalLeaves {mask} projected{mask})
    (X : Shape) (h : Physical {mask} X) : False :=
  physical_exclusion projected{mask} checked{mask} leaves X h

theorem exclusion{mask} (C : Cells) (h : projected{mask}.support C 0)
    (X : Shape) (hx : C.domain 0 X) : (target:ℝ) < E X :=
  projected_sound projected{mask} checked{mask} C 0 h X hx
end Morse8
"""


def witness_source(path):
    with gzip.open(path) as fp:
        setup = json.load(fp, object_pairs_hook=unique)
    if Fraction(setup["U_8"]) != TARGET or setup["weak_edge_limit"] != 8 or Fraction(setup["tau"]) != Fraction(3,10):
        raise ValueError("unexpected physical parameters")
    points = [[Fraction(z)*10**19 for z in row] for row in setup["witness"]]
    if any(z.denominator != 1 for row in points for z in row):
        raise ValueError("witness off grid")
    data = ",\n    ".join("![" + ",".join(map(str, row)) + "]" for row in points)
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.Witness
open GeneralSoundnessKernel
namespace Morse8
set_option maxHeartbeats 9000000
set_option maxRecDepth 16384
def archived : Grid :=
  ![{data}]

theorem archived_upper : CollisionFree (point archived) ∧ E (point archived) < (target:ℝ) :=
  witness_sound archived (by decide +kernel)
end Morse8
"""


def census_layers(path, vertices, cap, stem):
    # Only witness discovery uses the Python canonizer. Each Lean step
    # rechecks the bijection and all absent-edge extensions independently.
    from itertools import permutations, product
    from core import census
    with gzip.open(path) as fp:
        rows = json.load(fp, object_pairs_hook=unique)["census"]
    layers = [[] for _ in range(cap+1)]
    for mask, _ in rows:
        layers[mask.bit_count()].append(mask)
    pairs = census.edges(vertices)
    indices = {pair: i for i, pair in enumerate(pairs)}

    def move(m, dest):
        target = census.canonical(vertices, m)[0]
        original = sum(census._degree_groups(vertices, m), [])
        groups = census._degree_groups(vertices, target)
        for cells in product(*(permutations(group) for group in groups)):
            p = dict(zip(original, sum(cells, ())))
            if census._relabel(m, p, pairs, indices) == target:
                return ((dest.index(target) << 48)
                        + sum((j << (3*i)) + (i << (24+3*j)) for i, j in p.items()))
        raise ValueError(f"missing permutation for {m}")

    tables = []
    for n, masks in enumerate(layers):
        body = []
        for mask in masks:
            code = 0
            if n < cap:
                for e in range(len(pairs)):
                    if not mask >> e & 1:
                        code += move(mask | 1 << e, layers[n+1]) << (56*e)
            body.append(f"({mask},{code})")
        tables.append(f"def {stem}{n} : Layer := [\n  " + ",\n  ".join(body) + "]\n")
    return layers, tables


def census_sources(path):
    layers, tables = census_layers(path, 8, 8, "layer")
    header = "namespace Morse8\nset_option maxRecDepth 32768\nset_option maxHeartbeats 50000000\n"
    yield ("Tables", "import Conjectures.MorseAnd2DLJ.Morse8Lean.Census\n" + header + "\n".join(tables) + "\nend Morse8\n", 0)
    for n in range(8):
        src = f"""import Tables
{header}
theorem extensions{n} : validLayer layer{n} layer{n+1} = true := by decide +kernel
end Morse8
"""
        yield (f"Extensions{n}", src, len(layers[n]) * (28-n))
    src = "".join(f"import Extensions{i}\n" for i in range(8)) + header
    src += "theorem covered0 : Covered 0 layer0 := start_layer _ (by decide +kernel)\n"
    for i in range(8):
        src += f"theorem covered{i+1} : Covered {i+1} layer{i+1} := extend_layer _ covered{i} extensions{i}\n"
    src += "def catalogue : ℕ → Layer\n"
    for n in range(9):
        src += f"  | {n} => layer{n}\n"
    src += "  | _ => []\n\ntheorem census_complete (n : ℕ) (h : n ≤ 8) : Covered n (catalogue n) := by\n"
    src += "  interval_cases n\n" + "".join(f"  · exact covered{i}\n" for i in range(9))
    yield ("Catalogue", src + "end Morse8\n", 0)
    yield ("Result", """import Catalogue
import BaseDeletions
import SeparationData
import ParametersLarger
import Conjectures.MorseAnd2DLJ.Morse8Lean.Local
import StressRoots
import Conjectures.MorseAnd2DLJ.Morse8Lean.GramRoots
import IssuedCases
import ProjectedRoots
import OrbitOctets
import Conjectures.MorseAnd2DLJ.Morse8Lean.Assembly
namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
open scoped Matrix Matrix.Norms.Frobenius

/-- Separate the census argument from the archived exclusion predicates. -/
def RemainingFor (issued : ℕ → Shape → Prop) (excluded : Shape → Prop)
    (B : Points 3 8) (d : ℝ) : Prop :=
  ∀ (X : Shape), CollisionFree X → Stationary E X → E X ≤ target → Separated X →
    ∀ (p : Equiv.Perm (Fin 8)) (row : ℕ × ℕ), row ∈ catalogue (weak X).card →
      (weak X).image (rename p) = graph row.1 → row.1 ∉ rankRows.map Prod.fst →
      row.1 ∉ highDegreeRows.map Prod.fst →
      row.1 ∉ stressRoots.map Stress.mask → row.1 ∉ gramRoots.map GramStress.mask →
      row.1 ∉ fineRoots.map Envelope.mask → row.1 ∉ eightProjected → row.1 ∉ eightCells →
      ¬ issued row.1 X →
      excluded X ∨ (row.1 = 390 ∧ Localized X B d)

def Remaining (B : Points 3 8) (d : ℝ) : Prop := RemainingFor Issued Excluded B d

theorem restore_deletions (prior : SevenFloor) {B : Points 3 8} {d : ℝ}
    (rem : Remaining B d) : Replay catalogue B d := by
  intro X hf hs hu hsep p row hr he
  by_cases hi : Issued row.1 X
  · exact Or.inl (issued_excluded _ _ hi)
  by_cases hw : row.1 ∈ stressRoots.map Stress.mask
  · exact ((not_lt_of_ge hu) (roots_excluded X hsep p row.1 he hw)).elim
  by_cases hg : row.1 ∈ gramRoots.map GramStress.mask
  · exact (gram_excluded gramCovered X hf hs hu hsep p row.1 he hg).elim
  by_cases ht : row.1 ∈ rankRows.map Prod.fst
  · exact ((not_lt_of_ge hu) (rank_delete X hf p row.1 he ht)).elim
  by_cases hu' : row.1 ∈ fineRoots.map Envelope.mask
  · exact (envelope_excluded fineCovered X hf hs hu hsep p _ he hu').elim
  by_cases hd' : row.1 ∈ eightProjected
  · exact (eightProjected_excluded hd' (physical_of_rename hf hs hu hsep p he)).elim
  by_cases hc : row.1 ∈ eightCells
  · exact (eightCells_excluded prior hc (physical_of_rename hf hs hu hsep p he)).elim
  refine rem X hf hs hu hsep p row hr he ht ?_ hw hg hu' hd' hc hi
  intro hx
  obtain ⟨entry,hd,heq⟩ := List.mem_map.mp hx
  rw [← heq] at he
  exact (not_lt_of_ge hu) (high_degree_excluded prior entry
    (List.all_eq_true.mp highDegree_checked entry hd) X hf p he)

theorem archived_certificate :
    Nonempty (SlicedHessianCertificate E criticalPoint limitsLarger.radius 32 localBasis) := by
  rw [show (limitsLarger.radius:ℝ) = 15/512 by norm_num [limitsLarger]]
  exact local_certificate_exists

theorem unique_with_floor
    (prior : SevenFloor)
    (replay : Remaining (reference centreLarger) limitsLarger.distance) :
    GlobalMinimizer E criticalPoint ∧ ∀ X, GlobalMinimizer E X ↔ congruent X criticalPoint := by
  obtain ⟨cert⟩ := archived_certificate
  obtain ⟨hY,hstat,hc,_,hd,hg,hD,hgap,hR,hrad⟩ := localLarger
  exact unique_of_replay ⟨point archived,archived_upper⟩ catalogue census_complete (separation_of_seven prior)
    (move_reference _ _ _ _ parametersLarger hd (restore_deletions prior replay))
    hY hstat (by decide) cert hc hg hD hgap hR hrad

end Morse8
""", 0)


def deletion_source(path, direct):
    from itertools import combinations
    with gzip.open(path) as fp:
        setup = json.load(fp, object_pairs_hook=unique)
    if setup["candidate"] != 390:
        raise ValueError("candidate mask differs")
    items, stars = [], []
    edges = list(combinations(range(8), 2))
    for mask, _, vertices, incident, lower in setup["base_deletions"]:
        if mask not in direct:
            degrees = [sum((mask >> k) & 1 for k, e in enumerate(edges) if i in e)
                       for i in range(8)]
            if max(degrees) >= 4:
                stars.append((mask,degrees.index(max(degrees))))
        if any(type(i) is not int or not 0 <= i < 8 for i in vertices):
            raise ValueError("bad deleted vertex")
        s = "{" + ",".join(map(str, vertices)) + "}"
        items.append(f"⟨{mask},{s},{incident},{rat(lower)}⟩")
    body = ",\n  ".join(items)
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.RankFive
import ArchivedWitness
namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def highDegreeRows : List (ℕ × Fin 8) := [{','.join(map(str,stars))}]

theorem highDegree_checked : highDegreeRows.all highDegree = true := by decide +kernel

theorem candidate_graph : weak (point archived) = graph 390 :=
  mask_sound _ _ (by decide +kernel)

def deletions : List Deletion := [
  {body}]

theorem deletions_checked : deletions.all Deletion.valid = true := by decide +kernel

theorem discarded (d : Deletion) (hd : d ∈ deletions) (prior : SmallerClusters)
    (X : Shape) (hf : CollisionFree X) (p : Equiv.Perm (Fin 8))
    (he : (weak X).image (rename p) = graph d.mask) : (target:ℝ) < E X :=
  deletion_sound d (List.all_eq_true.mp deletions_checked d hd) prior X hf p he

end Morse8
""", len(items), stars


def rigidity_source(path, suffix):
    with gzip.open(path) as fp:
        record = json.load(fp, object_pairs_hook=unique)
    k = record["krawczyk"]
    if (k["n"], k["d"], k["potential"], k["bits"], record["slices"]) != (8, 3, ["morse", "3"], 160, 32):
        raise ValueError("unexpected gauge parameters")

    def grid(entries, default):
        if len(entries) != 18:
            raise ValueError("invalid number of active gauge coordinates")
        coords = iter(entries)
        return "![\n    " + ",\n    ".join(
            "![" + ",".join(next(coords) if j < i else default for j in range(3)) + "]"
            for i in range(8)) + "]"

    centre = grid([rat(v) for v in k["center"]], "0")
    box = grid([f"({rat(lo)},{rat(hi)})" for lo,hi in k["critical_box"]], "(0,0)")
    fields = ",".join(rat(record[key]) for key in ("D_max", "reference_error_squared",
                                                 "epsilon_max", "R_max", "lambda_0"))
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.Gauge
namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
open scoped Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def limits{suffix} : Limits := ⟨{fields}⟩
def centre{suffix} : Centre := {centre}
def box{suffix} : GaugeBox := {box}

theorem parameters{suffix} : limits{suffix}.ok = true := by decide +kernel

theorem enclosure{suffix} (Y : Points 3 8) (hf : Fits box{suffix} Y) :
    distanceError (reference centre{suffix}) Y ≤ limits{suffix}.error := by
  have h : referenceError centre{suffix} box{suffix} ≤ limits{suffix}.error := by decide +kernel
  exact (reference_sound _ _ _ hf).trans ((Rat.cast_le (K := ℝ)).mpr h)

theorem fits{suffix} : Fits box{suffix} criticalPoint :=
  chart_fits _ (by decide +kernel) critical_window

theorem ball{suffix} :
    ∃ Z : Shape, (∀ i j, |Z i j-(centre{suffix} i j:ℝ)| ≤ ({rat(k['radius'])}:ℝ)) ∧
      ∀ i j, sqDist criticalPoint i j = sqDist Z i j := by
  have hb := in_chart_ball (c := centre{suffix}) (r := {rat(k['radius'])}) fits{suffix}
    (by decide +kernel)
  push_cast at hb
  exact hb

theorem local{suffix} :
    CollisionFree criticalPoint ∧ Stationary E criticalPoint ∧
    GeneralRigidityUniqueness.centered criticalPoint ∧ Fits box{suffix} criticalPoint ∧
    distanceError (reference centre{suffix}) criticalPoint ≤ limits{suffix}.error ∧
    gramLower limits{suffix}.lam (criticalPointᵀ * criticalPoint) ∧
    0 ≤ (limits{suffix}.epsilon:ℝ) ∧ (limits{suffix}.epsilon:ℝ) < limits{suffix}.lam ∧
    0 ≤ (limits{suffix}.radius:ℝ) ∧
    (limits{suffix}.epsilon:ℝ)^2 ≤ 2*(limits{suffix}.radius:ℝ)^2 *
      ((limits{suffix}.lam:ℝ)-limits{suffix}.epsilon) := by
  have he : (limits{suffix}.lam:ℝ) = 5205831/4194304 := by norm_num [limits{suffix}]
  rw [he]
  have bounds := limits_sound _ parameters{suffix}
  rw [he] at bounds
  exact ⟨critical_free,critical_stationary,critical_centered,fits{suffix},
    enclosure{suffix} _ fits{suffix},critical_gram critical_window,bounds⟩
end Morse8
"""


def dual_source(path):
    """Compile one ordinary exclusion node to a rounded, sparse LP.

    The PSD factors are expanded outside Lean. For x = l+(u-l)z, every
    z-coordinate is nonnegative. Rounding each transformed coefficient
    down gives a necessary constraint for the original model. The theorem
    requires those constraints and the cap on the transformed objective.
    """
    from core import relaxation_sdp as sdp
    from core.branch_and_bound import _read_instance
    with gzip.open(path) as stream:
        head, row = (json.loads(line, object_pairs_hook=unique) for line in stream)
    inst = _read_instance(head["instance"])
    mask = head["mask"]
    if (head["archive"]["node_count"] != 1 or row["node"]["kind"] != "dual"
            or inst.U != TARGET or (inst.n, inst.d, inst.rho) != (8, 3, 3)):
        raise ValueError("expected an octamer dual root")
    model = sdp.make_model(inst, mask, is_stationary=True, order=tuple(map(tuple, head["order"])),
                           **row["model"])
    cert = row["certificate"]
    if model.orbits or cert["farkas"] or sdp.UNIT != 1 << 44:
        raise ValueError("unexpected model for the uncompressed root")
    if sdp.replay_certificate(model, cert) <= TARGET:
        raise ValueError("root dual did not close")
    bounds = sdp._interval_box(model)
    terms = [[] for _ in range(len(bounds)+1)]
    costs = [0] * len(terms)
    scale = 1 << 96
    unit = sdp.UNIT
    linear = [(model.inequalities[i], w) for i,w in cert["linear"]]
    equalities = [(model.equalities[i], w) for i,w in cert["equality"]]
    psd = [(row, unit) for row in sdp.exact_psd_rows(model, cert["factors"])]
    for rid, (constraint, w) in enumerate(linear + equalities + psd):
        if w < 0 and rid < len(linear):
            raise ValueError("negative inequality multiplier")
        sign = -1 if w < 0 else 1
        key = (abs(w) << 16) + rid
        if key >= 1 << 128 or rid >= 1 << 16:
            raise ValueError("row label overflow")

        def add(j, a):
            z = (scale * sign * a).__floor__()
            if abs(z) >= 1 << 192:
                raise ValueError("coefficient overflow")
            if z:
                terms[j].append(((z+(1 << 192)) << 128) + key)
        constant = -constraint.rhs
        for i, coeff in constraint.terms.items():
            lo, hi = bounds[i]
            add(i+1, coeff*(hi-lo))
            constant += coeff*lo
        add(0, constant)

    bias = Fraction()
    for i, c in sdp.energy_objective(model).items():
        lo, hi = bounds[i]
        costs[i+1] = (unit*scale*c*(hi-lo)).__floor__()
        bias += c*lo
    costs[0] = (unit*scale*bias).__floor__()
    columns = []
    for i, (cost, col) in enumerate(zip(costs, terms, strict=True)):
        # Only the constant column may be partitioned without a loss in
        # the box minimum. Keep each variable's full residual together.
        chunks = [col] if i else [col[j:j+90] for j in range(0,len(col),90)]
        for j, chunk in enumerate(chunks):
            blocks = []
            for start in range(0, len(chunk), 16):
                data = chunk[start:start+16]
                packed = sum(v << (321*k) for k,v in enumerate(data))
                blocks.append(f"unpack {len(data)} {packed}")
            entries = " ++ ".join(blocks) or "[]"
            columns.append(f"⟨{i},{cost if j == 0 else 0},{entries}⟩")
    body = ",\n".join(columns)
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.Dual
namespace Morse8
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
noncomputable def columns{mask} : List Column := [
{body}]

theorem residual{mask} : -2204290079 * (2:ℤ)^140 < dualValue columns{mask} * 100000000 :=
  by decide +kernel

theorem relaxed{mask} (z : ℕ → ℝ) (hz : Feasible columns{mask} z) :
    (-2204290079:ℝ)/100000000 < primal columns{mask} z / 2^140 :=
  relaxation_sound _ residual{mask} z hz

end Morse8
"""


def cases_source(shards):
    """Bind every compiled tree and scalar certificate to its source mask."""
    trees, scalars, imports, checked, valid = [], [], [], [], []
    for sh in shards:
        mod = sh["module"]
        if mod.startswith("Projected") and mod.removeprefix("Projected").isdigit():
            m = int(mod.removeprefix("Projected"))
            trees.append(f"({m},projected{m})")
            checked.append(f"checked{m}")
        elif sh["scope"] == "physical_floor":
            m = int(mod.removeprefix("Scalar"))
            scalars.append(f"({m},{m.bit_count()},rows{m})")
            valid.append(f"valid{m}")
        else:
            continue
        imports.append("import " + mod)
    return "\n".join(imports) + f"""
import Dual50332038
import Conjectures.MorseAnd2DLJ.Morse8Lean.Assembly
namespace Morse8
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def treeRows : List (ℕ × Projected) := [{','.join(trees)}]
def scalarRows : List (ℕ × ℕ × List Scalar) := [{','.join(scalars)}]

theorem trees_checked : treeRows.all (fun r => r.2.check) = true := by
  simp only [treeRows,List.all_cons,List.all_nil,Bool.true_and,{','.join(checked)}]

theorem scalars_checked : scalarRows.all (fun r => r.2.2.all (Scalar.check r.2.1)) = true := by
  simp only [scalarRows,List.all_cons,List.all_nil,Bool.true_and,{','.join(valid)}]

def Issued (mask : ℕ) (X : Shape) : Prop :=
  (∃ (t : Projected) (C : Cells), (mask,t) ∈ treeRows ∧ t.support C 0 ∧ C.domain 0 X) ∨
  (∃ (w : ℕ) (cs : List Scalar) (c : Scalar),
    (mask,w,cs) ∈ scalarRows ∧ c ∈ cs ∧ Shell X w c.count) ∨
  (mask = 50332038 ∧ ∃ z, Feasible columns50332038 z ∧ primal columns50332038 z / 2^140 ≤ E X)

theorem issued_excluded (mask : ℕ) (X : Shape) (h : Issued mask X) : Excluded X := by
  rcases h with ⟨t,C,hm,hs,hx⟩ | ⟨w,cs,c,hm,hc,hd⟩ | ⟨_,z,hf,ho⟩
  · exact Or.inr (Or.inl ⟨t,C,List.all_eq_true.mp trees_checked _ hm,hs,hx⟩)
  · have ok : cs.all (Scalar.check w) = true := List.all_eq_true.mp scalars_checked _ hm
    exact Or.inr (Or.inr (Or.inl ⟨w,c,List.all_eq_true.mp ok c hc,hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨columns50332038,z,hf,residual50332038,ho⟩))
end Morse8
"""


def stress_roots(path):
    """Discover integral rank-one PSD multipliers. Lean rechecks every row."""
    from itertools import combinations
    with gzip.open(path) as stream:
        setup = json.load(stream, object_pairs_hook=unique)
    pairs = list(combinations(range(8), 2))
    cuts = []
    for n in (2, 3, 4):
        for a in combinations(range(8), n):
            for b in combinations(sorted(set(range(8)) - set(a)), n):
                if a >= b:
                    continue
                v = tuple(int(i in a)-int(i in b) for i in range(8))
                pos = sum(1 << e for e, (i, j) in enumerate(pairs) if v[i]*v[j] == 1)
                neg = sum(1 << e for e, (i, j) in enumerate(pairs) if v[i]*v[j] == -1)
                cuts.append((pos, neg, v))
    rows = []
    for mask, _ in setup["census"]:
        if mask.bit_count() < 6:
            continue
        for pos, neg, v in cuts:
            if mask & neg:
                continue
            weak = (pos & mask).bit_count()
            plain = mask.bit_count() - weak
            score = (1766*weak - 1126*(pos.bit_count()-weak) - 2991*neg.bit_count()
                     - 600*plain - 2000*(28-pos.bit_count()-neg.bit_count()-plain))
            if Fraction(score, 2000) > TARGET:
                rows.append((mask, v))
                break
    return rows


def stress_source(rows):
    body = ",\n  ".join(f"⟨{mask},![{','.join(map(str,v))}]⟩" for mask,v in rows)
    return f"""import Conjectures.MorseAnd2DLJ.Morse8Lean.Stress
namespace Morse8
set_option maxHeartbeats 40000000
set_option maxRecDepth 32768
def stressRoots : List Stress := [
  {body}]

theorem stress_checked : stressRoots.all Stress.check = true := by decide +kernel

theorem roots_excluded (X : Shape) (hs : Separated X) (p : Equiv.Perm (Fin 8)) (mask : ℕ)
    (he : (weak X).image (rename p) = graph mask) (hm : mask ∈ stressRoots.map Stress.mask) :
    (target:ℝ) < E X := by
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp hm
  exact graph_excluded s (List.all_eq_true.mp stress_checked s h) X hs p he
end Morse8
"""


def envelope_masks(filename, name):
    src = (HERE.parent / "Full" / filename).read_text().split(f"def {name} :")[1].split("theorem")[0]
    return set(map(int, re.findall(r"^  ⟨(\d+),\[", src, re.M)))


def rank_masks():
    src = (HERE.parent / "Full" / "RankFive.lean").read_text()
    return set(map(int, re.findall(r"\((\d+),\{", src)))


def gram_masks():
    # Reporting only. Lean checks the actual list in GramRoots.
    src = (HERE.parent / "Full" / "GramRoots.lean").read_text()
    return set(map(int, re.findall(r"^  ⟨(\d+),\[", src, re.M)))


def emit_shards(root, out, report, projected):
    from orbit_data import emit_octet_cells, excluded_octets
    shards = emit_octet_cells(out)
    for row in report["files"]:
        path = row["path"]
        if path in ("rigidity.json.gz", "rigidity_larger.json.gz"):
            suffix = "Larger" if "_larger" in path else "Initial"
            name, nodes, scope = "Parameters" + suffix, 28, "reference_enclosure"
            src = rigidity_source(root / path, suffix)
        elif path == "exclusion/50332038.root_sdp.json.gz":
            name, nodes, scope = "Dual50332038", 1, "conditional_relaxation"
            src = dual_source(root / path)
        elif path == "setup.json.gz":
            name, nodes, scope = "ArchivedWitness", 28, "witness_upper"
            src = witness_source(root / path)
            rows = stress_roots(root / path)
            (out / "StressRoots.lean").write_text(stress_source(rows))
            shards.append(dict(module="StressRoots", path=path, scope="physical_graph",
                               records=len(rows), masks=[m for m, _ in rows]))
            print(f"physical_graph census={len(rows)} masks={[m for m, _ in rows]}", flush=True)
            with gzip.open(root / path) as f:
                setup = json.load(f, object_pairs_hook=unique)
            census = {m for m, _ in setup["census"]}
            gram = gram_masks()
            direct = gram | {m for m, _ in rows}
            direct.update(rank_masks())
            from projection_data import coefficients
            direct.update(row['mask'] for row in coefficients() if row['n']==8)
            direct.update(envelope_masks('FineRoots.lean', 'fineRoots'))
            direct.update(g["mask"] for g in excluded_octets())
            direct.add(8752)
            source, count, stars = deletion_source(root / path, direct)
            report["high_degree"] = stars
            degree = {m for m, _ in stars}
            remaining = sorted(census - direct - degree)
            print(f"physical projected=8752 high_degree={sorted(degree)}", flush=True)
            print(f"direct={len(census & direct)} gram={len(gram)} rank_deletions={len(rank_masks())} "
                  f"fine_gram={len(envelope_masks('FineRoots.lean', 'fineRoots'))} "
                  f"projected_roots={sum(row['n']==8 for row in coefficients())} "
                  f"deletion_only={len(degree)} total_excluded={len(census)-len(remaining)} remaining={len(remaining)} "
                  f"masks={remaining}", flush=True)
            (out / "BaseDeletions.lean").write_text(source)
            shards.append(dict(module="BaseDeletions", path=path, scope="deletion", records=count))
            for mod, text, size in census_sources(root / path):
                (out / f"{mod}.lean").write_text(text)
                shards.append(dict(module=mod, path=path, scope="census", records=size))
        elif path.endswith(".scalar.json.gz"):
            name = "Scalar" + path.split("/")[-1].split(".")[0]
            src, nodes = scalar_source(root / path)
            scope = "physical_floor"
        elif path in projected:
            mask = int(Path(path).name.split(".")[0])
            name = f"Projected{mask}"
            src = projected_source(mask, projected[path])
            nodes = row["nodes"] - row["splits"]
            scope = "conditional_projected"
            if mask == 8752:
                from cell_data import emit_replay
                shards.extend(emit_replay(out,mask,projected[path]))
                # Include routing cost but count each archive terminal once.
                scope, nodes = "physical_projected_8752", 0
        else:
            continue
        (out / f"{name}.lean").write_text(src)
        shards.append(dict(module=name, path=path, scope=scope, records=nodes))
    (out / "IssuedCases.lean").write_text(cases_source(shards))
    shards.append(dict(module="IssuedCases", path=None, scope="assembly", records=0))
    return shards


def generate(root, out, jobs):
    if not 1 <= jobs <= 12:
        raise ValueError("worker count must be 1..12")
    root, out = root.resolve(strict=True), out.resolve()
    if out.is_relative_to(root) or ".formalchem-meta" in out.parts:
        raise ValueError("output must be outside the archive")
    out.mkdir(parents=True, exist_ok=True)
    report, projected = inventory(root, jobs)
    report["shards"] = emit_shards(root, out, report, projected)
    (out / "inventory.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("files", "shards")},
                     sort_keys=True), flush=True)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("-j", type=int, choices=range(1, 13), default=1)
    args = parser.parse_args()
    generate(args.archives, args.out, args.j)
