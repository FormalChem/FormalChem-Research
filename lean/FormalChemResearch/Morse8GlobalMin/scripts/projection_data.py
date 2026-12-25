"""Generate v4 physical projected-force matrices and interval certificates."""
from decimal import Decimal, localcontext
from itertools import combinations
import json
from pathlib import Path

from v4_common import FULL, PREFIX, SCALE, UNIT, evidence_dir, gen_file, module_source, rat, repo_root


def tensor_matrices(data):
    n = data["n"]
    for row in data.get("tensor", []):
        w = [[0] * n for _ in range(n)]
        for (i, j), x in zip(combinations(range(n), 2), row, strict=True):
            w[i][j] = w[j][i] = x
            w[i][i] -= x
            w[j][j] -= x
        yield w


def columns(data):
    """Round a Cholesky proposal; Lean checks every entry of the decoded Gram."""
    n = data["n"]
    pairs = list(combinations(range(n), 2))
    d = len(pairs)
    p = data["projection"]
    size = 2 * d + 1
    matrix = [[0] * size for _ in range(size)]
    matrix[0][0] = data["constant"]
    for e, ((i, j), (a, b, g, v, y, _)) in enumerate(zip(pairs, data["terms"], strict=True), 1):
        matrix[e][0], matrix[e][e] = a, b
        matrix[e + d][0], matrix[e + d][e + d] = g, v
        diff = [x - z for x, z in zip(p[i], p[j])]
        for f, (u, w) in enumerate(pairs, 1):
            matrix[d + e][f] = ((int(u == i) - int(u == j)) * diff[w] +
                                (int(w == i) - int(w == j)) * diff[u] + (y if e == f else 0))
    for w in tensor_matrices(data):
        for e, (i, j) in enumerate(pairs, 1):
            for f, (u, v) in enumerate(pairs, 1):
                matrix[e][f] -= 6 * (w[i][u] * w[j][v] + w[j][u] * w[i][v]) - 4 * w[i][j] * w[u][v]
    with localcontext() as ctx:
        ctx.prec = 55
        rows = []
        for i, raw in enumerate(matrix):
            row = []
            for j in range(i + 1):
                value = Decimal(raw[j] * UNIT) - sum(a * b for a, b in zip(row, rows[j] if j < i else row))
                row.append(value.sqrt() if i == j else value / rows[j][j])
            rows.append(row)
    return [sum((round(x) + (1 << 55)) << (56 * k) for k, x in enumerate(row)) for row in rows]


def vector(values):
    return "![" + ",".join(map(str, values)) + "]"


def code_of(data):
    return f"{data['n']}_{data['mask']}" + data.get("suffix", "")


def matrix_source(data, compact=False):
    n, m = data["n"], data["mask"]
    name = f"pm{code_of(data)}"
    tensor = list(tensor_matrices(data))
    field = ""
    if tensor:
        def pack(i, j):
            return sum((w[i][j] + (1 << 55)) << (56 * k) for k, w in enumerate(tensor))
        packed = vector(vector(pack(i, j) for j in range(n)) for i in range(n))
        field = f"  tensor := ⟨{len(tensor)},{packed}⟩\n"
    method = "of_compact octetAxes octetAxes_complete" if compact else "of_triangle"
    words = columns(data)
    d = n * (n - 1) // 2
    co = ["⟨" + ",".join(map(str, x[:5])) + "⟩" for x in data["terms"]]
    for j in range(len(words)):
        words[j] += sum(1 << (55 + 56 * k) for k in range(j + 1, len(words)))
    body = f"""namespace Morse8
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

def {name}Data : List MarginalCoeffs := [{','.join(co)}]
def {name}Factor : List ℕ := [{','.join(map(str, words))}]

def {name} : ProjectedMatrix {n} where
  constant := {data['constant']}
  projection := {vector(vector(r) for r in data['projection'])}
  marginal e := {name}Data[edgeIndex e]?.getD ⟨0,0,0,0,0⟩
  factor i := {name}Factor[match i with
    | none => 0
    | some (false,e) => 1+edgeIndex e
    | some (true,e) => {d+1}+edgeIndex e]?.getD 0
{field}
theorem {name}_ok : {name}.ok = true := {name}.{method} (by decide +kernel)

end Morse8
"""
    return module_source([FULL + "TriangleGram"], body)


def initial(n, m, retained=False):
    if n == 7:
        lo = [677, 677, 694, 724, 760, 820][min(m.bit_count(), 5)]
        return [(1496620000000, 2500000000000) if m >> i & 1 else (lo * 10 ** 9, 1496630000000)
                for i in range(21)]
    pairs = list(combinations(range(8), 2))
    degree = [sum(m >> k & 1 for k, e in enumerate(pairs) if i in e) for i in range(8)]
    weak = (1603970000000, 2471000000000 if retained else 2700000000000)
    return [weak if m >> k & 1 else (835000000000, 1347000000000)
            if retained and max(degree[i], degree[j]) >= 3 else (797400000000, 1604000000000)
            for k, (i, j) in enumerate(pairs)]


def domains(data):
    n, m = data["n"], data["mask"]
    box = data["bounds"] if "bounds" in data else initial(n, m)
    for k, ((i, j), (a, b, g, v, y, l)) in enumerate(zip(combinations(range(n), 2), data["terms"], strict=True)):
        c = sum(w[i] * w[j] for w in data["vectors"])
        yield (c - 2 * a, -b, -2 * g, -v, -2 * y), l, box[k]


class Range:
    """Numerical proposals for the centered fixed-point enclosure."""
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    def __add__(self, b):
        return Range(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Range(self.lo - b.hi, self.hi - b.lo)

    def __mul__(self, b):
        values = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Range(min(values) // UNIT, max(values) // UNIT + 1)

    def inv(self):
        return Range(UNIT ** 2 // self.hi, UNIT ** 2 // self.lo + 1)

    def exponential(self):
        from math import exp
        def value(r):
            return int(UNIT * exp(3 * (1 - r / UNIT)))
        return Range(value(self.hi) - 2, value(self.lo) + 3)


def curve_tree(params, goal, bounds, sample=None):
    """Floating point selects subdivision only. Lean encloses every full interval."""
    a, b, c, d, e = map(Range, params)
    one, two = Range(UNIT), Range(2 * UNIT)

    def good(i, j):
        r, m = Range(i, j), Range((i + j) // 2)
        u, v = r.exponential(), m.exponential()
        g, z = u * (u - one) * r.inv(), v * (v - one) * m.inv()
        t = (v - one) * (v - one)
        cost = Range(max(t.lo, 0), t.hi) - one + m * m * (a + b * (m * m)) + z * (c + d * z + e * (m * m))
        du = Range(-3 * UNIT) * u
        dg = (du * (u + v - one) - z) * r.inv()
        slope = du * (u + v - two) + (r + m) * (a + b * (r * r + m * m) + e * g) + dg * (c + d * (g + z) + e * (m * m))
        return (cost + (r - m) * slope).lo >= goal and -8 * UNIT <= g.lo <= g.hi <= 8 * UNIT

    def tree(i, j):
        if good(i, j):
            return 1, ".done" if sample is None else f"(.leaf {sample(i, j)})"
        k = (i + j) // 2
        if not i < k < j:
            raise ValueError((params, goal, i, j))
        l, x = tree(i, k)
        r, y = tree(k, j)
        node = ".cut 0" if sample is None else ".branch"
        return l + r, f"({node} {k} {x} {y})"
    return tree(*bounds)


def curve_source(data, sample=None):
    n, m = data["n"], data["mask"]
    code = code_of(data)
    name = f"qp{code}"
    vectors = ",".join(vector(row) for row in data["vectors"])
    cuts = [curve_tree(*d, sample=sample) for d in domains(data)]
    total = sum(l for l, _ in cuts)
    table = ",\n  ".join(t for _, t in cuts)
    lower = ",".join(str(t[-1]) for t in data["terms"])
    goal = "target" if n == 8 else "(retainedFloor 1)"
    box = f"quadBox{n} {m}"
    if n == 7:
        box += f" {m.bit_count()}"
    local = ""
    if "bounds" in data:
        ranges = ",".join(f"⟨{lo},{hi}⟩" for lo, hi in data["bounds"])
        box = f"{name}Box"
        local = (f"def {name}Bounds : List Fixed := [{ranges}]\n"
                 f"def {box} (e : EdgePair {n}) := {name}Bounds[edgeIndex e]?.getD (fixed 0)\n")
    tree, get, proof = "Cut", f"{name}Cuts[edgeIndex e]?.getD .done", "by decide +kernel"
    if sample is not None:
        tree = "RadiusCuts"
        first = sample(*data["bounds"][0])
        get = f"({name}Cuts[edgeIndex e]?.getD (.leaf {first})).erase"
        proof = f"{name}.of_sampled _ (by decide +kernel)"
    body = f"""namespace Morse8
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384

{local}def {name}Lower : List ℤ := [{lower}]
def {name}Cuts : List {tree} := [
  {table}]

def {name} : QuadProof {n} :=
  ⟨pm{code},[{vectors}],fun e => {name}Lower[edgeIndex e]?.getD 0⟩

theorem {name}_valid : {name}.valid {goal} = true := by decide +kernel
theorem {name}_covered : {name}.covers ({box})
    (fun e => {get}) = true := {proof}

end Morse8
"""
    return module_source([FULL + "QuadraticProof", FULL + "QuadBoxes", "Matrix" + code], body), total


def coefficients():
    return json.loads((evidence_dir() / "projection_coefficients.json").read_text())


def emit_projections(out):
    out = Path(out)
    shards = []
    masks = {7: [], 8: []}
    imports, proofs = [], []
    for row in coefficients():
        n, m = row["n"], row["mask"]
        masks[n].append(m)
        code = f"{n}_{m}"
        name = f"qp{code}"
        matrix = f"Matrix{code}"
        curve = f"Curve{code}"
        src, leaves = curve_source(row)
        gen_file(out, matrix).write_text(matrix_source(row))
        gen_file(out, curve).write_text(src)
        shards.append(dict(module=matrix, scope=f"force_matrix_{n}", records=1))
        shards.append(dict(module=curve, scope=f"force_marginals_{n}", records=leaves))
        imports.append(PREFIX + curve)
        theorem = f"graph_{m}" if n == 8 else f"septet_{m}"
        if n == 8:
            proofs.append(f"""theorem {theorem} (X : Shape) (h : Physical {m} X) : False :=
  {name}.root_excluded pm{code}_ok {name}_covered {name}_valid X h
""")
        else:
            proofs.append(f"""theorem {theorem} (X : Septet) (h : SevenCase {m} X) : False :=
  (not_lt_of_ge h.cap) ({name}.sound pm{code}_ok {name}_covered {name}_valid X
    h.minimum.1 h.stationary (physical_box7 h (by decide +kernel) (by decide)))
""")
    for n, label, kind, theorem, shape in [(7, "sevenProjected", "SevenCase", "septet", "Septet"),
                                           (8, "eightProjected", "Physical", "graph", "Shape")]:
        cases = "|".join("rfl" for _ in masks[n])
        body = "".join(f"  · exact {theorem}_{m} X h\n" for m in masks[n])
        proofs.append(f"""def {label} : List ℕ := {masks[n]}

theorem {label}_excluded {{m : ℕ}} {{X : {shape}}}
    (hm : m ∈ {label}) (h : {kind} m X) : False := by
  simp only [{label},List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with {cases}
{body}""")
    body = "namespace Morse8\nset_option maxHeartbeats 12000000\n\n" + "\n".join(proofs) + "end Morse8\n"
    gen_file(out, "ProjectedRoots").write_text(
        module_source(imports + [FULL + "ProjectedRoot"], body))
    shards.append(dict(module="ProjectedRoots", scope="assembly", records=0))
    return shards
