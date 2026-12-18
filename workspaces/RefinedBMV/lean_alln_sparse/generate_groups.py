"""Collect r=0 terms with equal beta axis and invariant epsilon minus gap degree."""
from collections import defaultdict
from pathlib import Path

from generate_terms import HERE, NS, emit, interior_square, q_chart, word


def grouped(polynomial):
    result = defaultdict(list)
    for (m, r, u, v, x, y, z, e), c in sorted(polynomial.items()):
        if r == 0:
            assert x == 0
            coeff = c * 5184
            assert coeff.denominator == 1
            result[-m, u, y, e-z].append((v, z, int(coeff)))
    return result


def main():
    raw = interior_square()
    chart = q_chart(raw)
    common = {k:c for k,c in raw.items() if k[1]}
    assert common == {k:c for k,c in chart.items() if k[1]}
    a, b = grouped(raw), grouped(chart)
    keys = sorted(set(a) | set(b))
    sizes = [len(common), len(raw)-len(common), len(chart)-len(common)]
    body = ["import Phase4AChartBase", f"namespace {NS}", "set_option maxHeartbeats 0"]
    blocks = []
    for i in range(0, len(keys), 8):
        name = f"phase4aGroups{i // 8}"
        blocks.append(name)
        items = []
        for key in keys[i:i+8]:
            m,u,y,diff = key
            z = min(t[1] for t in a[key]+b[key])
            def atoms(values):
                return "["+", ".join(f"⟨{v},{t-z},{c}⟩" for v,t,c in values)+"]"
            items.append(f"⟨{m},{u},{y},{diff+z},{z},{atoms(a[key])},{atoms(b[key])}⟩")
        body.append(f"def {name} : List Phase4AGroup := [\n  "+",\n  ".join(items)+"]")
        body.append(f"theorem {name}_ok : {name}.all Phase4AGroup.check = true := by decide +kernel")
    body += [f"end {NS}"]
    # Multiple modules keep the kernel working set bounded during row validation.
    batch = 12
    head, ds = body[:3], body[3:-1]
    modules = []
    for j in range(0, len(blocks), batch):
        module = f"Phase4AOriginalTerms{j//batch}"
        modules.append(module)
        (HERE/(module+".lean")).write_text("\n".join(head+ds[2*j:2*(j+batch)]+[body[-1]])+"\n")
    leaves = [("phase4aGroupLeaf"+str(i), group) for i in range(0,len(blocks),8)
              if (group:=blocks[i:i+8])]
    out = ["import "+m for m in modules]+[f"namespace {NS}", "set_option maxRecDepth 8192"]
    for name,g in leaves:
        out += [f"def {name} := "+" ++ ".join(g),
                f"theorem {name}_ok : {name}.all Phase4AGroup.check = true := by",
                "  simp only ["+name+", List.all_append, "+", ".join(n+"_ok" for n in g)+", Bool.and_self]"]
    groupNames=[name for name,_ in leaves]
    out += ["def phase4aGroups := "+" ++ ".join(groupNames),
            "theorem phase4aGroups_ok : phase4aGroups.all Phase4AGroup.check = true := by",
            "  simp only [phase4aGroups, List.all_append, "+", ".join(n+"_ok" for n in groupNames)+", Bool.and_self]",
            f"end {NS}"]
    (HERE/"Phase4AOriginalTerms.lean").write_text("\n".join(out)+"\n")
    out = ["import Phase4AOriginalTerms", f"namespace {NS}",
           "def phase4aZeroSector (chart : Bool) : List (Phase4AGroup × Phase4AAtom) :=",
           "  phase4aGroups.flatMap fun g => (if chart then g.chart else g.raw).map fun a => (g,a)",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    for flag,n in zip(("false","true"),sizes[1:]):
        out += [f"theorem phase4aZeroSize_{flag} : (phase4aZeroSector {flag}).length = {n} := by decide +kernel"]
    out += [f"end {NS}"]
    (HERE/"Phase4AChartTerms.lean").write_text("\n".join(out)+"\n")
    print(len(keys),"groups",len(blocks),"blocks",modules,"sector sizes",sizes,flush=True)

if __name__ == "__main__":
    main()
