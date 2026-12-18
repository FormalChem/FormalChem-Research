"""Encode the common nonzero-q-rate terms and the canonical strip cutoffs."""
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
EVIDENCE = BASE if (BASE / "all_n_cubic_v3").is_dir() else BASE.parents[1] / "evidence/RefinedBMV"
sys.path[:0] = [str((EVIDENCE if d.startswith("all_n_cubic") else BASE) / d) for d in ("lean_alln/.olean_alln/python", "all_n_cubic_v3", "all_n_cubic_complete")]
from finite_form import interior_square
from taylor_certificate import q_chart

# Each word consists of seven five-bit exponents and a signed integer
# coefficient encoded by its doubled magnitude plus a sign bit.
WORD_BITS = 80
WORDS = 32
NS = "RefinedBMV.AllNCubic.Interior"


def append_parts(parts):
    parts=list(parts)
    return " ++ (".join(parts)+")"*(len(parts)-1)


def word(key, coefficient):
    m, r, u, v, x, y, z, e = key
    scaled = coefficient * 5184
    assert x == 0 and scaled.denominator == 1
    c = int(scaled)
    exponents = [-m, -r, u, v, y, z, e]
    assert all(0 <= d < 32 for d in exponents)
    code = sum(d << (5 * i) for i, d in enumerate(exponents))
    result = code + ((2 * abs(c) + (c < 0)) << 35)
    assert result < (1 << WORD_BITS)
    return result


def emit(name, rows):
    from packed_words import table
    (HERE/(name+".lean")).write_text(table(NS, name+"Word", rows, WORD_BITS))


def main():
    raw = interior_square()
    chart = q_chart(raw)
    common = {k:c for k,c in raw.items() if k[1]}
    assert common == {k:c for k,c in chart.items() if k[1]}
    emit("Phase4ACommonTerms", [word(k, v) for k, v in sorted(common.items())])
    cert = json.loads((BASE/"phase4a_design/certificate_tight_strips.json").read_text())
    out = [f"namespace {NS}", ""]
    for table, first, last, name in [("beta_strip",18,392,"L"),("q_strip",5,53,"K")]:
        vals = cert[table]
        assert {int(k) for k in vals} == set(range(first,last))
        chunks = [", ".join(str(vals[str(k)][0]) for k in range(j,min(j+16,last)))
                  for j in range(first,last,16)]
        out += [f"def phase4a{name}cut (i : Nat) : Nat :=",f"  if i < {first} then 0 else",
                "    (#["+",\n       ".join(chunks)+f"] : Array Nat)[i - {first}]?.getD 0",""]
    (HERE/"Phase4ACutoffs.lean").write_text("\n".join(out+[f"end {NS}"])+"\n")
    print("terms",len(raw),"qChart",len(chart),"common",len(common),flush=True)


if __name__ == "__main__":
    main()
