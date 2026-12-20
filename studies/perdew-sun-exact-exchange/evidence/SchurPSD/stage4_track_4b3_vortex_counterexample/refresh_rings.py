"""Refresh the gauge-invariant REAL-SPACE ring fields on scan_results.json.

The ring invariant, its spatial witnesses and the genuine-complexity class are a
pure, deterministic function of each state's saved record (orbital coefficients,
occupations, basis), so they are recomputed here with the current
``scan.ring_fields`` code path -- identical to what a fresh ``scan.py`` run would
store -- without repeating the slow X/I optimisation.  The screened X, I and
ratio, the construction-failure list and all other fields are left untouched.

Run:  python3 -B refresh_rings.py
"""
from __future__ import annotations

from pathlib import Path

import b3core as core
import b3states as st
import scan

OUT = Path(__file__).resolve().parent
RING_KEYS = ("ring_invariant", "ring_class", "ring_witness", "ring_prod_re",
             "ring_prod_im", "ring_basis_matrix_invariant", "ring_basis_triple")


def main():
    path = OUT / "scan_results.json"
    data = core.load_json_strict(path)
    rows = data["rows"]
    changed = 0
    for r in rows:
        state = st.State.from_record(r["record"])
        rf = scan.ring_fields(state)
        before = {k: r.get(k) for k in RING_KEYS}
        # drop any stale ring field name no longer produced, then update
        for k in ("ring_triple",):
            r.pop(k, None)
        r.update(rf)
        if before != {k: r.get(k) for k in RING_KEYS}:
            changed += 1
    data["n_genuinely_complex"] = sum(1 for r in rows if r.get("ring_invariant", 0.0) > 1e-6)
    by_key = {(r["family"], r["label"], r["params"]): r for r in rows}
    if isinstance(data.get("top_by_ratio"), list):
        refreshed_top = []
        for t in data["top_by_ratio"]:
            key = (t.get("family"), t.get("label"), t.get("params"))
            src = by_key.get(key)
            if src is not None:
                for k in ("ring_triple",):
                    t.pop(k, None)
                for k in RING_KEYS:
                    if k in src:
                        t[k] = src[k]
            refreshed_top.append(t)
        data["top_by_ratio"] = refreshed_top
    core.dump_json_strict(data, path)
    print(f"refreshed ring fields on {len(rows)} rows ({changed} changed); "
          f"genuinely complex = {data['n_genuinely_complex']}")


if __name__ == "__main__":
    main()
