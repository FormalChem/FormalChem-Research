import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path

from verify import DEGREES, catalog, cover, load_proofs, proof_sources


def normalize_family(data):
    for family in data.get("families", ()):
        denominator = list(map(Fraction, family["denominator"]))
        scale = sum(value / 2**i for i, value in enumerate(denominator))
        assert scale > 0
        if scale == 1:
            continue
        family["denominator"] = [str(value / scale) for value in denominator]
        family["packed_numerators"] = [[str(Fraction(value) / scale) for value in polynomial]
                                        for polynomial in family["packed_numerators"]]
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", nargs="*", type=Path)
    parser.add_argument("--endpoint", nargs="*", type=Path, default=())
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    fresh = load_proofs(args.certificate, args.endpoint, allow_duplicate=True)
    prior = catalog()
    covered = {path: proof_sources(path, fresh) for path, done in cover(prior, fresh) if done}
    cells = [path for path, sources in covered.items() if set(sources) == set(DEGREES)]
    selected = {(source, degree) for path in cells for degree, source in covered[path].items()}
    for degree in DEGREES:
        projected = {path: DEGREES for path, proofs in fresh.items() if degree in proofs}
        selected.update((path, degree) for path, done in cover(prior, projected)
                        if done and degree in fresh.get(path, {}))
    with gzip.open(args.output, "wt", compresslevel=6) as target:
        for path, degree in sorted(selected):
            target.write(json.dumps(normalize_family(fresh[path][degree]), separators=(",", ":")) + "\n")
    print(json.dumps({"new_cells": len(cells), "records": len(selected),
                      "compressed_bytes": args.output.stat().st_size}))


if __name__ == "__main__":
    main()
