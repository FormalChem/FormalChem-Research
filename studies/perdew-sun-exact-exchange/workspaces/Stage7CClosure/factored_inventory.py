"""Export the remaining obligations after the complete bands in FactoredBatches."""
import argparse
from collections import Counter
from pathlib import Path
import re

from signed_inventory import HERE, export


def remaining(output):
    export(output)
    source = (HERE / "FactoredBatches.lean").read_text()
    completed = {int(i) for i in re.findall(r"\(Signed\.signed(\d+), batch\1\)", source)}
    lines = (output / "remaining_7c4.tsv").read_text().splitlines()
    with (output / "remaining_7c5.tsv").open("w") as f:
        print(lines[0], file=f)
        for line in lines[1:]:
            if int(line.split()[0]) not in completed:
                print(line, file=f)
    totals = Counter()
    with (output / "bands_7c5.tsv").open("w") as f:
        print("band_index", "boxes", "previous", "additional", "certified", "remaining",
              sep="\t", file=f)
        for line in (output / "bands_7c4.tsv").read_text().splitlines()[1:]:
            i, count, _, _, done, left = map(int, line.split())
            extra = left if i in completed else 0
            print(i, count, done, extra, done+extra, left-extra, sep="\t", file=f)
            totals.update(bands=1, complete=int(extra == left), boxes=count, previous=done,
                          additional=extra, certified=done+extra, remaining=left-extra)
    print(" ".join(f"{k}={v}" for k,v in totals.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=HERE.parents[3] / "build/stage7c5")
    remaining(parser.parse_args().output)
