"""Export the 7C-8 remainder from the completed bands, independently of search results."""
import argparse
from collections import Counter
from pathlib import Path
import re

from general_inventory import HERE, inventory


def export(output):
    inventory(output)
    source = (HERE / "AdaptiveBatches.lean").read_text().split("private theorem")[0]
    completed = {int(i) for i in re.findall(r"Signed\.signed(\d+)", source)}
    rows = (output / "remaining_7c7.tsv").read_text().splitlines()
    with (output / "remaining_7c8.tsv").open("w") as out:
        print(rows[0], file=out)
        for row in rows[1:]:
            if int(row.split()[0]) not in completed:
                print(row, file=out)
    totals = Counter()
    with (output / "bands_7c8.tsv").open("w") as out:
        print("band_index", "boxes", "previous", "additional", "certified", "remaining",
              sep="\t", file=out)
        for row in (output / "bands_7c7.tsv").read_text().splitlines()[1:]:
            i, count, _, _, done, left = map(int, row.split())
            extra = left if i in completed else 0
            print(i, count, done, extra, done+extra, left-extra, sep="\t", file=out)
            totals.update(bands=1, complete=int(extra == left), boxes=count, previous=done,
                          additional=extra, certified=done+extra, remaining=left-extra)
    print(" ".join(f"{k}={v}" for k,v in totals.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=HERE.parents[3] / "build/stage7c8")
    export(parser.parse_args().output)
