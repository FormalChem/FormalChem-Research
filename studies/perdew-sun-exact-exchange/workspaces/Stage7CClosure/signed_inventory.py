"""Recover the exact surviving 7C-4 obligations from the three Lean masks."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from inventory import HERE, inventory, limb, records


def export(output):
    inventory(output)
    masks = records("SignedBatch[0-9]*.lean", r"^   ⟨\[[^\]]*\], (0x[0-9a-f]+), \[")
    previous = (output / "bands_7c3.tsv").read_text().splitlines()[1:]
    bands = [(tuple(map(int, row.split())), int(mask, 0))
             for row, mask in zip(previous, masks, strict=True)]
    source = (output / "remaining_7c3.tsv").read_text().splitlines()
    counts = defaultdict(int)
    with (output / "remaining_7c4.tsv").open("w") as leaves:
        print(source[0], file=leaves)
        for line in source[1:]:
            i, j = map(int, line.split()[:2])
            if limb(bands[i][1], 144, j):
                counts[i] += 1
            else:
                print(line, file=leaves)
    totals = Counter()
    with (output / "bands_7c4.tsv").open("w") as result:
        print("band_index", "boxes", "previous", "additional", "certified", "remaining",
              sep="\t", file=result)
        for (i, count, _, _, done, left), _ in bands:
            added = counts[i]
            print(i, count, done, added, done+added, left-added, sep="\t", file=result)
            totals.update(bands=1, complete=int(left == added), boxes=count,
                          previous=done, additional=added, certified=done+added, remaining=left-added)
    print(" ".join(f"{key}={value}" for key, value in totals.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=HERE.parents[3] / "build/stage7c4")
    export(parser.parse_args().output)
