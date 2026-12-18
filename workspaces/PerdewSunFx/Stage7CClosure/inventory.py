"""Export the residual obligations encoded by both verified Lean selection masks."""
import argparse
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def records(pattern, expression):
    for path in sorted(HERE.glob(pattern)):
        yield from re.findall(expression, path.read_text(), re.MULTILINE)


def limb(word, width, index):
    return (word >> (width * index)) % (1 << width)


def inventory(output):
    strips = records("Cover[0-9]*.lean", r"^  ⟨([0-9a-fx, ]+)⟩")
    initial = records("InteriorBatch[0-9]*.lean", r"^  (0x[0-9a-f]+)")
    refined = records("RefinedBatch[0-9]*.lean", r"^  ⟨0x[0-9a-f]+, (0x[0-9a-f]+), ")
    output.mkdir(parents=True, exist_ok=True)
    totals = Counter()
    with (output / "remaining_7c3.tsv").open("w") as leaves, (output / "bands_7c3.tsv").open("w") as bands:
        print("band_index", "box_index", "ta_2^-31", "tb_2^-31", "uc_2^-17", "ud_2^-17",
              "negTop_2^-100", "rem_2^-100", sep="\t", file=leaves)
        print("band_index", "boxes", "initial", "additional", "certified", "remaining",
              sep="\t", file=bands)
        for i, (strip, old, new) in enumerate(zip(strips, initial, refined, strict=True)):
            a, b, _, count, ends, tops, errors = (int(x, 0) for x in strip.split(", "))
            old, new = int(old, 0), int(new, 0)
            first = second = lo = 0
            for k in range(count):
                hi = limb(ends, 40, k)
                if limb(old, 144, k):
                    first += 1
                elif limb(new, 144, k):
                    second += 1
                else:
                    print(i, k, a, b, lo, hi, limb(tops, 112, k), limb(errors, 112, k),
                          sep="\t", file=leaves)
                lo = hi
            done = first + second
            print(i, count, first, second, done, count-done, sep="\t", file=bands)
            totals.update(bands=1, complete=int(done == count), boxes=count, initial=first,
                          additional=second, certified=done, remaining=count-done)
    print(" ".join(f"{key}={value}" for key, value in totals.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=HERE.parents[2] / "build/stage7c3")
    inventory(parser.parse_args().output)
