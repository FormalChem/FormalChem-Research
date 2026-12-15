"""Keep the strongest Gaussian Gram factors in the Fourier inner product."""

from argparse import ArgumentParser
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from optimize import Block, NORMAL, Q, fit, load, sample_points, scan


def compress(block, rank):
    p, q = block.widths[:, None], block.widths[None, :]
    m, k = block.orders[:, None], block.orders[None, :]
    n = (m+k)//2
    r = 2*p*q/(p*p+q*q)
    moment = (r**(n+1.5)*(q/p)**(m-n)*NORMAL[m]*NORMAL[k]
              *np.array([poly[0] for poly in Q])[n]/3)
    eigenvalues, vectors = np.linalg.eigh(moment)
    factors = block.directions
    scaled = (factors@vectors)*np.sqrt(np.maximum(eigenvalues, 0))
    left, _, _ = np.linalg.svd(scaled, full_matrices=False)
    block.directions = left[:, :rank].T@factors


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--ranks", type=int, nargs="+", default=[5, 5])
    p.add_argument("--margin", type=float, default=.00022)
    a = p.parse_args()
    data = load(a.input)
    knots = np.asarray(data["knots"])
    blocks = [Block(**b) for b in data["blocks"] if b["factors"]]
    for block, rank in zip(blocks, a.ranks, strict=True):
        compress(block, rank)
    points = sample_points(knots, blocks, 48)
    options = SimpleNamespace(output=a.output, margin=a.margin, penalty=0,
                              solver="highs-ds", freeze=False)
    for _ in range(4):
        data = fit(points, knots, blocks, options, rounds=0)
        extra = scan(data, 480, 2e-8)
        if not len(extra):
            break
        points = np.unique(np.vstack((points, extra)), axis=0)


if __name__=="__main__":
    main()
