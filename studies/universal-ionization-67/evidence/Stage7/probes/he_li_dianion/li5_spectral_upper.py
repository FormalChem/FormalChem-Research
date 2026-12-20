"""Exact Li5 candidate Rayleigh–Ritz upper endpoints for occupied radial levels."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from he4_spectral_upper import propose,replay
from li5_radial import PROBLEM,THETA

UPPER = {0: (Q("-13.55"),Q("-10.16")),1: (Q("-9.86"),)}

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--propose",action="store_true")
    args = parser.parse_args()
    if args.propose:
        data = propose(PROBLEM,UPPER,1-THETA,530)
        args.output.write_text(json.dumps(data,separators=(",",":"))+"\n")
    replay(json.loads(args.output.read_text()),PROBLEM,UPPER,1-THETA)
