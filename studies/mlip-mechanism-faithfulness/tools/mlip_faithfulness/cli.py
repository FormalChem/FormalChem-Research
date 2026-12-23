"""Command-line entry point for reproducible CPU benchmarks."""

import argparse
import json
from pathlib import Path

from .benchmarks import benchmark


def main():
    parser = argparse.ArgumentParser(prog="mlip_faithfulness")
    sub = parser.add_subparsers(required=True)
    run = sub.add_parser("benchmark")
    run.add_argument("--trials", type=int, default=131072)
    run.add_argument("--seed", type=int, default=20261223)
    run.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = benchmark(args.trials, args.seed)
    payload = json.dumps(data, indent=2, allow_nan=False, ensure_ascii=False) + "\n"
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(payload, encoding="utf-8")
    print(f"{args.out}  trials={args.trials} seed={args.seed} levels={len(data['results'])}")


if __name__ == "__main__":
    main()
