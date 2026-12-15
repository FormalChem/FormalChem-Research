"""Quick polish sweep over (beta, theta, b1, b2, U) to maximize P1+P2 margin and minimize tail cutoff."""
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).parent))
import opt_li5_winner as ow


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    t0 = time.monotonic()
    configs = [
        # (label, beta, theta, U, bs, field_hi, rounds)
        ("m_b27_t53_b100", 2.70, 0.53, -7.49702, (1.00, 2.00), 0.0, 20),
        ("m_b27_t53_b115", 2.70, 0.53, -7.49702, (1.15, 2.00), 0.0, 20),
        ("m_b26_t50_b100", 2.60, 0.50, -7.49702, (1.00, 2.00), 0.0, 20),
        ("m_b28_t55_b100", 2.80, 0.55, -7.49702, (1.00, 2.15), 0.0, 20),
        ("m_b25_t50_b115", 2.50, 0.50, -7.49702, (1.15, 2.00), 0.0, 20),
        ("m_b26_t53_b100", 2.60, 0.53, -7.49702, (1.00, 2.10), 0.0, 20),
        ("n_b27_t53_b100", 2.70, 0.53, -7.47800, (1.00, 2.00), 0.0, 20),
        ("n_b28_t55_b100", 2.80, 0.55, -7.47800, (1.00, 2.00), 0.0, 20),
    ]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(ow.run_converged, configs))

    out = Path(__file__).parent / "polish_li5_results.json"
    out.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nPolish sweep done in {time.monotonic() - t0:.1f}s. Saved to {out}")


if __name__ == "__main__":
    main()
