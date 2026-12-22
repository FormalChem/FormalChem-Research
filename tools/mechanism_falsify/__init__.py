"""Open-source macroscopic-curve mechanism falsification diagnostics.

Pure Python (standard library + numpy / scipy / matplotlib).  The package turns
the theorem registry of Direction 2 (``project_plan_p2_mechanism_falsification_v2``)
into executable premise-gated falsification checks for experimental (E, j, c)
data.

Key honesty rules implemented here:

* Every theorem carries a structured premise gate.  A premise that is false or
  unknown can never yield ``falsified``; the family verdict is ``unknown``.
* Curvature decisions use a simultaneous sup-t 95% *lower* confidence band
  with a numerical zero tolerance (``M_low = max(0, max_E curv_low_sim - 1e-4)``),
  never a pointwise quantile or the raw finite-difference point estimate.
* C1 reaction-order cone violations use a simultaneous sup-t lower confidence
  band with the same zero tolerance (``order_atol = 1e-4``).
* Positive uncompensated ohmic drop ``R_u >= 0`` can only make the measured
  curvature more negative (when ``1 + R_u j g > 0``).  Hence an observed
  positive curvature remains conservative falsification evidence even without
  an iR correction, whereas an observed negative curvature cannot rule out a
  truly positive curvature.
* Frumkin inversion for ``|g|`` uses the single-sided lower confidence bound
  ``M_low`` for the reported guaranteed bound and also reports the point
  estimate.
"""

__version__ = "0.1.0"

from .frumkin_inversion import (  # noqa: F401
    cubic_bound,
    envelope_M_max,
    gamma_min_from_m,
    inversion_report,
)
from .theorems import THEOREMS, check_premises, theorem_manifest_hash  # noqa: F401

__all__ = [
    "__version__",
    "THEOREMS",
    "check_premises",
    "theorem_manifest_hash",
    "cubic_bound",
    "envelope_M_max",
    "gamma_min_from_m",
    "inversion_report",
]
